module

public import APAP.Prereqs.Bohr.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section

open AddChar Complex Function
open scoped NNReal Finset

namespace BohrSet
variable {G : Type*} [AddCommGroup G] [Finite G] {B : BohrSet G} {x : G}

/-- A Bohr set `B` is *regular* if the dilates of `B` by numbers close to `1` are of comparable size
to `B`. -/
structure IsRegular (B : BohrSet G) : Prop where
  le_card_smul (κ : ℝ) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ (100 * B.rank : ℝ)⁻¹) :
    (1 - 100 * B.rank * κ) * Nat.card B ≤ Nat.card ↥((1 - κ) • B)
  card_smul_le (κ : ℝ) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ (100 * B.rank : ℝ)⁻¹) :
    Nat.card ↥((1 + κ) • B) ≤ (1 + 100 * B.rank * κ) * Nat.card B

private lemma abs_sub_le_inv_of_min_floor_eq {n : ℕ} (hn : 0 < n) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : min (n - 1) ⌊(n : ℝ) * u⌋₊ = min (n - 1) ⌊(n : ℝ) * v⌋₊) :
    |u - v| ≤ (n : ℝ)⁻¹ := by
  set k := min (n - 1) ⌊(n : ℝ) * u⌋₊
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → min (n - 1) ⌊(n : ℝ) * t⌋₊ = k →
      (k : ℝ) ≤ (n : ℝ) * t ∧ (n : ℝ) * t ≤ (k : ℝ) + 1 := by
    intro t ht0 ht1 ht
    have hk_le : k ≤ ⌊(n : ℝ) * t⌋₊ := ht ▸ min_le_right _ _
    have h1 : (k : ℝ) ≤ (n : ℝ) * t :=
      (Nat.le_floor_iff (mul_nonneg hnR.le ht0)).mp hk_le
    have h2 : (n : ℝ) * t ≤ (k : ℝ) + 1 := by
      by_cases hlt : ⌊(n : ℝ) * t⌋₊ < n - 1
      · have hfl : ⌊(n : ℝ) * t⌋₊ = k := by
          rw [← ht]
          exact (min_eq_right (Nat.le_of_lt hlt)).symm
        exact (Nat.lt_floor_add_one ((n : ℝ) * t)).le.trans (by rw [hfl])
      · have hkm : k = n - 1 := by
          rw [← ht]
          exact min_eq_left (Nat.le_of_not_lt hlt)
        rw [hkm, Nat.cast_sub hn, Nat.cast_one]
        nlinarith
    exact ⟨h1, h2⟩
  obtain ⟨hu_lo, hu_hi⟩ := hbound hu0 hu1 rfl
  obtain ⟨hv_lo, hv_hi⟩ := hbound hv0 hv1 h.symm
  have hmul : |(n : ℝ) * u - (n : ℝ) * v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← mul_sub, abs_mul, abs_of_pos hnR] at hmul
  calc |u - v| = (n : ℝ)⁻¹ * ((n : ℝ) * |u - v|) := by field_simp
    _ ≤ (n : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hnR.le)
    _ = (n : ℝ)⁻¹ := mul_one _

private lemma card_le_pow_mul_half (B : BohrSet G) :
    Nat.card B ≤ 18 ^ B.rank * Nat.card ↥((2⁻¹ : ℝ) • B) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let bucket (ψ : B.frequencies) (x : G) : Fin 3 × Fin 6 :=
    if 0 < (B.width ψ.val : ℝ) then
      (⟨min 2 ⌊3 * ((1 - (ψ.val x).re) / (B.width ψ.val : ℝ))⌋₊, by omega⟩,
       ⟨min 5 ⌊6 * (((ψ.val x).im + (B.width ψ.val : ℝ)) / (2 * (B.width ψ.val : ℝ)))⌋₊,
         by omega⟩)
    else
      (0, 0)
  let code (x : B) : B.frequencies → Fin 3 × Fin 6 := fun ψ ↦ bucket ψ x.val
  have hdiff : ∀ x y : B, code x = code y → x.val - y.val ∈ ((2⁻¹ : ℝ) • B).chordSet := by
    intro x y hxy
    rw [mem_chordSet_iff_norm_width]
    intro ψ hψ
    have hcode : bucket ⟨ψ, hψ⟩ x.val = bucket ⟨ψ, hψ⟩ y.val := congr_fun hxy ⟨ψ, hψ⟩
    rw [width_smul_apply, NNReal.coe_mul, Real.coe_nnabs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    have hnorm_eq : ‖1 - ψ (x.val - y.val)‖ = ‖ψ y.val - ψ x.val‖ := by
      have hy_norm : ‖ψ y.val‖ = 1 := by
        simp
      have hmul : ψ y.val * (1 - ψ (x.val - y.val)) = ψ y.val - ψ x.val := by
        rw [mul_sub, mul_one, ← map_add_eq_mul, add_sub_cancel]
      calc ‖1 - ψ (x.val - y.val)‖ = ‖ψ y.val‖ * ‖1 - ψ (x.val - y.val)‖ := by
            rw [hy_norm, one_mul]
        _ = ‖ψ y.val * (1 - ψ (x.val - y.val))‖ := (norm_mul _ _).symm
        _ = ‖ψ y.val - ψ x.val‖ := by rw [hmul]
    rw [hnorm_eq]
    set w : ℝ := (B.width ψ : ℝ)
    have hxB : ‖1 - ψ x.val‖ ≤ w := (mem_chordSet_iff_norm_width.mp x.property) hψ
    have hyB : ‖1 - ψ y.val‖ ≤ w := (mem_chordSet_iff_norm_width.mp y.property) hψ
    by_cases hw : 0 < w
    · have hw' : 0 < (B.width ψ : ℝ) := hw
      dsimp only [bucket] at hcode
      simp only [hw', ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq] at hcode
      have hcoords : ∀ z : B,
          0 ≤ (1 - (ψ z.val).re) / w ∧ (1 - (ψ z.val).re) / w ≤ 1 ∧
          0 ≤ ((ψ z.val).im + w) / (2 * w) ∧ ((ψ z.val).im + w) / (2 * w) ≤ 1 := by
        intro z
        have hzB : ‖1 - ψ z.val‖ ≤ w := (mem_chordSet_iff_norm_width.mp z.property) hψ
        have hz_norm : ‖ψ z.val‖ = 1 := by simp
        have hre_le1 : (ψ z.val).re ≤ 1 := (Complex.re_le_norm (ψ z.val)).trans hz_norm.le
        have hre_sub : 1 - (ψ z.val).re ≤ w := by
          have := Complex.re_le_norm (1 - ψ z.val)
          simp only [Complex.sub_re, Complex.one_re] at this
          exact this.trans hzB
        have him_abs : |(ψ z.val).im| ≤ w := by
          have := Complex.abs_im_le_norm (1 - ψ z.val)
          simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this
          exact this.trans hzB
        obtain ⟨him_lo, him_hi⟩ := abs_le.mp him_abs
        exact ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr hre_sub,
          div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
      obtain ⟨hux0, hux1, hvx0, hvx1⟩ := hcoords x
      obtain ⟨huy0, huy1, hvy0, hvy1⟩ := hcoords y
      have hre_u := abs_sub_le_inv_of_min_floor_eq (n := 3) (by omega) hux0 hux1 huy0 huy1 (by
        simpa using hcode.left)
      have him_v := abs_sub_le_inv_of_min_floor_eq (n := 6) (by omega) hvx0 hvx1 hvy0 hvy1 (by
        simpa using hcode.right)
      have hre_diff : |(ψ y.val - ψ x.val).re| ≤ w / 3 := by
        have h1 : (1 - (ψ x.val).re) / w - (1 - (ψ y.val).re) / w =
            ((ψ y.val).re - (ψ x.val).re) / w := by ring
        rw [h1, abs_div, abs_of_pos hw, div_le_iff₀ hw] at hre_u
        simpa [Complex.sub_re, div_eq_mul_inv, mul_comm] using hre_u
      have him_diff : |(ψ y.val - ψ x.val).im| ≤ w / 3 := by
        have h1 : ((ψ x.val).im + w) / (2 * w) - ((ψ y.val).im + w) / (2 * w) =
            ((ψ x.val).im - (ψ y.val).im) / (2 * w) := by ring
        rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * w),
          div_le_iff₀ (by positivity : (0 : ℝ) < 2 * w)] at him_v
        have : |(ψ y.val - ψ x.val).im| = |(ψ x.val).im - (ψ y.val).im| := by
          rw [Complex.sub_im, abs_sub_comm]
        rw [this]
        nlinarith
      have hsq : ‖ψ y.val - ψ x.val‖ ^ 2 ≤ (2⁻¹ * w) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre2 : ((ψ y.val - ψ x.val).re) ^ 2 ≤ (w / 3) ^ 2 := by
          nlinarith [sq_abs (ψ y.val - ψ x.val).re, abs_nonneg (ψ y.val - ψ x.val).re]
        have him2 : ((ψ y.val - ψ x.val).im) ^ 2 ≤ (w / 3) ^ 2 := by
          nlinarith [sq_abs (ψ y.val - ψ x.val).im, abs_nonneg (ψ y.val - ψ x.val).im]
        nlinarith
      nlinarith [norm_nonneg (ψ y.val - ψ x.val)]
    · have hw0 : w = 0 := le_antisymm (not_lt.mp hw) (NNReal.coe_nonneg _)
      rw [hw0] at hxB hyB ⊢
      have hx1 : ψ x.val = 1 := by
        have : ‖1 - ψ x.val‖ = 0 := le_antisymm hxB (norm_nonneg _)
        exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
      have hy1 : ψ y.val = 1 := by
        have : ‖1 - ψ y.val‖ = 0 := le_antisymm hyB (norm_nonneg _)
        exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
      simp [hx1, hy1]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hfib : ∀ c : B.frequencies → Fin 3 × Fin 6,
      (Finset.univ.filter fun x : B ↦ code x = c).card ≤ Fintype.card ↥((2⁻¹ : ℝ) • B) := by
    intro c
    set F := Finset.univ.filter fun x : B ↦ code x = c
    rcases F.eq_empty_or_nonempty with hF | ⟨y, hy⟩
    · simp [hF]
    · have hyc : code y = c := (Finset.mem_filter.mp hy).right
      let f : ↥F → ↥((2⁻¹ : ℝ) • B) := fun x ↦
        ⟨x.val.val - y.val, hdiff x.val y ((Finset.mem_filter.mp x.property).right.trans hyc.symm)⟩
      have hf : Function.Injective f := by
        intro x₁ x₂ h
        have hval : x₁.val.val - y.val = x₂.val.val - y.val := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (sub_left_inj.mp hval))
      simpa using Fintype.card_le_of_injective f hf
  calc Fintype.card B = (Finset.univ : Finset B).card := rfl
    _ = ∑ c : B.frequencies → Fin 3 × Fin 6,
          (Finset.univ.filter fun x : B ↦ code x = c).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := code) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
    _ ≤ ∑ _c : B.frequencies → Fin 3 × Fin 6, Fintype.card ↥((2⁻¹ : ℝ) • B) :=
        Finset.sum_le_sum fun c _ ↦ hfib c
    _ = Fintype.card (B.frequencies → Fin 3 × Fin 6) * Fintype.card ↥((2⁻¹ : ℝ) • B) := by
        simp
    _ = 18 ^ B.rank * Fintype.card ↥((2⁻¹ : ℝ) • B) := by
        simp [Fintype.card_pi, B.card_frequencies]

private noncomputable def shadowRight (c : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (s, w) :: rest =>
    match shadowRight c rest with
    | [] => [(s - w / c, s)]
    | (a, b) :: tl =>
      if a < s then (a - w / c, b) :: tl
      else (s - w / c, s) :: (a, b) :: tl

private lemma shadowRight_eq_nil_iff {c : ℝ} {xs : List (ℝ × ℝ)} :
    shadowRight c xs = [] ↔ xs = [] := by
  cases xs with
  | nil => simp [shadowRight]
  | cons sw rest =>
    rcases sw with ⟨s, w⟩
    simp only [shadowRight, List.cons_ne_nil, iff_false]
    cases shadowRight c rest with
    | nil => simp
    | cons ab tl =>
      rcases ab with ⟨a, b⟩
      by_cases h : a < s <;> simp [h]

private lemma shadowRight_len_and_order {c : ℝ} (hc : 0 < c) :
    ∀ xs : List (ℝ × ℝ),
      xs.Pairwise (fun p q ↦ p.fst < q.fst) →
      (∀ p ∈ xs, 0 ≤ p.snd) →
      ((shadowRight c xs).map fun p ↦ p.snd - p.fst).sum = (xs.map Prod.snd).sum / c ∧
      (∀ p ∈ shadowRight c xs, p.fst ≤ p.snd) ∧
      (shadowRight c xs).Pairwise (fun p q ↦ p.snd ≤ q.fst) ∧
      (∀ a b tl, shadowRight c xs = (a, b) :: tl → ∀ p ∈ xs, a ≤ p.fst) ∧
      (∀ s w rest a b tl, xs = (s, w) :: rest → shadowRight c xs = (a, b) :: tl →
        a ≤ s ∧ s ≤ b) := by
  intro xs
  induction xs with
  | nil => simp [shadowRight]
  | cons sw rest ih =>
    rcases sw with ⟨s, w⟩
    intro hpair hnonneg
    rw [List.pairwise_cons] at hpair
    obtain ⟨hs_lt, hrest_pair⟩ := hpair
    have hw : 0 ≤ w := hnonneg (s, w) (by simp)
    have hrest_nn : ∀ p ∈ rest, 0 ≤ p.snd := fun p hp ↦ hnonneg p (by simp [hp])
    obtain ⟨ih_sum, ih_le, ih_ord, ih_left, ih_head⟩ := ih hrest_pair hrest_nn
    have hwc : 0 ≤ w / c := div_nonneg hw hc.le
    cases hsr : shadowRight c rest with
    | nil =>
      have hrest_nil : rest = [] := shadowRight_eq_nil_iff.mp hsr
      subst hrest_nil
      simp only [shadowRight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, List.mem_singleton, List.pairwise_singleton, true_and]
      refine ⟨by ring, fun p hp ↦ by rw [hp]; linarith, ?_, ?_⟩
      · intro a b tl hcons p hp
        rcases List.cons.inj hcons with ⟨h1, _⟩
        rcases Prod.mk.inj h1 with ⟨ha, _⟩
        subst ha hp
        linarith
      · intro s' w' rest' a b tl hxs hcons
        rcases List.cons.inj hxs with ⟨hsw, _⟩
        rcases Prod.mk.inj hsw with ⟨hs', hw'⟩
        rcases List.cons.inj hcons with ⟨hab, _⟩
        rcases Prod.mk.inj hab with ⟨ha, hb⟩
        subst hs' hw' ha hb
        exact ⟨by linarith, le_rfl⟩
    | cons ab tl =>
      rcases ab with ⟨a, b⟩
      rw [hsr] at ih_sum ih_le ih_ord ih_left ih_head
      have hab : a ≤ b := ih_le (a, b) (by simp)
      have htl_ord : ∀ q ∈ tl, b ≤ q.fst := (List.pairwise_cons.mp ih_ord).left
      have htl_pair : tl.Pairwise (fun p q ↦ p.snd ≤ q.fst) := (List.pairwise_cons.mp ih_ord).right
      simp only [shadowRight, hsr]
      split_ifs with has
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons] at ih_sum ⊢
          linarith [add_div w (rest.map Prod.snd).sum c]
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · linarith
          · exact ih_le p (List.mem_cons_of_mem _ hp')
        · exact List.pairwise_cons.mpr ⟨htl_ord, htl_pair⟩
        · intro a' b' tl' hcons p hp
          rcases List.cons.inj hcons with ⟨h1, _⟩
          rcases Prod.mk.inj h1 with ⟨ha', _⟩
          subst ha'
          rcases List.mem_cons.mp hp with rfl | hp'
          · linarith
          · exact le_trans (by linarith) (ih_left a b tl rfl p hp')
        · intro s' w' rest' a' b' tl' hxs hcons
          rcases List.cons.inj hxs with ⟨hsw, hrest⟩
          rcases Prod.mk.inj hsw with ⟨hs', hw'⟩
          rcases List.cons.inj hcons with ⟨h1, _⟩
          rcases Prod.mk.inj h1 with ⟨ha', hb'⟩
          subst hs' hw' hrest ha' hb'
          have hsb : s ≤ b := by
            cases rest with
            | nil => simp [shadowRight] at hsr
            | cons r rs =>
              obtain ⟨_, hr_le⟩ := ih_head r.fst r.snd rs a b tl rfl rfl
              exact (hs_lt r (by simp)).le.trans hr_le
          exact ⟨by linarith, hsb⟩
      · push Not at has
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons] at ih_sum ⊢
          linarith [add_div w (rest.map Prod.snd).sum c]
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · linarith
          · exact ih_le p hp'
        · refine List.pairwise_cons.mpr ⟨?_, ih_ord⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact has
          · exact has.trans (hab.trans (htl_ord q hq'))
        · intro a' b' tl' hcons p hp
          rcases List.cons.inj hcons with ⟨h1, _⟩
          rcases Prod.mk.inj h1 with ⟨ha', _⟩
          subst ha'
          rcases List.mem_cons.mp hp with rfl | hp'
          · linarith
          · exact le_trans (by linarith) (hs_lt p hp').le
        · intro s' w' rest' a' b' tl' hxs hcons
          rcases List.cons.inj hxs with ⟨hsw, _⟩
          rcases Prod.mk.inj hsw with ⟨hs', hw'⟩
          rcases List.cons.inj hcons with ⟨h1, _⟩
          rcases Prod.mk.inj h1 with ⟨ha', hb'⟩
          subst hs' hw' ha' hb'
          exact ⟨by linarith, le_rfl⟩

private lemma shadowRight_bound {c : ℝ} (hc : 0 < c) :
    ∀ xs : List (ℝ × ℝ),
      xs.Pairwise (fun p q ↦ p.fst < q.fst) →
      (∀ p ∈ xs, 0 ≤ p.snd) →
      ∀ x y : ℝ, x ≤ y →
        (∀ p ∈ shadowRight c xs, ¬ (p.fst < x ∧ x ≤ p.snd)) →
        ((xs.filter fun p ↦ x < p.fst ∧ p.fst ≤ y).map Prod.snd).sum ≤ c * (y - x) := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ x y hxy _
    simp only [List.filter_nil, List.map_nil, List.sum_nil]
    exact mul_nonneg hc.le (sub_nonneg.mpr hxy)
  | cons sw rest ih =>
    rcases sw with ⟨s, w⟩
    intro hpair hnonneg x y hxy hx_out
    rw [List.pairwise_cons] at hpair
    obtain ⟨hs_lt, hrest_pair⟩ := hpair
    have hw : 0 ≤ w := hnonneg (s, w) (by simp)
    have hrest_nn : ∀ p ∈ rest, 0 ≤ p.snd := fun p hp ↦ hnonneg p (by simp [hp])
    obtain ⟨_, ih_le, ih_ord, ih_left, ih_head⟩ :=
      shadowRight_len_and_order hc rest hrest_pair hrest_nn
    by_cases hxs : x < s
    · by_cases hsy : s ≤ y
      · have hfilt : ((s, w) :: rest).filter (fun p ↦ x < p.fst ∧ p.fst ≤ y) =
            (s, w) :: rest.filter (fun p ↦ x < p.fst ∧ p.fst ≤ y) := by
          simp [hxs, hsy]
        rw [hfilt, List.map_cons, List.sum_cons]
        cases hsr : shadowRight c rest with
        | nil =>
          have hrest_nil : rest = [] := shadowRight_eq_nil_iff.mp hsr
          subst hrest_nil
          simp only [shadowRight, List.mem_singleton, forall_eq] at hx_out
          have hle_left : x ≤ s - w / c := by
            by_contra hgt
            exact hx_out ⟨not_le.mp hgt, hxs.le⟩
          simp only [List.filter_nil, List.map_nil, List.sum_nil, add_zero]
          have : w ≤ c * (s - x) := by
            have := mul_le_mul_of_nonneg_left (sub_le_sub_left hle_left s) hc.le
            have hsimp : c * (s - (s - w / c)) = w := by field_simp; ring
            linarith
          nlinarith
        | cons ab tl =>
          rcases ab with ⟨a, b⟩
          rw [hsr] at ih_le ih_ord ih_left ih_head
          have hab : a ≤ b := ih_le (a, b) (by simp)
          have htl_ord : ∀ q ∈ tl, b ≤ q.fst := (List.pairwise_cons.mp ih_ord).left
          simp only [shadowRight, hsr] at hx_out
          split_ifs at hx_out with has
          · have hsb : s ≤ b := by
              cases rest with
              | nil => simp [shadowRight] at hsr
              | cons r rs =>
                obtain ⟨_, hr_le⟩ := ih_head r.fst r.snd rs a b tl rfl rfl
                exact (hs_lt r (by simp)).le.trans hr_le
            have hle_left : x ≤ a - w / c := by
              by_contra hgt
              exact hx_out (a - w / c, b) (by simp) ⟨not_le.mp hgt, hxs.le.trans hsb⟩
            have ha_out : ∀ p ∈ shadowRight c rest, ¬ (p.fst < a ∧ a ≤ p.snd) := by
              rw [hsr]
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact fun h ↦ lt_irrefl a h.left
              · exact fun h ↦ not_lt.mpr (hab.trans (htl_ord p hp')) h.left
            have hfeq : rest.filter (fun p ↦ x < p.fst ∧ p.fst ≤ y) =
                rest.filter (fun p ↦ a < p.fst ∧ p.fst ≤ y) := by
              refine List.filter_congr fun p hp ↦ ?_
              have hsp : s < p.fst := hs_lt p hp
              simp [hxs.trans hsp, has.trans hsp]
            rw [hfeq]
            have ih_a := ih hrest_pair hrest_nn a y (has.le.trans hsy) ha_out
            have hwc_eq : c * (w / c) = w := mul_div_cancel₀ w hc.ne'
            nlinarith
          · push Not at has
            have hle_left : x ≤ s - w / c := by
              by_contra hgt
              exact hx_out (s - w / c, s) (by simp) ⟨not_le.mp hgt, hxs.le⟩
            have hs_out : ∀ p ∈ shadowRight c rest, ¬ (p.fst < s ∧ s ≤ p.snd) := by
              rw [hsr]
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact fun h ↦ not_lt.mpr has h.left
              · exact fun h ↦ not_lt.mpr (has.trans (hab.trans (htl_ord p hp'))) h.left
            have hfeq : rest.filter (fun p ↦ x < p.fst ∧ p.fst ≤ y) =
                rest.filter (fun p ↦ s < p.fst ∧ p.fst ≤ y) := by
              refine List.filter_congr fun p hp ↦ ?_
              have hsp : s < p.fst := hs_lt p hp
              simp [hxs.trans hsp, hsp]
            rw [hfeq]
            have ih_s := ih hrest_pair hrest_nn s y hsy hs_out
            have hwc_eq : c * (w / c) = w := mul_div_cancel₀ w hc.ne'
            nlinarith
      · have hfilt : ((s, w) :: rest).filter (fun p ↦ x < p.fst ∧ p.fst ≤ y) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · simp [hsy]
          · have : ¬ p.fst ≤ y := not_le.mpr ((not_le.mp hsy).trans (hs_lt p hp'))
            simp [this]
        rw [hfilt, List.map_nil, List.sum_nil]
        exact mul_nonneg hc.le (sub_nonneg.mpr hxy)
    · have hfilt : ((s, w) :: rest).filter (fun p ↦ x < p.fst ∧ p.fst ≤ y) =
          rest.filter (fun p ↦ x < p.fst ∧ p.fst ≤ y) := by
        simp [hxs]
      rw [hfilt]
      refine ih hrest_pair hrest_nn x y hxy ?_
      cases hsr : shadowRight c rest with
      | nil => simp
      | cons ab tl =>
        rcases ab with ⟨a, b⟩
        simp only [shadowRight, hsr] at hx_out
        split_ifs at hx_out with has
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · intro h
            have hwc : 0 ≤ w / c := div_nonneg hw hc.le
            exact hx_out (a - w / c, b) (by simp) ⟨by linarith [h.left], h.right⟩
          · exact hx_out p (List.mem_cons_of_mem _ hp')
        · intro p hp
          exact hx_out p (List.mem_cons_of_mem _ hp)

private lemma shadowRight_covers_points {c : ℝ} (hc : 0 < c) :
    ∀ xs : List (ℝ × ℝ),
      xs.Pairwise (fun p q ↦ p.fst < q.fst) →
      (∀ q ∈ xs, 0 ≤ q.snd) →
      ∀ q ∈ xs, ∃ iv ∈ shadowRight c xs, q.fst ∈ Set.Icc iv.fst iv.snd := by
  intro xs
  induction xs with
  | nil => intro _ _ _ h; cases h
  | cons ab rest ihr =>
    rcases ab with ⟨s, w⟩
    intro hp_xs hnn_xs q hq
    rw [List.pairwise_cons] at hp_xs
    obtain ⟨hs_lt, hr_pair⟩ := hp_xs
    have hw_nn : 0 ≤ w := hnn_xs (s, w) (by simp)
    have hr_nn : ∀ r ∈ rest, 0 ≤ r.snd := fun r hr ↦ hnn_xs r (by simp [hr])
    obtain ⟨_, _, _, _, hr_head⟩ := shadowRight_len_and_order hc rest hr_pair hr_nn
    cases hsr : shadowRight c rest with
    | nil =>
      have hrest_nil : rest = [] := shadowRight_eq_nil_iff.mp hsr
      subst hrest_nil
      rw [List.mem_singleton] at hq
      subst hq
      exact ⟨(s - w / c, s), by simp [shadowRight],
        ⟨by linarith [div_nonneg hw_nn hc.le], le_rfl⟩⟩
    | cons uv tl =>
      rcases uv with ⟨a, b⟩
      simp only [shadowRight, hsr]
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · split_ifs with has
        · have hsb : s ≤ b := by
            cases rest with
            | nil => simp [shadowRight] at hsr
            | cons r rs =>
              obtain ⟨_, hrb⟩ := hr_head r.fst r.snd rs a b tl rfl hsr
              exact (hs_lt r (by simp)).le.trans hrb
          exact ⟨(a - w / c, b), by simp, ⟨by linarith [div_nonneg hw_nn hc.le], hsb⟩⟩
        · exact ⟨(s - w / c, s), by simp, ⟨by linarith [div_nonneg hw_nn hc.le], le_rfl⟩⟩
      · obtain ⟨iv, hiv, hq_iv⟩ := ihr hr_pair hr_nn q hq_rest
        rw [hsr] at hiv
        split_ifs with has
        · rcases List.mem_cons.mp hiv with rfl | htl
          · exact ⟨(a - w / c, b), by simp,
              ⟨by linarith [div_nonneg hw_nn hc.le, hq_iv.left], hq_iv.right⟩⟩
          · exact ⟨iv, List.mem_cons_of_mem _ htl, hq_iv⟩
        · exact ⟨iv, List.mem_cons_of_mem _ hiv, hq_iv⟩

private lemma exists_mem_Icc_not_mem_intervals :
    ∀ L : List (ℝ × ℝ), ∀ p q : ℝ, p < q →
      (∀ iv ∈ L, iv.fst ≤ iv.snd) →
      (L.map fun iv ↦ iv.snd - iv.fst).sum < q - p →
      ∃ ρ ∈ Set.Icc p q, ∀ iv ∈ L, ρ ∉ Set.Icc iv.fst iv.snd := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    intro p q hpq hle hsum
    by_cases hcov : ∃ iv ∈ L, p ∈ Set.Icc iv.fst iv.snd
    · obtain ⟨iv, hiv_mem, hiv_p⟩ := hcov
      set L' := L.erase iv
      have hlen' : L'.length < n := by
        rw [← hn]
        exact List.length_erase_of_mem hiv_mem ▸
          Nat.sub_lt (List.length_pos_of_mem hiv_mem) one_pos
      have hperm : L.Perm (iv :: L') := List.perm_cons_erase hiv_mem
      have hsum_eq : (L.map fun ab ↦ ab.snd - ab.fst).sum =
          (iv.snd - iv.fst) + (L'.map fun ab ↦ ab.snd - ab.fst).sum := by
        rw [(hperm.map _).sum_eq, List.map_cons, List.sum_cons]
      set gap := (q - p) - (L.map fun ab ↦ ab.snd - ab.fst).sum
      have hgap : 0 < gap := sub_pos.mpr hsum
      set p' := iv.snd + gap / 2
      have hgap_def : gap = (q - p) - (L.map fun ab ↦ ab.snd - ab.fst).sum := rfl
      have hp'_def : p' = iv.snd + gap / 2 := rfl
      have hL'_nn : 0 ≤ (L'.map fun ab ↦ ab.snd - ab.fst).sum := by
        refine List.sum_nonneg ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨ab, hab, rfl⟩
        exact sub_nonneg.mpr (hle ab (List.mem_of_mem_erase hab))
      have hp'_lt : p' < q := by
        have : iv.snd - p ≤ iv.snd - iv.fst := sub_le_sub_left hiv_p.left iv.snd
        linarith
      have hsum' : (L'.map fun ab ↦ ab.snd - ab.fst).sum < q - p' := by
        have : iv.snd - p ≤ iv.snd - iv.fst := sub_le_sub_left hiv_p.left iv.snd
        linarith
      have hle' : ∀ ab ∈ L', ab.fst ≤ ab.snd := fun ab hab ↦ hle ab (List.mem_of_mem_erase hab)
      obtain ⟨ρ, hρ_Icc, hρ_out⟩ := ih L'.length hlen' L' rfl p' q hp'_lt hle' hsum'
      refine ⟨ρ, ⟨by linarith [hiv_p.right, hρ_Icc.left], hρ_Icc.right⟩, ?_⟩
      intro ab hab
      by_cases heq : ab = iv
      · subst heq
        intro hmem
        linarith [hρ_Icc.left, hmem.right]
      · exact hρ_out ab ((List.mem_erase_of_ne heq).mpr hab)
    · push Not at hcov
      exact ⟨p, ⟨le_rfl, hpq.le⟩, hcov⟩

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 2⁻¹) :
    Real.exp u ≤ 1 + 2 * u := by
  have hb := Real.exp_bound' hu0 (by linarith : u ≤ 1) (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℝ)) = 1 + u := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hrem : u ^ 2 * ((2 + 1 : ℕ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ)) ≤ u := by
    norm_num
    nlinarith
  linarith

private noncomputable def mkJumps (g : ℝ → ℝ) (prev : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => []
  | s :: rest => (s, g s - g prev) :: mkJumps g s rest

private lemma mkJumps_fst_mem (g : ℝ → ℝ) :
    ∀ (prev : ℝ) (ps : List ℝ) (p : ℝ × ℝ), p ∈ mkJumps g prev ps → p.fst ∈ ps := by
  intro prev ps
  induction ps generalizing prev with
  | nil => intro _ h; cases h
  | cons s rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem s (ih s p hp')

private lemma getLastD_mem_of_ne_nil :
    ∀ {l : List ℝ} (d : ℝ), l ≠ [] → l.getLastD d ∈ l
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp
  | a :: b :: t, d, _ =>
    List.mem_cons_of_mem a (getLastD_mem_of_ne_nil d (List.cons_ne_nil b t))

private lemma mkJumps_props {g : ℝ → ℝ} {pts : List ℝ}
    (hg_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → g s ≤ g t)
    (hg_eq_of_no_jump : ∀ {a b : ℝ}, 2⁻¹ ≤ a → a ≤ b → b ≤ 1 →
      (∀ s ∈ pts, ¬ (a < s ∧ s ≤ b)) → g b = g a) :
    ∀ (prev : ℝ) (ps : List ℝ),
      2⁻¹ ≤ prev →
      (∀ s ∈ ps, prev < s ∧ s ≤ 1) →
      ps.Pairwise (· < ·) →
      (mkJumps g prev ps).Pairwise (fun p q ↦ p.fst < q.fst) ∧
      (∀ p ∈ mkJumps g prev ps, 0 ≤ p.snd) ∧
      ((mkJumps g prev ps).map Prod.snd).sum = g (ps.getLastD prev) - g prev ∧
      (∀ t : ℝ, prev ≤ t → t ≤ 1 →
        (∀ s ∈ pts, s ≤ prev ∨ s ∈ ps) →
        g t = g prev + (((mkJumps g prev ps).filter fun p ↦ p.fst ≤ t).map Prod.snd).sum) := by
  intro prev ps
  induction ps generalizing prev with
  | nil =>
    intro hprev _ _
    refine ⟨by simp [mkJumps], by simp [mkJumps], by simp [mkJumps], ?_⟩
    intro t ht ht1 hcover
    simp only [mkJumps, List.filter_nil, List.map_nil, List.sum_nil, add_zero]
    have hno : ∀ s ∈ pts, ¬ (prev < s ∧ s ≤ t) := by
      intro s hs h
      rcases hcover s hs with hle | hmem
      · exact not_lt.mpr hle h.left
      · exact List.not_mem_nil hmem
    exact hg_eq_of_no_jump hprev ht ht1 hno
  | cons s rest ih =>
    intro hprev hbounds hpair
    rw [List.pairwise_cons] at hpair
    obtain ⟨hs_lt, hrest_pair⟩ := hpair
    have hs_gt : prev < s := (hbounds s (by simp)).left
    have hs_ge_half : 2⁻¹ ≤ s := hprev.trans hs_gt.le
    have hrest_bounds : ∀ r ∈ rest, s < r ∧ r ≤ 1 := fun r hr ↦
      ⟨hs_lt r hr, (hbounds r (by simp [hr])).right⟩
    obtain ⟨ih_pair, ih_nn, ih_sum, ih_g⟩ := ih s hs_ge_half hrest_bounds hrest_pair
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact List.pairwise_cons.mpr ⟨fun p hp ↦ hs_lt p.fst (mkJumps_fst_mem g s rest p hp),
        ih_pair⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact sub_nonneg.mpr (hg_mono (by linarith) hs_gt.le)
      · exact ih_nn p hp'
    · simp only [mkJumps, List.map_cons, List.sum_cons]
      rw [ih_sum]
      have hlast : (s :: rest).getLastD prev = rest.getLastD s := by
        cases rest <;> rfl
      rw [hlast]
      ring
    · intro t ht ht1 hcover
      by_cases hst : s ≤ t
      · have hfilt : (mkJumps g prev (s :: rest)).filter (fun p ↦ p.fst ≤ t) =
            (s, g s - g prev) :: (mkJumps g s rest).filter (fun p ↦ p.fst ≤ t) := by
          simp [mkJumps, hst]
        rw [hfilt, List.map_cons, List.sum_cons]
        have hcover' : ∀ r ∈ pts, r ≤ s ∨ r ∈ rest := by
          intro r hr
          rcases hcover r hr with hle | hmem
          · exact Or.inl (hle.trans hs_gt.le)
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact Or.inl le_rfl
            · exact Or.inr hrest
        have := ih_g t hst ht1 hcover'
        linarith
      · have hfilt : (mkJumps g prev (s :: rest)).filter (fun p ↦ p.fst ≤ t) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · simp [hst]
          · have : ¬ p.fst ≤ t :=
              not_le.mpr ((not_le.mp hst).trans (hs_lt p.fst (mkJumps_fst_mem g s rest p hp')))
            simp [this]
        rw [hfilt, List.map_nil, List.sum_nil, add_zero]
        have hno : ∀ r ∈ pts, ¬ (prev < r ∧ r ≤ t) := by
          intro r hr h
          rcases hcover r hr with hle | hmem
          · exact not_lt.mpr hle h.left
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact hst h.right
            · exact not_lt.mpr h.right ((not_le.mp hst).trans (hs_lt r hrest))
        exact hg_eq_of_no_jump hprev ht ht1 hno

private lemma exists_two_sided_slope_point {g : ℝ → ℝ} {jumps : List (ℝ × ℝ)} {c : ℝ}
    (hc : 0 < c)
    (hj_pair : jumps.Pairwise (fun p q ↦ p.fst < q.fst))
    (hj_nn : ∀ p ∈ jumps, 0 ≤ p.snd)
    (hj_diff : ∀ {x y : ℝ}, 2⁻¹ ≤ x → x ≤ y → y ≤ 1 →
      g y - g x = ((jumps.filter fun p ↦ x < p.fst ∧ p.fst ≤ y).map Prod.snd).sum)
    (hsum_lt : (jumps.map Prod.snd).sum / c < 3 / 50) :
    ∃ ρ ∈ Set.Icc (5 / 8 : ℝ) (7 / 8),
      (∀ y : ℝ, ρ ≤ y → y ≤ 1 → g y - g ρ ≤ c * (y - ρ)) ∧
      (∀ x : ℝ, (2⁻¹ : ℝ) ≤ x → x ≤ ρ → g ρ - g x ≤ c * (ρ - x)) := by
  let R_iv : List (ℝ × ℝ) := shadowRight c jumps
  let jumpsNeg : List (ℝ × ℝ) := (jumps.map fun p ↦ (-p.fst, p.snd)).reverse
  have hjn_pair : jumpsNeg.Pairwise (fun p q ↦ p.fst < q.fst) := by
    rw [List.pairwise_reverse, List.pairwise_map]
    exact hj_pair.imp fun h ↦ neg_lt_neg h
  have hjn_nn : ∀ p ∈ jumpsNeg, 0 ≤ p.snd := by
    intro p hp
    rcases List.mem_map.mp (List.mem_reverse.mp hp) with ⟨q, hq, rfl⟩
    exact hj_nn q hq
  let L_iv_neg : List (ℝ × ℝ) := shadowRight c jumpsNeg
  let L_iv : List (ℝ × ℝ) := L_iv_neg.map fun iv ↦ (-iv.snd, -iv.fst)
  obtain ⟨hR_sum, hR_le, _, _, _⟩ := shadowRight_len_and_order hc jumps hj_pair hj_nn
  obtain ⟨hL_sum, hL_le, _, _, _⟩ := shadowRight_len_and_order hc jumpsNeg hjn_pair hjn_nn
  have hjn_sum : (jumpsNeg.map Prod.snd).sum = (jumps.map Prod.snd).sum := by
    have hmap : jumpsNeg.map Prod.snd = (jumps.map Prod.snd).reverse := by
      simp [jumpsNeg, List.map_reverse, List.map_map, Function.comp_def]
    rw [hmap, List.sum_reverse]
  have hL_map_sum : (L_iv.map fun iv ↦ iv.snd - iv.fst).sum =
      (L_iv_neg.map fun iv ↦ iv.snd - iv.fst).sum := by
    have hmap : (L_iv.map fun iv ↦ iv.snd - iv.fst) =
        (L_iv_neg.map fun iv ↦ iv.snd - iv.fst) := by
      simp only [L_iv, List.map_map]
      refine List.map_congr_left fun iv _ ↦ ?_
      dsimp only [Function.comp_apply]
      ring
    rw [hmap]
  have hboth_le : ∀ iv ∈ R_iv ++ L_iv, iv.fst ≤ iv.snd := by
    intro iv hiv
    rcases List.mem_append.mp hiv with hR | hL
    · exact hR_le iv hR
    · rcases List.mem_map.mp hL with ⟨ab, hab, rfl⟩
      exact neg_le_neg (hL_le ab hab)
  have hboth_sum : ((R_iv ++ L_iv).map fun iv ↦ iv.snd - iv.fst).sum < (7 / 8 : ℝ) - 5 / 8 := by
    rw [List.map_append, List.sum_append, hR_sum, hL_map_sum, hL_sum, hjn_sum]
    linarith
  obtain ⟨ρ, hρ_Icc, hρ_out⟩ := exists_mem_Icc_not_mem_intervals (R_iv ++ L_iv) (5 / 8) (7 / 8)
    (by norm_num) hboth_le hboth_sum
  refine ⟨ρ, hρ_Icc, ?_, ?_⟩
  · intro y hρy hy1
    rw [hj_diff (by linarith [hρ_Icc.left]) hρy hy1]
    refine shadowRight_bound hc jumps hj_pair hj_nn ρ y hρy ?_
    intro iv hiv hmem
    exact hρ_out iv (List.mem_append_left _ hiv) ⟨hmem.left.le, hmem.right⟩
  · intro x hx hxρ
    rw [hj_diff hx hxρ (by linarith [hρ_Icc.right])]
    have hρ_ne : ∀ p ∈ jumps, p.fst ≠ ρ := by
      intro p hp heq
      obtain ⟨iv, hiv, hpin⟩ := shadowRight_covers_points hc jumps hj_pair hj_nn p hp
      rw [heq] at hpin
      exact hρ_out iv (List.mem_append_left _ hiv) hpin
    have hle_neg : ((jumps.filter fun p ↦ x < p.fst ∧ p.fst ≤ ρ).map Prod.snd).sum ≤
        ((jumpsNeg.filter fun p ↦ -ρ < p.fst ∧ p.fst ≤ -x).map Prod.snd).sum := by
      have h1 : jumps.filter (fun p ↦ x < p.fst ∧ p.fst ≤ ρ) =
          jumps.filter (fun p ↦ x < p.fst ∧ p.fst < ρ) := by
        refine List.filter_congr fun p hp ↦ ?_
        have hne := hρ_ne p hp
        exact decide_eq_decide.mpr
          ⟨fun h ↦ ⟨h.left, lt_of_le_of_ne h.right hne⟩, fun h ↦ ⟨h.left, h.right.le⟩⟩
      rw [h1]
      have h2 : ((jumpsNeg.filter fun p ↦ -ρ < p.fst ∧ p.fst ≤ -x).map Prod.snd).sum =
          ((jumps.filter fun p ↦ x ≤ p.fst ∧ p.fst < ρ).map Prod.snd).sum := by
        simp only [jumpsNeg, List.filter_reverse, List.map_reverse, List.sum_reverse,
          List.filter_map, List.map_map, Function.comp_def, neg_lt_neg_iff, neg_le_neg_iff]
        congr 2
        refine List.filter_congr fun p _ ↦
          decide_eq_decide.mpr ⟨fun h ↦ ⟨h.right, h.left⟩, fun h ↦ ⟨h.right, h.left⟩⟩
      rw [h2]
      have hmono : ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, 0 ≤ p.snd) →
          ((xs.filter fun p ↦ x < p.fst ∧ p.fst < ρ).map Prod.snd).sum ≤
          ((xs.filter fun p ↦ x ≤ p.fst ∧ p.fst < ρ).map Prod.snd).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons p ps ihp =>
          intro hnn
          have hp_nn : 0 ≤ p.snd := hnn p (by simp)
          have hps_nn : ∀ q ∈ ps, 0 ≤ q.snd := fun q hq ↦ hnn q (by simp [hq])
          have hsub := ihp hps_nn
          rw [List.filter_cons, List.filter_cons]
          by_cases hlt : x < p.fst ∧ p.fst < ρ
          · have hle : x ≤ p.fst ∧ p.fst < ρ := ⟨hlt.left.le, hlt.right⟩
            rw [decide_eq_true hlt, decide_eq_true hle]
            simp only [↓reduceIte, List.map_cons, List.sum_cons]
            linarith
          · rw [decide_eq_false hlt]
            by_cases hle : x ≤ p.fst ∧ p.fst < ρ
            · rw [decide_eq_true hle]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              linarith
            · rw [decide_eq_false hle]
              simpa using hsub
      exact hmono jumps hj_nn
    have hneg_out : ∀ iv ∈ shadowRight c jumpsNeg, ¬ (iv.fst < -ρ ∧ -ρ ≤ iv.snd) := by
      intro iv hiv hmem
      have hmap : (-iv.snd, -iv.fst) ∈ L_iv := List.mem_map.mpr ⟨iv, hiv, rfl⟩
      exact hρ_out (-iv.snd, -iv.fst) (List.mem_append_right _ hmap)
        ⟨by linarith [hmem.right], by linarith [hmem.left]⟩
    have hbound_neg := shadowRight_bound hc jumpsNeg hjn_pair hjn_nn (-ρ) (-x) (neg_le_neg hxρ)
      hneg_out
    have : c * (-x - -ρ) = c * (ρ - x) := by ring
    linarith

private lemma isRegular_of_slope_bounds {B : BohrSet G} (hd_pos : 0 < B.rank) {ρ : ℝ}
    (hρ_lo : (5 / 8 : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (7 / 8 : ℝ))
    (hright_slope : ∀ y : ℝ, ρ ≤ y → y ≤ 1 →
      Real.log (Nat.card ↥(y • B) : ℝ) - Real.log (Nat.card ↥(ρ • B) : ℝ) ≤
        50 * (B.rank : ℝ) * (y - ρ))
    (hleft_slope : ∀ x : ℝ, (2⁻¹ : ℝ) ≤ x → x ≤ ρ →
      Real.log (Nat.card ↥(ρ • B) : ℝ) - Real.log (Nat.card ↥(x • B) : ℝ) ≤
        50 * (B.rank : ℝ) * (ρ - x)) :
    (ρ • B).IsRegular := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hN_pos : ∀ t : ℝ, 0 < Nat.card ↥(t • B) := fun t ↦ by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨0, BohrSet.zero_mem⟩⟩
  have h100 : (100 : ℝ) ≤ 100 * (B.rank : ℝ) := by
    have : (1 : ℝ) ≤ B.rank := by exact_mod_cast hd_pos
    linarith
  constructor
  · intro κ hκ₀ hκ
    rw [rank_smul] at hκ ⊢
    rw [← mul_smul]
    have hκ_le : κ ≤ 1 / 100 := by
      have : (100 * (B.rank : ℝ))⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h100
      linarith
    have hslope := hleft_slope ((1 - κ) * ρ) (by nlinarith) (by nlinarith)
    have hdiff_le :
        Real.log (Nat.card ↥(ρ • B) : ℝ) - Real.log (Nat.card ↥(((1 - κ) * ρ) • B) : ℝ) ≤
          50 * (B.rank : ℝ) * κ := by
      have hnonneg : 0 ≤ 50 * (B.rank : ℝ) * κ := by positivity
      have : 50 * (B.rank : ℝ) * (ρ - (1 - κ) * ρ) = 50 * (B.rank : ℝ) * κ * ρ := by ring
      nlinarith
    have hpos1 : (0 : ℝ) < Nat.card ↥(ρ • B) := Nat.cast_pos.mpr (hN_pos ρ)
    have hpos2 : (0 : ℝ) < Nat.card ↥(((1 - κ) * ρ) • B) := Nat.cast_pos.mpr (hN_pos _)
    have hexp_le :
        (Nat.card ↥(ρ • B) : ℝ) / (Nat.card ↥(((1 - κ) * ρ) • B) : ℝ) ≤
          Real.exp (50 * (B.rank : ℝ) * κ) := by
      rw [← Real.exp_log (div_pos hpos1 hpos2), Real.log_div hpos1.ne' hpos2.ne']
      exact Real.exp_le_exp.mpr hdiff_le
    have hlower : 1 - 100 * (B.rank : ℝ) * κ ≤ Real.exp (-(50 * (B.rank : ℝ) * κ)) := by
      have := Real.add_one_le_exp (-(50 * (B.rank : ℝ) * κ))
      have hnonneg : 0 ≤ 50 * (B.rank : ℝ) * κ := by positivity
      linarith
    have hmul :
        Real.exp (-(50 * (B.rank : ℝ) * κ)) * (Nat.card ↥(ρ • B) : ℝ) ≤
          (Nat.card ↥(((1 - κ) * ρ) • B) : ℝ) := by
      rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      rw [div_le_iff₀ hpos2] at hexp_le
      linarith
    calc (1 - 100 * (B.rank : ℝ) * κ) * (Nat.card ↥(ρ • B) : ℝ)
        ≤ Real.exp (-(50 * (B.rank : ℝ) * κ)) * (Nat.card ↥(ρ • B) : ℝ) :=
          mul_le_mul_of_nonneg_right hlower hpos1.le
      _ ≤ (Nat.card ↥(((1 - κ) * ρ) • B) : ℝ) := hmul
  · intro κ hκ₀ hκ
    rw [rank_smul] at hκ ⊢
    rw [← mul_smul]
    have hκ_le : κ ≤ 1 / 100 := by
      have : (100 * (B.rank : ℝ))⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h100
      linarith
    have hslope := hright_slope ((1 + κ) * ρ) (by nlinarith) (by nlinarith)
    have hdiff_le :
        Real.log (Nat.card ↥(((1 + κ) * ρ) • B) : ℝ) - Real.log (Nat.card ↥(ρ • B) : ℝ) ≤
          50 * (B.rank : ℝ) * κ := by
      have hnonneg : 0 ≤ 50 * (B.rank : ℝ) * κ := by positivity
      have : 50 * (B.rank : ℝ) * ((1 + κ) * ρ - ρ) = 50 * (B.rank : ℝ) * κ * ρ := by ring
      nlinarith
    have hpos1 : (0 : ℝ) < Nat.card ↥(ρ • B) := Nat.cast_pos.mpr (hN_pos ρ)
    have hpos2 : (0 : ℝ) < Nat.card ↥(((1 + κ) * ρ) • B) := Nat.cast_pos.mpr (hN_pos _)
    have hexp_le :
        (Nat.card ↥(((1 + κ) * ρ) • B) : ℝ) / (Nat.card ↥(ρ • B) : ℝ) ≤
          Real.exp (50 * (B.rank : ℝ) * κ) := by
      rw [← Real.exp_log (div_pos hpos2 hpos1), Real.log_div hpos2.ne' hpos1.ne']
      exact Real.exp_le_exp.mpr hdiff_le
    have hu_le : 50 * (B.rank : ℝ) * κ ≤ 2⁻¹ := by
      have h1 : (B.rank : ℝ) * κ ≤ 100⁻¹ := by
        have := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 100 * B.rank)
        rw [mul_inv_cancel₀ (by positivity)] at this
        linarith
      linarith
    have hupper := exp_le_one_add_two_mul (by positivity : 0 ≤ 50 * (B.rank : ℝ) * κ) hu_le
    rw [div_le_iff₀ hpos1] at hexp_le
    calc (Nat.card ↥(((1 + κ) * ρ) • B) : ℝ)
        ≤ Real.exp (50 * (B.rank : ℝ) * κ) * (Nat.card ↥(ρ • B) : ℝ) := hexp_le
      _ ≤ (1 + 2 * (50 * (B.rank : ℝ) * κ)) * (Nat.card ↥(ρ • B) : ℝ) :=
          mul_le_mul_of_nonneg_right hupper hpos1.le
      _ = (1 + 100 * (B.rank : ℝ) * κ) * (Nat.card ↥(ρ • B) : ℝ) := by ring

/-- **Bohr Set Regularity**. Any Bohr set can be dilated by a small amount to become a regular Bohr
set. -/
lemma regularity (B : BohrSet G) : ∃ ρ : ℝ, 2⁻¹ ≤ ρ ∧ ρ ≤ 1 ∧ (ρ • B).IsRegular := by
  classical
  by_cases hd0 : B.rank = 0
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    constructor <;> intro κ hκ₀ hκ
    · simp only [rank_smul, hd0, Nat.cast_zero, mul_zero, inv_zero] at hκ ⊢
      have hκz : κ = 0 := le_antisymm hκ hκ₀
      simp [hκz]
    · simp only [rank_smul, hd0, Nat.cast_zero, mul_zero, inv_zero] at hκ ⊢
      have hκz : κ = 0 := le_antisymm hκ hκ₀
      simp [hκz]
  have hd_pos : 0 < B.rank := Nat.pos_of_ne_zero hd0
  have hdR : (0 : ℝ) < B.rank := Nat.cast_pos.mpr hd_pos
  have : Fintype G := Fintype.ofFinite G
  let N (t : ℝ) : ℕ := Nat.card ↥(t • B)
  have hN_pos : ∀ t : ℝ, 0 < N t := fun t ↦ by
    dsimp only [N]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨0, BohrSet.zero_mem⟩⟩
  have hN_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → N s ≤ N t := by
    intro s t hs hst
    have hle : s • B ≤ t • B := fun ψ ↦ by
      simp only [ewidth_smul]
      split_ifs
      · gcongr
        rw [← NNReal.coe_le_coe, Real.coe_nnabs, Real.coe_nnabs,
          abs_of_nonneg hs, abs_of_nonneg (hs.trans hst)]
        exact hst
      · exact le_rfl
    dsimp only [N]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let f : ↥(s • B) → ↥(t • B) := fun x ↦ ⟨x.val, chordSet_mono hle x.property⟩
    exact Fintype.card_le_of_injective f fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : ↥(t • B) → G) h)
  let g (t : ℝ) : ℝ := Real.log (N t : ℝ)
  have hg_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → g s ≤ g t := fun {s t} hs hst ↦
    Real.log_le_log (Nat.cast_pos.mpr (hN_pos s)) (Nat.cast_le.mpr (hN_mono hs hst))
  let θ (x : G) : ℝ :=
    B.frequencies.sup' (Finset.card_pos.mp hd_pos) fun ψ ↦
      if (B.width ψ : ℝ) = 0 then 0 else ‖1 - ψ x‖ / (B.width ψ : ℝ)
  have hmem_iff : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x : G,
      x ∈ (t • B).chordSet ↔ x ∈ B.chordSet ∧ θ x ≤ t := by
    intro t ht0 ht1 x
    constructor
    · intro hx
      have hxB : x ∈ B.chordSet := by
        have hle : t • B ≤ B := by
          simpa using (show t • B ≤ (1 : ℝ) • B from fun ψ ↦ by
            simp only [ewidth_smul]
            split_ifs
            · gcongr
              rw [← NNReal.coe_le_coe, Real.coe_nnabs, Real.coe_nnabs,
                abs_of_pos ht0, abs_of_pos one_pos]
              exact ht1
            · exact le_rfl)
        exact chordSet_mono hle hx
      refine ⟨hxB, Finset.sup'_le _ _ fun ψ hψ ↦ ?_⟩
      split_ifs with hw0
      · exact ht0.le
      · have hw_pos : 0 < (B.width ψ : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hw0)
        rw [div_le_iff₀ hw_pos]
        have hxψ := (mem_chordSet_iff_norm_width.mp hx) (by simpa using hψ)
        rw [width_smul_apply, NNReal.coe_mul, Real.coe_nnabs, abs_of_pos ht0] at hxψ
        exact hxψ
    · rintro ⟨hxB, hθ⟩
      rw [mem_chordSet_iff_norm_width]
      intro ψ hψ
      rw [frequencies_smul] at hψ
      rw [width_smul_apply, NNReal.coe_mul, Real.coe_nnabs, abs_of_pos ht0]
      have hxψ := (mem_chordSet_iff_norm_width.mp hxB) hψ
      by_cases hw0 : (B.width ψ : ℝ) = 0
      · rw [hw0, mul_zero]
        simpa [hw0] using hxψ
      · have hw_pos : 0 < (B.width ψ : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hw0)
        have hle := (Finset.le_sup' (f := fun ψ ↦
          if (B.width ψ : ℝ) = 0 then 0 else ‖1 - ψ x‖ / (B.width ψ : ℝ)) hψ).trans hθ
        simp only [hw0, ↓reduceIte] at hle
        exact (div_le_iff₀ hw_pos).mp hle
  let jumpSet : Finset ℝ :=
    (Finset.univ.filter fun x : G ↦ x ∈ B.chordSet ∧ 2⁻¹ < θ x ∧ θ x ≤ 1).image θ
  let pts : List ℝ := jumpSet.sort (· ≤ ·)
  have hpts_pair : pts.Pairwise (· < ·) :=
    ((jumpSet.pairwise_sort (· ≤ ·)).and (jumpSet.sort_nodup (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.left h.right
  have hpts_mem : ∀ s ∈ pts, 2⁻¹ < s ∧ s ≤ 1 := by
    intro s hs
    have hjs : s ∈ jumpSet := (Finset.mem_sort _).mp hs
    rcases Finset.mem_image.mp hjs with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).right.right
  have hN_eq_of_no_jump : ∀ {a b : ℝ}, 2⁻¹ ≤ a → a ≤ b → b ≤ 1 →
      (∀ s ∈ pts, ¬ (a < s ∧ s ≤ b)) → N b = N a := by
    intro a b ha hab hb hno
    dsimp only [N]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hset : (b • B).chordSet = (a • B).chordSet := by
      ext x
      rw [hmem_iff (by linarith) hb, hmem_iff (by linarith) (hab.trans hb)]
      refine and_congr_right fun hxB ↦ ⟨fun hθb ↦ ?_, fun hθa ↦ hθa.trans hab⟩
      by_contra hlt
      push Not at hlt
      have hmem_js : θ x ∈ jumpSet := Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB, ha.trans_lt hlt, hθb.trans hb⟩, rfl⟩
      exact hno (θ x) ((Finset.mem_sort _).mpr hmem_js) ⟨hlt, hθb⟩
    exact Fintype.card_congr
      ⟨fun x ↦ ⟨x.val, hset ▸ x.property⟩, fun x ↦ ⟨x.val, hset.symm ▸ x.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  set jumps := mkJumps g (2⁻¹ : ℝ) pts
  obtain ⟨hj_pair, hj_nn, hj_sum, hj_g⟩ :=
    mkJumps_props hg_mono (fun ha hab hb hno ↦ by simp only [g, hN_eq_of_no_jump ha hab hb hno])
      (2⁻¹ : ℝ) pts le_rfl hpts_mem hpts_pair
  have hj_diff : ∀ {x y : ℝ}, 2⁻¹ ≤ x → x ≤ y → y ≤ 1 →
      g y - g x = ((jumps.filter fun p ↦ x < p.fst ∧ p.fst ≤ y).map Prod.snd).sum := by
    intro x y hx hxy hy
    have hcov : ∀ s ∈ pts, s ≤ (2⁻¹ : ℝ) ∨ s ∈ pts := fun _ hs ↦ Or.inr hs
    have hy_eq := hj_g y (hx.trans hxy) hy hcov
    have hx_eq := hj_g x hx (hxy.trans hy) hcov
    have hsplit : ∀ xs : List (ℝ × ℝ),
        ((xs.filter fun p ↦ p.fst ≤ y).map Prod.snd).sum =
        ((xs.filter fun p ↦ p.fst ≤ x).map Prod.snd).sum +
        ((xs.filter fun p ↦ x < p.fst ∧ p.fst ≤ y).map Prod.snd).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons p ps ihp =>
        by_cases hpx : p.fst ≤ x
        · have hpy : p.fst ≤ y := hpx.trans hxy
          simp [hpx, hpy, not_lt.mpr hpx, ihp, add_assoc]
        · push Not at hpx
          by_cases hpy : p.fst ≤ y
          · simp [not_le.mpr hpx, hpx, hpy, ihp]
            ring
          · simp [not_le.mpr hpx, hpy, ihp]
    have hsj : ((jumps.filter fun p ↦ p.fst ≤ y).map Prod.snd).sum =
        ((jumps.filter fun p ↦ p.fst ≤ x).map Prod.snd).sum +
        ((jumps.filter fun p ↦ x < p.fst ∧ p.fst ≤ y).map Prod.snd).sum := hsplit jumps
    change g y = g 2⁻¹ + ((jumps.filter fun p ↦ p.fst ≤ y).map Prod.snd).sum at hy_eq
    change g x = g 2⁻¹ + ((jumps.filter fun p ↦ p.fst ≤ x).map Prod.snd).sum at hx_eq
    linarith
  have htotal_sum_lt : (jumps.map Prod.snd).sum < 3 * (B.rank : ℝ) := by
    have hlast_le1 : pts.getLastD (2⁻¹ : ℝ) ≤ 1 := by
      by_cases hne : pts = []
      · simp [hne]; norm_num
      · exact (hpts_mem _ (getLastD_mem_of_ne_nil _ hne)).right
    have hlast_ge : (2⁻¹ : ℝ) ≤ pts.getLastD (2⁻¹ : ℝ) := by
      by_cases hne : pts = []
      · simp [hne]
      · exact (hpts_mem _ (getLastD_mem_of_ne_nil _ hne)).left.le
    have hle_g1 : (jumps.map Prod.snd).sum ≤ g 1 - g (2⁻¹ : ℝ) := by
      rw [hj_sum]
      linarith [hg_mono (by linarith) hlast_le1]
    have hcard_bound : (N 1 : ℝ) ≤ (18 : ℝ) ^ B.rank * (N (2⁻¹ : ℝ) : ℝ) := by
      have h1 : N 1 = Nat.card B := by simp [N]
      rw [h1]
      exact_mod_cast card_le_pow_mul_half B
    have hg_bound : g 1 - g (2⁻¹ : ℝ) ≤ (B.rank : ℝ) * Real.log 18 := by
      have hpos1 : (0 : ℝ) < N 1 := Nat.cast_pos.mpr (hN_pos 1)
      have hpos2 : (0 : ℝ) < N (2⁻¹ : ℝ) := Nat.cast_pos.mpr (hN_pos (2⁻¹ : ℝ))
      have hlog := Real.log_le_log hpos1 hcard_bound
      rw [Real.log_mul (by positivity) hpos2.ne', Real.log_pow] at hlog
      linarith
    have hlog18_lt3 : Real.log 18 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
      have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
        rw [← Real.exp_natCast_mul]; norm_num
      linarith [show (18 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
    calc (jumps.map Prod.snd).sum ≤ g 1 - g (2⁻¹ : ℝ) := hle_g1
      _ ≤ (B.rank : ℝ) * Real.log 18 := hg_bound
      _ < (B.rank : ℝ) * 3 := mul_lt_mul_of_pos_left hlog18_lt3 hdR
      _ = 3 * (B.rank : ℝ) := mul_comm _ _
  set c : ℝ := 50 * (B.rank : ℝ)
  have hc : 0 < c := by positivity
  have hsum_div_lt : (jumps.map Prod.snd).sum / c < 3 / 50 := by
    rw [div_lt_iff₀ hc]
    linarith
  obtain ⟨ρ, hρ_Icc, hright_slope, hleft_slope⟩ :=
    exists_two_sided_slope_point hc hj_pair hj_nn hj_diff hsum_div_lt
  exact ⟨ρ, by linarith [hρ_Icc.left], by linarith [hρ_Icc.right],
    isRegular_of_slope_bounds hd_pos hρ_Icc.left hρ_Icc.right hright_slope hleft_slope⟩

end BohrSet
