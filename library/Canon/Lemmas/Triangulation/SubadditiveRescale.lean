/-
The sublevel sets of subadditive functions on a simplicial complex near a full subcomplex.
-/
import Canon.Lemmas.Triangulation.GaugeRescale
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sublevel sets of subadditive functions near a full subcomplex

Fix a set `s` of vertices of a finite simplicial complex.  Let `φ` be a function that is positively
homogeneous and subadditive in the barycentric coordinates, positive on the full subcomplex spanned
by `s` and negative on the full subcomplex spanned by the other vertices.  On every segment between
the two subcomplexes `φ` then changes its sign exactly once.  So the set `φ ≤ 0` can be moved along
these segments onto the set of the points with at most half of their weight on `s`.

## Main results

* `TriangulationB.bijOn_sublevelMap`: the two sets correspond.
-/

open Set

namespace TriangulationB

open AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι]

/-- The weight of a point on a set of vertices. -/
noncomputable def weight (s : Set ι) (x : ι → ℝ) : ℝ := ∑ v, s.indicator x v

/-- The point with the weight `t` on `s` whose parts on `s` and off `s` are proportional to those of
`x`. -/
noncomputable def reweight (s : Set ι) (x : ι → ℝ) (t : ℝ) : ι → ℝ :=
  t • (weight s x)⁻¹ • s.indicator x + (1 - t) • (1 - weight s x)⁻¹ • sᶜ.indicator x

/-- The map that moves the set `φ ≤ 0` onto the set of the points with at most half of their weight
on `s`. -/
noncomputable def sublevelMap (φ : (ι → ℝ) → ℝ) (s : Set ι) (x : ι → ℝ) : ι → ℝ :=
  (2 * weight s x - φ x)⁻¹ •
    (s.indicator x + ((weight s x - φ x) / (1 - weight s x)) • sᶜ.indicator x)

variable {s : Set ι} {x : ι → ℝ} {t r : ℝ}

theorem weight_add_weight_compl (hx : x ∈ stdSimplex ℝ ι) : weight s x + weight sᶜ x = 1 := by
  rw [weight, weight, ← Finset.sum_add_distrib, ← hx.2]
  exact Finset.sum_congr rfl fun v _ => congrFun (Set.indicator_self_add_compl s x) v

theorem weight_nonneg (hx : x ∈ stdSimplex ℝ ι) : 0 ≤ weight s x :=
  Finset.sum_nonneg fun v _ => indicator_apply_nonneg s hx.1 v

theorem weight_le_one (hx : x ∈ stdSimplex ℝ ι) : weight s x ≤ 1 := by
  rw [← weight_add_weight_compl (s := s) hx]
  exact le_add_of_nonneg_right (weight_nonneg hx)

/-- A point without weight on `s` vanishes there. -/
theorem indicator_eq_zero_of_weight (hx : x ∈ stdSimplex ℝ ι) (h : weight s x = 0) :
    s.indicator x = 0 :=
  funext fun v => (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    indicator_apply_nonneg s hx.1 v).1 h v (Finset.mem_univ v)

theorem indicator_reweight :
    s.indicator (reweight s x t) = t • (weight s x)⁻¹ • s.indicator x := by
  funext v
  by_cases hv : v ∈ s <;> simp [reweight, hv]

theorem indicator_compl_reweight :
    sᶜ.indicator (reweight s x t) = (1 - t) • (1 - weight s x)⁻¹ • sᶜ.indicator x := by
  funext v
  by_cases hv : v ∈ s <;> simp [reweight, hv]

theorem weight_reweight (h : weight s x ≠ 0) : weight s (reweight s x t) = t := by
  rw [weight, indicator_reweight]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [← weight, inv_mul_cancel₀ h, mul_one]

/-- Only the proportions of the two parts matter. -/
theorem reweight_reweight (h : weight s x ≠ 0) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    reweight s (reweight s x t) r = reweight s x r := by
  rw [reweight, weight_reweight h, indicator_reweight, indicator_compl_reweight,
    inv_smul_smul₀ h0, inv_smul_smul₀ (sub_ne_zero.2 h1.symm), reweight]

theorem reweight_weight (h0 : weight s x ≠ 0) (h1 : weight s x ≠ 1) :
    reweight s x (weight s x) = x := by
  rw [reweight, smul_inv_smul₀ h0, smul_inv_smul₀ (sub_ne_zero.2 h1.symm),
    Set.indicator_self_add_compl]

theorem reweight_mem_stdSimplex (hx : x ∈ stdSimplex ℝ ι) (h0 : weight s x ≠ 0)
    (h1 : weight s x ≠ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) : reweight s x t ∈ stdSimplex ℝ ι := by
  have hw : 0 ≤ weight s x := weight_nonneg hx
  have hw' : 0 ≤ 1 - weight s x := sub_nonneg.2 (weight_le_one hx)
  refine ⟨fun v => add_nonneg (mul_nonneg ht (mul_nonneg (inv_nonneg.2 hw)
    (indicator_apply_nonneg s hx.1 v))) (mul_nonneg (sub_nonneg.2 ht') (mul_nonneg
      (inv_nonneg.2 hw') (indicator_apply_nonneg sᶜ hx.1 v))), ?_⟩
  have h2 : weight sᶜ x = 1 - weight s x := eq_sub_of_add_eq' (weight_add_weight_compl hx)
  simp only [reweight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [← weight, ← weight, h2, inv_mul_cancel₀ h0, inv_mul_cancel₀ (sub_ne_zero.2 h1.symm)]
  ring

theorem reweight_eq_zero {v : ι} (h : x v = 0) : reweight s x t v = 0 := by
  by_cases hv : v ∈ s <;> simp [reweight, hv, h]

/-- Between the weights `0` and `r` the points lie on a segment. -/
theorem reweight_eq_add (hr : r ≠ 0) :
    reweight s x t = (t / r) • reweight s x r + (1 - t / r) • reweight s x 0 := by
  have h : t / r * r = t := div_mul_cancel₀ t hr
  simp only [reweight, smul_add, smul_smul, zero_mul, sub_zero, one_mul, zero_smul, zero_add,
    add_assoc, ← add_smul, ← mul_assoc]
  rw [h]
  congr 3
  linear_combination (1 - weight s x)⁻¹ * h

section Sublevel

variable {φ : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}

/-- A point without weight on `s` stays. -/
theorem sublevelMap_of_weight (hx : x ∈ stdSimplex ℝ ι) (h0 : weight s x = 0) (h : φ x ≠ 0) :
    sublevelMap φ s x = x := by
  rw [sublevelMap, indicator_eq_zero_of_weight hx h0, h0, mul_zero, zero_sub, sub_zero, div_one,
    zero_add, inv_smul_smul₀ (neg_ne_zero.2 h)]
  conv_rhs => rw [← Set.indicator_self_add_compl s x, indicator_eq_zero_of_weight hx h0, zero_add]

/-- A point with weight on `s` moves on its segment. -/
theorem sublevelMap_eq_reweight (h0 : weight s x ≠ 0) (h1 : 2 * weight s x - φ x ≠ 0) :
    sublevelMap φ s x = reweight s x (weight s x / (2 * weight s x - φ x)) := by
  rw [sublevelMap, reweight, smul_add, smul_smul, smul_smul, smul_smul]
  congr 2
  · field_simp
  · field_simp
    ring

variable (hX : ∀ x ∈ X, x ∈ stdSimplex ℝ ι)
  (hoff : ∀ x ∈ X, weight s x = 0 → φ x < 0) (hon : ∀ x ∈ X, weight s x = 1 → 0 < φ x)
include hX hoff

theorem weight_sub_pos (hx : x ∈ X) (h : φ x ≤ 0) : 0 < weight s x - φ x := by
  rcases (weight_nonneg (s := s) (hX x hx)).eq_or_lt with h0 | h0
  · have := hoff x hx h0.symm
    linarith
  · linarith

theorem two_mul_weight_sub_pos (hx : x ∈ X) (h : φ x ≤ 0) : 0 < 2 * weight s x - φ x := by
  have h1 := weight_sub_pos hX hoff hx h
  have h2 := weight_nonneg (s := s) (hX x hx)
  linarith

/-- The weight of the image. -/
theorem weight_sublevelMap (hx : x ∈ X) (h : φ x ≤ 0) :
    weight s (sublevelMap φ s x) = weight s x / (2 * weight s x - φ x) := by
  have h2 := (two_mul_weight_sub_pos hX hoff hx h).ne'
  by_cases h0 : weight s x = 0
  · rw [sublevelMap_of_weight (hX x hx) h0 (hoff x hx h0).ne, h0, zero_div]
  · rw [sublevelMap_eq_reweight h0 h2, weight_reweight h0]

include hon

omit hoff in
theorem weight_lt_one (hx : x ∈ X) (h : φ x ≤ 0) : weight s x < 1 :=
  (weight_le_one (hX x hx)).lt_of_ne fun h1 => (hon x hx h1).not_ge h

/-- The map keeps the coordinates that vanish, and no others vanish. -/
theorem sublevelMap_eq_zero_iff (hx : x ∈ X) (h : φ x ≤ 0) (v : ι) :
    sublevelMap φ s x v = 0 ↔ x v = 0 := by
  have h1 := (two_mul_weight_sub_pos hX hoff hx h).ne'
  have h2 := (weight_sub_pos hX hoff hx h).ne'
  have h3 := (sub_pos.2 (weight_lt_one hX hon hx h)).ne'
  by_cases hv : v ∈ s <;> simp [sublevelMap, hv, h1, h2, h3]

/-- The map is continuous where `φ ≤ 0`. -/
theorem continuousOn_sublevelMap (hφ : Continuous φ) :
    ContinuousOn (sublevelMap φ s) {x ∈ X | φ x ≤ 0} := by
  have hw : Continuous (weight s) :=
    continuous_finsetSum _ fun v _ => (continuous_apply v).comp (continuous_indicator_pi s)
  refine ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun x hx =>
    (two_mul_weight_sub_pos hX hoff hx.1 hx.2).ne') ?_
  refine (continuous_indicator_pi s).continuousOn.add (ContinuousOn.smul
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
      (sub_pos.2 (weight_lt_one hX hon hx.1 hx.2)).ne')
    (continuous_indicator_pi sᶜ).continuousOn)

variable (hXs : ∀ x ∈ X, ∀ y ∈ stdSimplex ℝ ι, (∀ v, x v = 0 → y v = 0) → y ∈ X)
  (hφ : Continuous φ) (hmul : ∀ (c : ℝ) (x), 0 ≤ c → φ (c • x) = c * φ x)
  (hadd : ∀ x y, φ (x + y) ≤ φ x + φ y)
include hXs hφ hmul hadd

/-- **The sublevel set of a subadditive function.**  The set `φ ≤ 0` corresponds to the set of the
points with at most half of their weight on `s`. -/
theorem bijOn_sublevelMap :
    BijOn (sublevelMap φ s) {x ∈ X | φ x ≤ 0} {x ∈ X | weight s x ≤ 1 / 2} := by
  have hmem : ∀ {x t}, x ∈ X → weight s x ≠ 0 → weight s x ≠ 1 → 0 ≤ t → t ≤ 1 →
      reweight s x t ∈ X := fun {x t} hx h0 h1 ht ht' =>
    hXs x hx _ (reweight_mem_stdSimplex (hX x hx) h0 h1 ht ht') fun v => reweight_eq_zero
  refine ⟨fun x ⟨hx, h⟩ => ⟨?_, ?_⟩, ?_, fun z ⟨hz, h⟩ => ?_⟩
  · have h1 := two_mul_weight_sub_pos hX hoff hx h
    by_cases h0 : weight s x = 0
    · rwa [sublevelMap_of_weight (hX x hx) h0 (hoff x hx h0).ne]
    · rw [sublevelMap_eq_reweight h0 h1.ne']
      refine hmem hx h0 (weight_lt_one hX hon hx h).ne
        (div_nonneg (weight_nonneg (hX x hx)) h1.le) ((div_le_one h1).2 ?_)
      have := weight_sub_pos hX hoff hx h
      linarith
  · rw [weight_sublevelMap hX hoff hx h, div_le_iff₀ (two_mul_weight_sub_pos hX hoff hx h)]
    linarith
  · -- the image lies on the same segment
    have hseg : ∀ {x}, x ∈ X → φ x ≤ 0 → weight s x ≠ 0 → ∀ r,
        reweight s (sublevelMap φ s x) r = reweight s x r := fun {x} hx hφx h0 r => by
      have h1 := two_mul_weight_sub_pos hX hoff hx hφx
      have h2 := weight_sub_pos hX hoff hx hφx
      rw [sublevelMap_eq_reweight h0 h1.ne', reweight_reweight h0 (div_ne_zero h0 h1.ne')]
      rw [ne_eq, div_eq_one_iff_eq h1.ne']
      linarith
    have hself : ∀ {x}, x ∈ X → φ x ≤ 0 → weight s x ≠ 0 → reweight s x (weight s x) = x :=
      fun hx hφx h0 => reweight_weight h0 (weight_lt_one hX hon hx hφx).ne
    -- a later point of a segment does not have the same image
    have key : ∀ {x y}, x ∈ X → φ x ≤ 0 → y ∈ X → φ y ≤ 0 → sublevelMap φ s x = sublevelMap φ s y →
        weight s x ≠ 0 → weight s y ≠ 0 → ¬weight s x < weight s y := by
      intro x y hx hφx hy hφy hxy hx0 hy0 hlt
      have hq := hoff _ (hmem hx hx0 (weight_lt_one hX hon hx hφx).ne le_rfl zero_le_one)
        (weight_reweight hx0)
      have hy' : reweight s x (weight s y) = y := by
        rw [← hseg hx hφx hx0, hxy, hseg hy hφy hy0, hself hy hφy hy0]
      have h1 := reweight_eq_add (s := s) (x := x) (t := weight s x) hy0
      rw [hself hx hφx hx0, hy'] at h1
      have hy1 : 0 < weight s y := (weight_nonneg (hX y hy)).lt_of_ne' hy0
      have hlt' : 0 < 1 - weight s x / weight s y := sub_pos.2 ((div_lt_one hy1).2 hlt)
      have h2 := hadd ((weight s x / weight s y) • y)
        ((1 - weight s x / weight s y) • reweight s x 0)
      rw [← h1, hmul _ _ (div_nonneg (weight_nonneg (hX x hx)) hy1.le), hmul _ _ hlt'.le] at h2
      have h3 := congrArg (weight s) hxy
      rw [weight_sublevelMap hX hoff hx hφx, weight_sublevelMap hX hoff hy hφy,
        div_eq_div_iff (two_mul_weight_sub_pos hX hoff hx hφx).ne'
          (two_mul_weight_sub_pos hX hoff hy hφy).ne'] at h3
      have h4 : weight s x / weight s y * φ y = φ x := by
        field_simp
        linarith
      have h5 := mul_neg_of_pos_of_neg hlt' hq
      linarith
    rintro x ⟨hx, hφx⟩ y ⟨hy, hφy⟩ hxy
    have h3 := congrArg (weight s) hxy
    rw [weight_sublevelMap hX hoff hx hφx, weight_sublevelMap hX hoff hy hφy] at h3
    by_cases hx0 : weight s x = 0
    · have hy0 : weight s y = 0 := by
        rw [hx0, zero_div, eq_comm, div_eq_zero_iff] at h3
        exact h3.resolve_right (two_mul_weight_sub_pos hX hoff hy hφy).ne'
      rwa [sublevelMap_of_weight (hX x hx) hx0 (hoff x hx hx0).ne,
        sublevelMap_of_weight (hX y hy) hy0 (hoff y hy hy0).ne] at hxy
    · have hy0 : weight s y ≠ 0 := fun hy0 => by
        rw [hy0, zero_div, div_eq_zero_iff] at h3
        exact h3.elim hx0 (two_mul_weight_sub_pos hX hoff hx hφx).ne'
      have h4 : weight s x = weight s y := le_antisymm
        (not_lt.1 (key hy hφy hx hφx hxy.symm hy0 hx0)) (not_lt.1 (key hx hφx hy hφy hxy hx0 hy0))
      rw [← hself hx hφx hx0, ← hseg hx hφx hx0, hxy, hseg hy hφy hy0, h4, hself hy hφy hy0]
  · by_cases h0 : weight s z = 0
    · exact ⟨z, ⟨hz, (hoff z hz h0).le⟩, sublevelMap_of_weight (hX z hz) h0 (hoff z hz h0).ne⟩
    have hw : 0 < weight s z := (weight_nonneg (hX z hz)).lt_of_ne' h0
    have h1 : weight s z ≠ 1 := fun h1 => by norm_num [h1] at h
    have hm : ∀ {t}, 0 ≤ t → t ≤ 1 → reweight s z t ∈ X := fun ht ht' => hmem hz h0 h1 ht ht'
    -- the sign changes at a point of the segment where the image has the weight of `z`
    let f : ℝ → ℝ := fun t => t * (1 - 2 * weight s z) + weight s z * φ (reweight s z t)
    have hf : Continuous f := by
      unfold f reweight
      fun_prop
    have hf0 : f 0 < 0 := by
      have := mul_neg_of_pos_of_neg hw (hoff _ (hm le_rfl zero_le_one) (weight_reweight h0))
      simpa [f] using this
    have hf1 : 0 < f 1 := by
      have := mul_pos hw (hon _ (hm zero_le_one le_rfl) (weight_reweight h0))
      simp only [f]
      linarith
    obtain ⟨t, ⟨ht, ht'⟩, hft⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
      ⟨hf0.le, hf1.le⟩
    have ht0 : t ≠ 0 := fun e => hf0.ne (e ▸ hft)
    have ht1 : t ≠ 1 := fun e => hf1.ne' (e ▸ hft)
    have hwt : weight s (reweight s z t) = t := weight_reweight h0
    have h2 : weight s z * (2 * t - φ (reweight s z t)) = t := by
      simp only [f] at hft
      linarith
    have hφ0 : φ (reweight s z t) ≤ 0 := by
      have h3 : 0 ≤ t * (1 - 2 * weight s z) := mul_nonneg ht (by linarith)
      simp only [f] at hft
      exact nonpos_of_mul_nonpos_right (by linarith) hw
    refine ⟨reweight s z t, ⟨hm ht ht', hφ0⟩, ?_⟩
    have h3 : 2 * t - φ (reweight s z t) ≠ 0 := fun h3 => ht0 (by rw [← h2, h3, mul_zero])
    rw [sublevelMap_eq_reweight (hwt.symm ▸ ht0) (hwt.symm ▸ h3), hwt, reweight_reweight h0 ht0 ht1,
      (div_eq_iff h3).2 h2.symm, reweight_weight h0 h1]

end Sublevel

end TriangulationB
