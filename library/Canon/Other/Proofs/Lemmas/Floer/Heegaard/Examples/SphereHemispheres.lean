import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.SphereBigon
import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle

/-!
# Great circles and hemispheres of the round sphere

The two great circles of the bigon system, and the two components of the complement of each.
-/

noncomputable section

open Metric Set Function Module
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.Examples

/-- The plane of the equator `z₂ = 0`, as a copy of `ℂ`. -/
def equatorMap : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun z := !₂[z.re, z.im, 0]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_def, Complex.normSq_apply]
    simp
    ring_nf

/-- The plane of the meridian `z₀ = 0`, as a copy of `ℂ`. -/
def meridianMap : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun z := !₂[0, z.re, z.im]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_def, Complex.normSq_apply]
    simp
    ring_nf

theorem range_greatCircle_equatorMap : range (greatCircle equatorMap) = {z : S2 | z.1 2 = 0} := by
  refine Set.ext fun z => ⟨fun ⟨q, hq⟩ => ?_, fun hz => ?_⟩
  · subst hq
    simp [greatCircle, equatorMap]
  · have hz : z.1 2 = 0 := hz
    have h := sum_sq z
    rw [hz] at h
    refine ⟨⟨⟨z.1 0, z.1 1⟩, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext ?_⟩
    · rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
      linarith
    · refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [greatCircle, equatorMap, hz]

theorem range_greatCircle_meridianMap :
    range (greatCircle meridianMap) = {z : S2 | z.1 0 = 0} := by
  refine Set.ext fun z => ⟨fun ⟨q, hq⟩ => ?_, fun hz => ?_⟩
  · subst hq
    simp [greatCircle, meridianMap]
  · have hz : z.1 0 = 0 := hz
    have h := sum_sq z
    rw [hz] at h
    refine ⟨⟨⟨z.1 1, z.1 2⟩, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext ?_⟩
    · rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
      linarith
    · refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [greatCircle, meridianMap, hz]

/-- An open hemisphere cut off by a coordinate plane. -/
def hemisphere (i : Fin 3) (t : Bool) : Set S2 := {z | 0 < sign' t * z.1 i}

theorem isPreconnected_hemisphere (i : Fin 3) (t : Bool) : IsPreconnected (hemisphere i t) := by
  set V : Set (EuclideanSpace ℝ (Fin 3)) := {v | 0 < sign' t * v i} with hV
  have hconv : Convex ℝ V := by
    intro v hv w hw a b ha hb hab
    have hv : 0 < sign' t * v i := hv
    have hw : 0 < sign' t * w i := hw
    show 0 < sign' t * (a • v + b • w : EuclideanSpace ℝ (Fin 3)) i
    simp
    rcases ha.eq_or_lt with rfl | ha'
    · simp at hab; simp [hab, hw]
    · nlinarith [mul_pos ha' hv, mul_nonneg hb hw.le]
  have : PreconnectedSpace V := Subtype.preconnectedSpace hconv.isPreconnected
  have hne : ∀ v : V, (v : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun v h => by
    have h' : 0 < sign' t * (v : EuclideanSpace ℝ (Fin 3)) i := v.2
    simp [h] at h'
  let f : V → S2 := fun v => ⟨‖(v : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (v : EuclideanSpace ℝ (Fin 3)),
    by simp [norm_smul, hne v]⟩
  have hf : Continuous f :=
    ((continuous_subtype_val.norm.inv₀ fun v => norm_ne_zero_iff.2 (hne v)).smul
      continuous_subtype_val).subtype_mk _
  have : range f = hemisphere i t := by
    refine Set.ext fun z => ⟨?_, fun hz => ⟨⟨z.1, hz⟩, Subtype.ext ?_⟩⟩
    · rintro ⟨v, rfl⟩
      have h' : 0 < sign' t * (v : EuclideanSpace ℝ (Fin 3)) i := v.2
      show 0 < sign' t * (‖(v : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
        (v : EuclideanSpace ℝ (Fin 3))) i
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [mul_left_comm]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hne v))) h'
    · simp [f, mem_sphere_zero_iff_norm.1 z.2]
  exact this ▸ isPreconnected_range hf

/-- A point off a great circle is in the component of exactly the base point on its side. -/
theorem existsUnique_base (i : Fin 3) {b : Fin 2 → S2} (hb0 : b 0 ∈ hemisphere i true)
    (hb1 : b 1 ∈ hemisphere i false) {z : S2} (hz : z ∈ ({w : S2 | w.1 i = 0}ᶜ : Set S2)) :
    ∃! j, b j ∈ connectedComponentIn ({w : S2 | w.1 i = 0}ᶜ) z := by
  have hsub : ∀ t, hemisphere i t ⊆ ({w : S2 | w.1 i = 0}ᶜ : Set S2) := fun t w hw h => by
    have hw : 0 < sign' t * w.1 i := hw
    simp [show w.1 i = 0 from h] at hw
  have key : ∀ t, z ∈ hemisphere i t →
      connectedComponentIn ({w : S2 | w.1 i = 0}ᶜ) z = hemisphere i t := by
    intro t hzt
    refine Subset.antisymm ?_ ((isPreconnected_hemisphere i t).subset_connectedComponentIn hzt
      (hsub t))
    intro w hw
    by_contra hwt
    have hcov : connectedComponentIn ({w : S2 | w.1 i = 0}ᶜ) z ⊆
        hemisphere i t ∪ hemisphere i (!t) := fun v hv => by
      have : v.1 i ≠ 0 := connectedComponentIn_subset _ _ hv
      rcases this.lt_or_gt with h | h <;> cases t <;> simp [hemisphere, sign', h]
    have hop : ∀ s, IsOpen (hemisphere i s) := fun s =>
      isOpen_lt continuous_const (continuous_const.mul (by fun_prop))
    rcases isPreconnected_connectedComponentIn.subset_or_subset (hop t) (hop !t)
      (Set.disjoint_left.2 fun v hv hv' => by
        cases t <;> simp [hemisphere, sign'] at hv hv' <;> linarith) hcov with h | h
    · exact hwt (h hw)
    · have hz' := h (mem_connectedComponentIn hz)
      cases t <;> simp [hemisphere, sign'] at hzt hz' <;> linarith
  have hne : z.1 i ≠ 0 := hz
  rcases hne.lt_or_gt with h | h
  · refine ⟨1, by rw [key false (by simp [hemisphere, sign', h])]; exact hb1, fun j hj => ?_⟩
    rw [key false (by simp [hemisphere, sign', h])] at hj
    fin_cases j
    · simp [hemisphere, sign'] at hb0 hj; linarith
    · rfl
  · refine ⟨0, by rw [key true (by simp [hemisphere, sign', h])]; exact hb0, fun j hj => ?_⟩
    rw [key true (by simp [hemisphere, sign', h])] at hj
    fin_cases j
    · rfl
    · simp [hemisphere, sign'] at hb1 hj; linarith

end Canon.Floer.Heegaard.Examples

end
