/-
Elements of the stabilisers of cusps that are squares are translations.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.CuspStabiliser
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Charts
import Mathlib.Analysis.Complex.Isometry

/-!
# Translations at the cusps

In the chart of a cusp an element of its stabiliser that keeps heights is a motion of the
horospheres.  If it is the square of an isometry, the motion keeps the orientation of the plane,
so it is a translation when it has no fixed point.

## Main results

* `LowDimensionalTopology.exists_translation_of_mem_cuspStab`: in a group of squares without fixed points
  the elements of the stabiliser of a cusp that keep heights are translations.
-/

open OnePoint Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace LowDimensionalTopology

/-- The square of a linear isometry of the plane that fixes a vector other than zero is the
identity. -/
theorem apply_sq_eq_self_of_fixed (M : (EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hfix : M (M u) = u)
    (x : EuclideanSpace ℝ (Fin 2)) : M (M x) = x := by
  set e : ℂ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)) := Complex.orthonormalBasisOneI.repr with he
  obtain ⟨c, hc | hc⟩ := linear_isometry_complex (e.trans (M.trans e.symm))
  · have hN : ∀ z, M (e z) = e (rotation c z) := fun z => by
      rw [← hc]
      simp
    obtain ⟨z, rfl⟩ := e.surjective u
    obtain ⟨w, rfl⟩ := e.surjective x
    have hz : z ≠ 0 := fun h => hu (by rw [h, map_zero])
    rw [hN, hN, e.injective.eq_iff] at hfix
    rw [hN, hN, e.injective.eq_iff]
    simp only [rotation_apply] at hfix ⊢
    have h1 : (c : ℂ) * (c : ℂ) = 1 :=
      mul_right_cancel₀ hz (by rw [one_mul, mul_assoc]; exact hfix)
    rw [← mul_assoc, h1, one_mul]
  · have hN : ∀ z, M (e z) = e (Complex.conjLIE.trans (rotation c) z) := fun z => by
      rw [← hc]
      simp
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [hN, hN, e.injective.eq_iff]
    simp only [LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply, map_mul,
      Complex.conj_conj]
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp

/-- In a group of squares of isometries without fixed points, an element of the stabiliser of a
cusp that keeps heights is a translation in the chart of the cusp. -/
theorem exists_translation_of_mem_cuspStab
    {Γ : Subgroup (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (hfree : ∀ g ∈ Γ, ∀ x, g x = x → g = 1) (hsq : ∀ g ∈ Γ, ∃ h, h * h = g)
    (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) {g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2}
    (hg : g ∈ cuspStab Γ a) (hh : ∀ x, (a (g x)).height = (a x).height) :
    ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x) := by
  rcases eq_or_ne g 1 with rfl | hg1
  · exact ⟨0, fun x => ext_horiz (by simp) (by simp)⟩
  have hinf : boundaryMap (a * g * a⁻¹) ∞ = ∞ := by
    have := boundaryMap_mem_fixedBoundary_conj (a := a) hg.2
    rwa [boundaryMap_cuspPoint] at this
  obtain ⟨s, hs, L, v, hT⟩ := exists_eq_similarity_of_boundaryMap_infty hinf
  have hT' : ∀ x, a (g x) = similarity s hs L v (a x) := fun x => by
    rw [← hT]
    simp
  have hs1 : s = 1 := by
    have := hh (a.symm (mk' 0 1 one_pos))
    rw [hT', height_similarity, IsometryEquiv.apply_symm_apply, height_mk', mul_one] at this
    exact this
  subst hs1
  have hfix := fixedBoundary_eq_singleton_of_similarity hT'
    (fun x hx => hg1 (hfree g hg.1 x hx))
  obtain ⟨h, rfl⟩ := hsq g hg.1
  -- the root fixes the cusp
  have hcusp : cuspPoint a ∈ fixedBoundary h := by
    have := boundaryMap_mem_fixedBoundary_conj (a := h)
      (show cuspPoint a ∈ fixedBoundary (h * h) from hg.2)
    rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, hfix, Set.mem_singleton_iff] at this
    exact this
  have hinf' : boundaryMap (a * h * a⁻¹) ∞ = ∞ := by
    have := boundaryMap_mem_fixedBoundary_conj (a := a) hcusp
    rwa [boundaryMap_cuspPoint] at this
  obtain ⟨t, ht, M, w, hM⟩ := exists_eq_similarity_of_boundaryMap_infty hinf'
  have hsquare : ∀ y, similarity 1 one_pos L v y = similarity t ht M w (similarity t ht M w y) :=
    fun y => by
      rw [← hM, ← hT]
      simp
  -- the square of the root keeps heights and has no fixed point
  have ht1 : t = 1 := by
    have := congrArg height (hsquare (mk' 0 1 one_pos))
    simp only [height_similarity, height_mk', mul_one] at this
    nlinarith
  subst ht1
  have hLM : ∀ u, L u + v = M (M u) + (M w + w) := fun u => by
    have := congrArg horiz (hsquare (mk' u 1 one_pos))
    simp only [horiz_similarity, horiz_mk', one_smul, map_add] at this
    rw [this, add_assoc]
  have hv : v = M w + w := by simpa using hLM 0
  have hL : ∀ u, L u = M (M u) := fun u => by
    have := hLM u
    rwa [← hv, add_left_inj] at this
  refine ⟨v, fun x => ?_⟩
  rw [hT']
  by_cases hker : ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧ M (M u) = u
  · obtain ⟨u, hu, hu'⟩ := hker
    rw [show L = .refl ℝ _ from LinearIsometryEquiv.ext fun y =>
      (hL y).trans (apply_sq_eq_self_of_fixed M hu hu' y)]
  -- otherwise the motion has a fixed point
  push Not at hker
  set D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    (L.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) -
    (LinearMap.id (R := ℝ) (M := (EuclideanSpace ℝ (Fin 2)))) with hD
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun u hu => by_contra fun hu0 => hker u hu0 ?_
    simpa [hD, sub_eq_zero, hL] using hu
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hinj (-v)
  refine absurd (hfree _ hg.1 (a.symm (mk' u 1 one_pos)) (a.injective ?_)) hg1
  rw [hT', IsometryEquiv.apply_symm_apply]
  refine ext_horiz ?_ (by simp)
  have hu' : L u - u = -v := by simpa [hD] using hu
  simp only [horiz_similarity, horiz_mk', one_smul]
  rw [show L u = -v + u from sub_eq_iff_eq_add.1 hu']
  abel

end LowDimensionalTopology
