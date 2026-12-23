/-
The zero of a constant vector modulo a linear field.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A constant vector modulo a linear field

A family of isomorphisms of the product of the plane and the line with a three-dimensional space
takes the time direction to a linear field.  A constant vector then gives a field on the plane, and
the determinant of its derivative at the zero is that of the linear field.

## Main results

* `Manifold3.exists_quotient_field`: the zero of a constant vector modulo a linear field.
-/

open Filter Topology

noncomputable section

namespace Manifold3

/-- A linear map of the product of the plane and the line that fixes the direction of the line has
the determinant of the map that it induces on the plane. -/
theorem det_eq_det_fst_comp_inl {S : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ} (h : S (0, 1) = (0, 1)) :
    LinearMap.det S =
      LinearMap.det (LinearMap.fst ℝ ℂ ℝ ∘ₗ S ∘ₗ LinearMap.inl ℝ ℂ ℝ) := by
  have hS : ∀ x ∈ LinearMap.ker (LinearMap.fst ℝ ℂ ℝ), S x = x := fun x hx => by
    obtain ⟨z, t⟩ := x
    obtain rfl : z = 0 := hx
    have ht : ((0, t) : ℂ × ℝ) = t • ((0, 1) : ℂ × ℝ) := by simp
    rw [ht, map_smul, h]
  have hle : LinearMap.ker (LinearMap.fst ℝ ℂ ℝ) ≤
      (LinearMap.ker (LinearMap.fst ℝ ℂ ℝ)).comap S := fun x hx => by
    rw [Submodule.mem_comap, hS x hx]
    exact hx
  have h1 : S.restrict hle = LinearMap.id := LinearMap.ext fun x => Subtype.ext (hS x x.2)
  let q := (LinearMap.fst ℝ ℂ ℝ).quotKerEquivOfSurjective LinearMap.fst_surjective
  rw [LinearMap.det_eq_det_mul_det _ S hle, h1, LinearMap.det_id, one_mul,
    ← LinearMap.det_conj _ q]
  congr 1
  refine LinearMap.ext fun z => ?_
  have hz : q.symm z = Submodule.Quotient.mk (z, 0) := (LinearEquiv.symm_apply_eq _).2 rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hz]
  rfl

/-- **A constant vector modulo a linear field.**  Let the map `E` of the product of the plane and
the line to a three-dimensional space take the time direction along the plane to the linear field
`A`, and let `A` fix the vector `x = E (0, 0)`.  The constant vector `x` is the image of a vector
`(Z, α)` at every point of the plane near `0`; the plane field `Z` has a zero at `0`, and its
derivative there has the determinant of `A`. -/
theorem exists_quotient_field {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {E : ℂ × ℝ → G} {A : G →L[ℝ] G} (hE : ContDiffAt ℝ 2 E 0)
    (hb : Function.Bijective (fderiv ℝ E 0)) (hx : A (E 0) = E 0)
    (hEA : ∀ᶠ z : ℂ in 𝓝 0, fderiv ℝ E (z, 0) (0, 1) = A (E (z, 0))) :
    ∃ (Z : ℂ → ℂ) (α : ℂ → ℝ) (L : ℂ →L[ℝ] ℂ),
      (∀ᶠ z in 𝓝 0, ContinuousAt Z z ∧ ContinuousAt α z ∧
        fderiv ℝ E (z, 0) (Z z, α z) = E 0) ∧
      Z 0 = 0 ∧ α 0 = 1 ∧ HasFDerivAt Z L 0 ∧ L.det = A.det := by
  let e : (ℂ × ℝ) ≃L[ℝ] G :=
    (LinearEquiv.ofBijective (fderiv ℝ E 0 : ℂ × ℝ →ₗ[ℝ] G) hb).toContinuousLinearEquiv
  have he : (e : ℂ × ℝ →L[ℝ] G) = fderiv ℝ E 0 := rfl
  have he1 : e (0, 1) = E 0 := hEA.self_of_nhds.trans hx
  let c : ℂ → G →L[ℝ] ℂ × ℝ := fun z => ContinuousLinearMap.inverse (fderiv ℝ E (z, 0))
  have hB : ContDiffAt ℝ 1 (fun z : ℂ => fderiv ℝ E (z, 0)) 0 :=
    ContDiffAt.comp (0 : ℂ) (hE.fderiv_right (m := 1) (by norm_num))
      (contDiff_id.prodMk contDiff_const).contDiffAt
  have hc : ContDiffAt ℝ 1 c 0 :=
    ContDiffAt.comp (0 : ℂ) (g := ContinuousLinearMap.inverse) (contDiffAt_map_inverse e) hB
  have hinv : ∀ᶠ z : ℂ in 𝓝 0,
      ∃ e' : (ℂ × ℝ) ≃L[ℝ] G, (e' : ℂ × ℝ →L[ℝ] G) = fderiv ℝ E (z, 0) :=
    hB.continuousAt.eventually e.nhds
  have hc0 : c 0 = e.symm := ContinuousLinearMap.inverse_equiv e
  have hW : ContDiffAt ℝ 1 (fun z => c z (E 0)) 0 := hc.clm_apply contDiffAt_const
  have hu : HasFDerivAt (fun z : ℂ => E 0 - A (E (z, 0)))
      (-(A.comp ((e : ℂ × ℝ →L[ℝ] G).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)))) 0 := by
    have h1 : HasFDerivAt E (e : ℂ × ℝ →L[ℝ] G) ((0 : ℂ), (0 : ℝ)) :=
      (hE.differentiableAt (by norm_num)).hasFDerivAt
    exact (A.hasFDerivAt.comp (0 : ℂ) (h1.comp (0 : ℂ)
      (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt)).const_sub (E 0)
  have hd : HasFDerivAt (fun z => c z (E 0))
      ((e.symm : G →L[ℝ] ℂ × ℝ).comp
        (-(A.comp ((e : ℂ × ℝ →L[ℝ] G).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))))) 0 := by
    have h1 := ((hc.differentiableAt (by norm_num)).hasFDerivAt.clm_apply hu).const_add
      ((0, 1) : ℂ × ℝ)
    have h2 : E 0 - A (E ((0 : ℂ), (0 : ℝ))) = 0 := sub_eq_zero.2 hx.symm
    rw [h2, map_zero, add_zero, hc0] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hinv, hEA] with z ⟨e', he'⟩ hz
    have h3 : c z = e'.symm := by
      show ContinuousLinearMap.inverse _ = _
      rw [← he']
      exact ContinuousLinearMap.inverse_equiv e'
    rw [map_sub, ← hz, h3, ← he']
    simp
  refine ⟨fun z => (c z (E 0)).1, fun z => (c z (E 0)).2, (ContinuousLinearMap.fst ℝ ℂ ℝ).comp _,
    ?_, ?_, ?_, (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp 0 hd, ?_⟩
  · filter_upwards [hinv, hW.eventually (by simp)] with z ⟨e', he'⟩ hz
    refine ⟨continuous_fst.continuousAt.comp hz.continuousAt,
      continuous_snd.continuousAt.comp hz.continuousAt, ?_⟩
    show fderiv ℝ E (z, 0) (ContinuousLinearMap.inverse (fderiv ℝ E (z, 0)) (E 0)) = E 0
    rw [← he', ContinuousLinearMap.inverse_equiv]
    exact e'.apply_symm_apply _
  · simp only [hc0, ← he1]
    simp
  · simp only [hc0, ← he1]
    simp
  · have hS := det_eq_det_fst_comp_inl
      (S := (e.symm : G ≃ₗ[ℝ] ℂ × ℝ) ∘ₗ (A : G →ₗ[ℝ] G) ∘ₗ
        ((e.symm : G ≃ₗ[ℝ] ℂ × ℝ).symm : ℂ × ℝ →ₗ[ℝ] G)) (by
        show e.symm (A (e (0, 1))) = (0, 1)
        rw [he1, hx, ← he1, e.symm_apply_apply])
    rw [LinearMap.det_conj] at hS
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, hS]
    have h2 := LinearMap.det_smul (-1 : ℝ) (LinearMap.fst ℝ ℂ ℝ ∘ₗ
      ((e.symm : G ≃ₗ[ℝ] ℂ × ℝ) ∘ₗ (A : G →ₗ[ℝ] G) ∘ₗ
        ((e.symm : G ≃ₗ[ℝ] ℂ × ℝ).symm : ℂ × ℝ →ₗ[ℝ] G)) ∘ₗ LinearMap.inl ℝ ℂ ℝ)
    rw [Complex.finrank_real_complex, neg_one_sq, one_mul] at h2
    rw [← h2]
    congr 1
    ext z
    all_goals simp

end Manifold3
