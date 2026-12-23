/-
Vector fields on vector spaces with transverse zeros.
-/
import Canon.Manifold.Intersection
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Vector fields on vector spaces with transverse zeros

* `Manifold.transverse_zeroSection_of_equiv`: the zeros are transverse where the derivative of the
  field is an isomorphism.
-/

open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a vector field on a vector space, as a map to the tangent bundle. -/
theorem hasMFDerivAt_vectorField {f : E → E} {f' : E →L[ℝ] E} {a : E} (hf : HasFDerivAt f f' a) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun m => (⟨m, f m⟩ : TangentBundle 𝓘(ℝ, E) E)) a ((ContinuousLinearMap.id ℝ E).prod f') := by
  refine ⟨?_, ?_⟩
  · rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    simpa using hf.continuousAt
  · have h : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent a
        (fun m => (⟨m, f m⟩ : TangentBundle 𝓘(ℝ, E) E)) = fun m => (m, f m) := by
      funext m
      simp [writtenInExtChartAt, chartAt_self_eq]
      rfl
    rw [h]
    exact ((hasFDerivAt_id a).prodMk hf).hasFDerivWithinAt

/-- A vector field on a vector space has transverse zeros if its derivatives there are bijective. -/
theorem transverse_zeroSection_of_equiv {f : E → E}
    (hf : ∀ a, f a = 0 → ∃ f' : E ≃L[ℝ] E, HasFDerivAt f (f' : E →L[ℝ] E) a) :
    Transverse 𝓘(ℝ, E) 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun m => (⟨m, f m⟩ : TangentBundle 𝓘(ℝ, E) E)) fun m => ⟨m, 0⟩ := by
  intro a b h
  obtain ⟨rfl, h⟩ := Bundle.TotalSpace.mk.inj h
  obtain ⟨f', hf'⟩ := hf a (eq_of_heq h)
  have h1 := (hasMFDerivAt_vectorField hf').mfderiv
  have h2 := (hasMFDerivAt_vectorField (hasFDerivAt_const (0 : E) a)).mfderiv
  rintro ⟨x, y⟩
  refine ⟨(f'.symm y, x - f'.symm y), ?_⟩
  refine (congrArg₂ (fun v w : E × E => v + w) (DFunLike.congr_fun h1 _)
    (DFunLike.congr_fun h2 _)).trans ?_
  refine Prod.ext (add_sub_cancel _ _) ?_
  exact (add_zero (f' (f'.symm y))).trans (f'.apply_symm_apply y)

end Manifold
