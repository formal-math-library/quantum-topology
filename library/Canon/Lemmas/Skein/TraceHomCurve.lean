/-
The trace homomorphism of a representation on the classes of simple closed curves.
-/
import Canon.Skein.TraceHom
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShadowGroupSkein
import Canon.Lemmas.Manifold.PuncturedTangentProduct

/-!
# The trace homomorphism on simple closed curves

The trace homomorphism of a representation `r` of the fundamental group of a surface sends the
class of a simple closed curve at `A = -1` to minus the trace of `r` on the curve.  For the
punctured plane `ℂˣ` the representations are given by one matrix, the image of a loop winding
once around the puncture.

## Main definitions and results

* `Skein.SkeinAlgebra.traceHom_curveClass`: the value on the class of a simple closed curve.
* `Skein.puncturedPlaneRep M x₀`: the representation of `π₁(ℂˣ, x₀)` sending a loop of winding
  number `n` to `M ^ n`.
* `Skein.puncturedPlaneRep_apply_of_representsLoop`: its value on the circles around the puncture.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Manifold.PuncturedTangentBundle

/-- The trace homomorphism of a representation `r` sends the class at `A = -1` of a simple
closed curve `γ` in the interior of the surface to `-tr r(g)`, for every element `g` of the
fundamental group represented by `γ`. -/
theorem SkeinAlgebra.traceHom_curveClass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold J ∞ F] [T2Space F] [ConnectedSpace F] (o : Manifold.Orientation J F) (x : F)
    (r : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (γ : C(Circle, F))
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) J ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, J.IsInteriorPoint (γ z)) {g : FundamentalGroup F x}
    (hg : FundamentalGroup.RepresentsLoop g γ) :
    SkeinAlgebra.traceHom hE o x r (curveClass o ℂ (-1) (Set.range γ)) =
      -Matrix.trace (r g : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨K, hK, hc⟩ := KCF.exists_hasCores_curveClass o ℂ (-1) γ hinj hsm hreg hint
  rw [hK]
  exact Classical.choose_spec (SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x r).exists
    K _ g hc hg

/-- The representation of the fundamental group of the punctured plane `ℂˣ` in `SL₂(ℂ)` which
sends a loop winding `n` times around the puncture to `M ^ n`. -/
def puncturedPlaneRep (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x₀ : ℂˣ) :
    FundamentalGroup ℂˣ x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  (zpowersHom (Matrix.SpecialLinearGroup (Fin 2) ℂ) M).comp
    ((Circle.fundamentalGroupEquiv (unitsDirection x₀)).toMonoidHom.comp
      (FundamentalGroup.map unitsDirection x₀))

/-- The representation `Skein.puncturedPlaneRep M` sends every element of the fundamental group
represented by a circle around the puncture, run counterclockwise, to `M`. -/
theorem puncturedPlaneRep_apply_of_representsLoop (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (u : ℂˣ) {x₀ : ℂˣ} {g : FundamentalGroup ℂˣ x₀}
    (hg : FundamentalGroup.RepresentsLoop g (unitsCircleThrough u)) :
    puncturedPlaneRep M x₀ g = M := by
  have h : Circle.fundamentalGroupEquiv (unitsDirection x₀)
      (FundamentalGroup.map unitsDirection x₀ g) = Multiplicative.ofAdd 1 := by
    have h1 := (Circle.representsLoop_iff _ _).1 (hg.map unitsDirection)
    rwa [Circle.degree_eq_one_of_eq_mul_const (unitsDirection u)
      (unitsDirection_unitsCircleThrough u)] at h1
  show zpowersHom (Matrix.SpecialLinearGroup (Fin 2) ℂ) M
    (Circle.fundamentalGroupEquiv (unitsDirection x₀)
      (FundamentalGroup.map unitsDirection x₀ g)) = M
  rw [h, zpowersHom_apply, toAdd_ofAdd, zpow_one]

end Skein
