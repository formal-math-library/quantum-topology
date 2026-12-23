/-
Relative framed links whose centre lines have shadows without crossings span the relative skein
module of an interval bundle over a surface.
-/
import Canon.Lemmas.Skein.RelFibred.Span.Crossing
import Canon.Lemmas.Skein.RelFibred.Span.Generic

/-!
# Spanning by relative framed links without crossings

Let `p : W → F` be a smooth interval bundle over a surface with boundary, with zero section
`s`, and let the framed points `ξ` be in standard position.  Then the relative skein module of
`W` is spanned by the classes of the good parametrisations of relative framed links
(`Skein.RelFibred.IsGenericParam`) whose centre lines have shadows without crossings.

Every relative framed link has the class of a good parametrisation
(`Skein.RelFibred.exists_isGenericParam`), and the crossings of a good parametrisation are
resolved one at a time by the skein relation
(`Skein.RelFibred.IsGenericParam.mk_mem_simpleSpan`).

## Main results

* `Skein.RelFibred.simpleSpan_eq_top`: the classes of the good parametrisations without
  crossings span the relative skein module.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {R : Type*} [CommRing R] {A : Rˣ}

/-- **Relative framed links without crossings span.**  In a smooth interval bundle over a
surface with boundary, with framed points in standard position, the classes of the good
parametrisations of relative framed links whose centre lines have shadows without crossings
span the relative skein module. -/
theorem simpleSpan_eq_top (hI : Module.finrank ℝ E = 3)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hξ : IsFramedPoints I univ ξ)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source) :
    simpleSpan o p s ξ χ R A = ⊤ := by
  refine eq_top_iff.2 fun x _ => Directed.RelSkeinModule.induction_on x (fun L hL => ?_)
    (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy)
    fun r _ hx => Submodule.smul_mem _ r hx
  obtain ⟨δ, n, m, b, a, hgen, hmk⟩ :=
    exists_isGenericParam (o := o) (R := R) (A := A) hI hE hξ hst hsrc hL
  rw [hmk]
  exact hgen.mk_mem_simpleSpan (isSmoothlyFibred_of_isIBundleWithZeroSection hI hE o)
    hE.isSectioned hst

end Skein.RelFibred
