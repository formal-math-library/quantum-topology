/-
A spanning family of framings of smooth relative multicurves in an interval bundle over a
surface, any two of which over isotopic multicurves differ by a unit.
-/
import Canon.Lemmas.Skein.RelFibred.Span.SectionSpan
import Canon.Lemmas.Skein.RelFibred.Span.SectionUnit

/-!
# A spanning family of framings of relative multicurves

Let `p : W → F` be a smooth interval bundle over a surface with boundary, with zero section
`s`, and let the framed points `ξ` be in standard position.  The collared framings in the
section (`Skein.RelFibred.IsSectionFraming`) are framings of the images under `s` of smooth
relative multicurves of `F`; two of them over multicurves which are isotopic relative to the
boundary have classes in the relative skein module which differ by a unit; and their classes
span the relative skein module.

This is the spanning half of the basis of the relative skein module of an interval bundle by
isotopy classes of relative multicurves (`Skein.RelFibred.linearIndependent_and_span_of_linearMap`).

## Main results

* `Skein.RelFibred.exists_framings_span_eq_top`: there is a family of framings of smooth relative
  multicurves whose classes span, two framings of isotopic multicurves differing by a unit.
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
  {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- **A spanning family of framings of relative multicurves.**  In a smooth interval bundle over
a surface with boundary, with framed points in standard position, there is a property `Q` of
pairs of a set `C` of the surface and a set `L` of the bundle such that: if `Q C L` then `C` is a
smooth relative multicurve with end points under the centres of the framed points and `L` is a
framing of `s '' C`; the classes of two links with `Q` over multicurves which are isotopic
relative to the boundary differ by a unit; and the classes of the links with `Q` span the
relative skein module. -/
theorem exists_framings_span_eq_top (hI : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I W) (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (R : Type*) [CommRing R] (A : Rˣ) (hξ : IsFramedPoints I univ ξ)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source) :
    ∃ Q : Set F → Set W → Prop,
      (∀ C L, Q C L → Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C ∧
        Directed.IsRelFramingOf I univ ξ L (s '' C)) ∧
      (∀ C L C' L', Q C L → Q C' L' → Surface.SmoothIsotopicRelBoundary C C' →
        ∃ u : Rˣ, Directed.RelSkeinModule.mk o univ ξ R A L' =
          u • Directed.RelSkeinModule.mk o univ ξ R A L) ∧
      Submodule.span R {x | ∃ C L, Q C L ∧ x = Directed.RelSkeinModule.mk o univ ξ R A L} = ⊤ := by
  have hp : IsSmoothlyFibred o p := isSmoothlyFibred_of_isIBundleWithZeroSection hI hE o
  have hps : IsSectioned I (𝓡∂ 2) p s := hE.isSectioned
  exact ⟨IsSectionFraming o p s ξ χ,
    fun C L h => h.isSmoothRelMulticurve_and_isRelFramingOf hp hps hst,
    fun C L C' L' h h' hiso => h.exists_units_smul_mk_eq hI hps hst h' hiso,
    span_isSectionFraming_eq_top hI hE hξ hst hsrc⟩

end Skein.RelFibred
