/-
The framing of a curve system matters in the relative skein module only up to a unit.
-/
import Canon.Lemmas.SharedLemmasB.RelativeDiagrams
import Canon.Lemmas.FurtherNotions.DirectedBracket.Basis

/-!
# Framings of one relative multicurve

The basis of the relative skein module of an interval bundle over a surface is made of relative
multicurves of the surface, each with a framing that one may choose.  Two framings of one
multicurve differ by full twists, so their classes differ by a power of `-A³`.

## Main results

* `Skein.IsRelFramingOf.exists_mk_eq_smul_mk`.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W}

/-- **Any framing will do.**  In an oriented interval bundle over a surface, with framed points
over the boundary of the surface, two framings of one relative multicurve have the same class in
the relative skein module up to a power of `-A³`. -/
theorem IsRelFramingOf.exists_mk_eq_smul_mk (hI : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I W) (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hξ : IsFramedPoints I univ ξ) (hc : ∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F) (R : Type*)
    [CommRing R] (A : Rˣ) {C : Set F}
    (hC : Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C) {L L' : Set W}
    (hL : IsRelFramingOf I univ ξ L (s '' C)) (hL' : IsRelFramingOf I univ ξ L' (s '' C)) :
    ∃ m : ℤ, FamilySkeinModule.mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} L' =
      (-(A ^ 3)) ^ m • FamilySkeinModule.mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} L := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hI
  obtain ⟨e, he⟩ := FurtherNotions.DirectedBracket.exists_linearEquiv hξ o R A
  obtain ⟨Φ, hΦ, hD, -⟩ :=
    SharedLemmasB.RelativeDiagrams.exists_injective_relSkeinModule hI o hps hξ hc rfl R A
  obtain ⟨D, rfl, h0⟩ := SurfaceDiagram.exists_carrier_eq_of_isSmoothRelMulticurve hC
  obtain ⟨m, hm⟩ := hD D L hC h0 hL.directed
  obtain ⟨m', hm'⟩ := hD D L' hC h0 hL'.directed
  refine ⟨m' - m, e.injective (hΦ ?_)⟩
  rw [Units.smul_def, map_smul, map_smul, he L ⟨hL.1, hL.directed.1⟩,
    he L' ⟨hL'.1, hL'.directed.1⟩, hm, hm', smul_smul, ← Units.val_mul, ← zpow_add, sub_add_cancel]

end Skein
