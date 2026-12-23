/-
Position independence of the framed points of a relative skein module: sub-arcs, and framed
points in standard position in a bundle of intervals over a surface.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.NormalForm
import Canon.Lemmas.Skein.Relative.Rails.Module
import Canon.Lemmas.Skein.Relative.SubArc
import Canon.Lemmas.Skein.Relative.SubArcs

/-!
# Framed points in standard position

The relative skein module of a manifold with corners does not change, up to linear equivalence,
when a framed point is replaced by a sub-arc (`Skein.exists_linearEquiv_subArc`): the band which
ends on the framed point is cut back to a sub-band, and every link has a normal form near the
framed point (`Skein.hasEndNormalForm_of_isChartCollar`) in which this is possible.  The
equivalence takes the class of every parametrised link to the class of each of its sub-bands
(`Skein.subBandEquivalent_subArc`), so it carries framings of a system of curves to framings of
the same system when all framed points are shrunk around their centres
(`Skein.exists_linearEquiv_shrink`).

In a bundle of intervals over a surface every component of which meets the boundary, framed
points travel along the boundary through sub-arcs.  Hence every relative skein module of the
bundle is linearly equivalent to one whose framed points are in standard position with respect
to half-plane charts of the surface (`Skein.exists_linearEquiv_isStandardEnds`); and if the
centres of the framed points lie on the zero section over the boundary of the surface, the
standard position can be taken with the same centres, by an equivalence which carries framings
of the copy of a relative multicurve in the zero section to framings of the same copy
(`Skein.exists_linearEquiv_isStandardEnds_centres`).

## Main results

* `Skein.subBandEquivalent_subArc`, `Skein.exists_linearEquiv_subArc`: a framed point may be
  replaced by a sub-arc.
* `Skein.exists_linearEquiv_shrink`: all framed points may be shrunk around their centres,
  keeping the framings of every system of curves.
* `Skein.exists_linearEquiv_isStandardEnds`: framed points in standard position.
* `Skein.exists_linearEquiv_isStandardEnds_centres`: standard position with given centres.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ}

/-! ### Sub-arcs -/

/-- **Replacing a framed point by a sub-arc.**  The relative skein modules of a system of framed
points and of the system with one framed point replaced by a sub-arc are identified by a linear
equivalence which takes the class of every parametrised link to the class of each of its
sub-bands. -/
theorem subBandEquivalent_subArc (o : Manifold.Orientation I W) (R : Type*) [CommRing R]
    (A : Rˣ) {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) (i : Fin k) {φ : ℝ → ℝ}
    (hφ : IsSubArcParam φ) :
    SubBandEquivalent I o ξ (Function.update ξ i (ξ i ∘ φ)) R A :=
  subBandEquivalent_subArc_of o R A
    (fun _ _ hξ _ _ _ _ hG _ hcc _ => hasEndNormalForm_of_isChartCollar o hξ hG hcc R A _)
    hξ i hφ

/-- **Sub-arcs do not change the relative skein module.**  The relative skein modules of a
system of framed points and of the system with one framed point replaced by a sub-arc are
linearly equivalent. -/
theorem exists_linearEquiv_subArc (o : Manifold.Orientation I W) (R : Type*) [CommRing R]
    (A : Rˣ) {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) (i : Fin k) {φ : ℝ → ℝ}
    (hφ : IsSubArcParam φ) :
    Nonempty (Directed.RelSkeinModule o univ ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o univ (Function.update ξ i (ξ i ∘ φ)) R A) :=
  let ⟨e, _⟩ := subBandEquivalent_subArc o R A hξ i hφ
  ⟨e⟩

/-- **Shrinking the framed points around their centres.**  Replacing every framed point by a
sub-arc around its centre gives a linearly equivalent relative skein module, by an equivalence
which carries the class of a framing of a set to the class of a framing of the same set. -/
theorem exists_linearEquiv_shrink (o : Manifold.Orientation I W) (R : Type*) [CommRing R]
    (A : Rˣ) {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) {δ : Fin k → ℝ}
    (hδ : ∀ i, 0 < δ i ∧ δ i ≤ 1) :
    ∃ e : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o univ (fun i t => ξ i (δ i * t)) R A,
      ∀ L K : Set W, Directed.IsRelFramingOf I univ ξ L K →
        ∃ L', Directed.IsRelFramingOf I univ (fun i t => ξ i (δ i * t)) L' K ∧
          e (Directed.RelSkeinModule.mk o univ ξ R A L) =
            Directed.RelSkeinModule.mk o univ (fun i t => ξ i (δ i * t)) R A L' :=
  exists_linearEquiv_shrink_of o R A (fun _ hξ i _ hφ => subBandEquivalent_subArc o R A hξ i hφ)
    hξ hδ

/-! ### Standard position -/

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {p : W → F} {s : F → W} [IsManifold (𝓡∂ 2) ∞ F]

/-- **Framed points in standard position.**  Let `W` be an oriented bundle of intervals with zero
section `s` over a surface `F` every component of which meets the boundary.  Then the relative
skein module of every system of `k` framed points on the boundary of `W` is linearly equivalent
to that of a system in standard position: its arcs are the edges `t ↦ s ((χ i).symm (0, t))` of
the collar bands of pairwise disjoint smooth half-plane charts `χ i` of `F`.  Moreover the
charts are so small that the zero section over the domain of each `χ i` lies in the domain of
one chart of `W`. -/
theorem exists_linearEquiv_isStandardEnds (o : Manifold.Orientation I W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F)
    (R : Type*) [CommRing R] (A : Rˣ) {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) :
    ∃ (ξ' : Fin k → ℝ → W) (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)),
      IsFramedPoints I univ ξ' ∧ RelFibred.IsStandardEnds s ξ' χ ∧
      Nonempty (Directed.RelSkeinModule o univ ξ R A ≃ₗ[R] Directed.RelSkeinModule o univ ξ' R A) ∧
      ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source :=
  exists_linearEquiv_isStandardEnds_of_subArc o hps hF R A
    (fun _ hξ i _ h1 h2 h3 => exists_linearEquiv_subArc o R A hξ i ⟨h1, h2, h3⟩) hξ

/-- **Centres on the zero section: standard position with the same centres.**  Let `ξ` be a
system of `k` framed points on the boundary of the total space `W`, of dimension `3`, of a bundle
of intervals with zero section `s` over a surface `F`, with all centres on the zero section over
the boundary of `F`.  Then there is a system of framed points `ξ'` in standard position with the
same centres, and a linear equivalence of the relative skein modules of `ξ` and `ξ'` which
carries the class of a framing of `s '' C`, for every smooth relative multicurve `C` of `F` with
end points under the centres, to the class of a framing of `s '' C`.  Moreover the charts are
so small that the zero section over the domain of each `χ i` lies in the domain of one chart of
`W`. -/
theorem exists_linearEquiv_isStandardEnds_centres [T2Space F]
    (hI : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (R : Type*) [CommRing R]
    (A : Rˣ) {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ)
    (hc : ∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F) :
    ∃ (ξ' : Fin k → ℝ → W) (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)),
      IsFramedPoints I univ ξ' ∧ RelFibred.IsStandardEnds s ξ' χ ∧ (∀ i, ξ' i 0 = ξ i 0) ∧
      (∃ e : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R] Directed.RelSkeinModule o univ ξ' R A,
        ∀ (C : Set F) (L : Set W),
          Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C →
          Directed.IsRelFramingOf I univ ξ L (s '' C) →
          ∃ L', Directed.IsRelFramingOf I univ ξ' L' (s '' C) ∧
            e (Directed.RelSkeinModule.mk o univ ξ R A L) =
              Directed.RelSkeinModule.mk o univ ξ' R A L') ∧
      ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source :=
  exists_linearEquiv_isStandardEnds_of_centres hI o hps R A
    (fun _ hξ _ hδ => exists_linearEquiv_shrink o R A hξ hδ) hξ hc

end Skein
