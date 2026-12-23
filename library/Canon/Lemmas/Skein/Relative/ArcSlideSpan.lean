/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.Column.Bundle.Handle
import Canon.Lemmas.FurtherNotions.TransverseEnds.DentQuotient

/-!
# Arc slides and isotopies across a 2-handle

An arc slide moves a link over a 2-handle inside a small neighbourhood of the handle, and one strand
crosses the cocore once.  For the handles of Theorem 3.10 (b) of Przytycki the differences of the
classes of such pairs generate the same submodule of the relative skein module as the differences of
all pairs of links which are isotopic after the handle has been attached.  So this submodule depends
neither on how small the neighbourhood of the handle is nor on how the strand crosses the cocore.

## Main results

* `Skein.span_isArcSlide_eq_span_relIsotopic`: for all relative framed links of a thickened surface.
* `Skein.span_isArcSlide_eq_span_relIsotopic_of_trivialization`: for the links which respect
  directions of the framed points, in an `I`-bundle over a surface.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff

namespace Skein

/-- Let the quotient of a module by the differences of the classes of related elements be isomorphic
to another module, in which the classes agree for all pairs of a coarser relation.  Then both
relations give the same submodule. -/
private theorem span_eq_span {ι R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {𝓛 : Set ι} {c : ι → M} {c' : ι → M'} {S S' : Set M}
    (hS : S ⊆ S') (f : (M ⧸ Submodule.span R S) ≃ₗ[R] M')
    (hf : ∀ L ∈ 𝓛, f (Submodule.Quotient.mk (c L)) = c' L)
    (hS' : ∀ x ∈ S', ∃ L ∈ 𝓛, ∃ L' ∈ 𝓛, c' L = c' L' ∧ x = c L - c L') :
    Submodule.span R S = Submodule.span R S' := by
  refine le_antisymm (Submodule.span_mono hS) (Submodule.span_le.2 fun x hx => ?_)
  obtain ⟨L, hL, L', hL', h, rfl⟩ := hS' x hx
  exact (Submodule.Quotient.eq _).1 <| f.injective <| by rw [hf L hL, hf L' hL', h]

/-- The two links of an arc slide are isotopic in the region with the handle attached. -/
private theorem relIsotopic_of_isArcSlide {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]
    [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N h γ : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {L L' : Set W} (hs : IsArcSlide o N h γ ξ L L') :
    ∃ hL hL', RelIsotopic I (N ∪ h) ξ ⟨L, hL⟩ ⟨L', hL'⟩ := by
  obtain ⟨-, -, -, -, -, n, m, b, a, hb, ha, hp, hL, hL', -⟩ := hs
  have h : RelBandIsotopic I (N ∪ h) ξ L L' := ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩
  exact ⟨h.isRelLink_fst, h.isRelLink_snd, .rel _ _ h⟩

variable {E' H' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {D : EuclideanSpace ℝ (Fin 2) → F}

/-- **Arc slides give all relations of the 2-handle.**  Let `D` be a smooth embedding of the plane
in a surface `F`, let `N` be the complement of the open unit disc times `[0, 1]`, and let the handle
`h` be the closed unit disc times `[3/4, 1]`, attached along the circle at the height `7/8`.  The
framed points lie on the boundary of the disc below the height `5/8`.  Then the arc slides over `h`
generate the same submodule of the relative skein module of `N` as all pairs of relative framed
links of `N` which are isotopic in `N ∪ h`.  So the arc-slide ideal of Theorem 3.10 (b) of Przytycki
depends neither on the size of the neighbourhood in which a slide takes place nor on the way in
which the strand crosses the cocore. -/
theorem span_isArcSlide_eq_span_relIsotopic [T2Space F] (hJ : Module.finrank ℝ E' = 2)
    (hD : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) {N h γ : Set (F × unitInterval)}
    (hN : N = (D '' Metric.ball 0 1)ᶜ ×ˢ univ)
    (hh : h = (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
    (hγ : γ = (D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8})
    (o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval)) (R : Type*) [CommRing R] (A : Rˣ)
    {k : ℕ} {ξ : Fin k → ℝ → F × unitInterval} (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) N ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8) :
    Submodule.span R {x | ∃ L L', IsArcSlide o N h γ ξ L L' ∧
        x = RelSkeinModule.mk o N ξ R A L - RelSkeinModule.mk o N ξ R A L'} =
      Submodule.span R {x | ∃ L L' : RelLink (J.prod (𝓡∂ 1)) N ξ,
        (∃ hL hL', RelIsotopic (J.prod (𝓡∂ 1)) (N ∪ h) ξ ⟨L.1, hL⟩ ⟨L'.1, hL'⟩) ∧
        x = RelSkeinModule.mk o N ξ R A L.1 - RelSkeinModule.mk o N ξ R A L'.1} := by
  subst hN hh hγ
  obtain ⟨M, hM, -, he⟩ :=
    FurtherNotions.TransverseEnds.exists_isTwoHandleAttachment_linearEquiv hJ hD o R A
  obtain ⟨-, f, hf⟩ := he k ξ hξ hc
  refine span_eq_span (𝓛 := {L | IsRelLink _ _ ξ L}) ?_ f hf ?_
  · rintro x ⟨L, L', hs, rfl⟩
    exact ⟨⟨L, hs.2.1⟩, ⟨L', hs.2.2.1⟩, relIsotopic_of_isArcSlide hs, rfl⟩
  · rintro x ⟨L, L', ⟨hL, hL', h⟩, rfl⟩
    refine ⟨L, L.2, L', L'.2, ?_, rfl⟩
    rw [hM.2]
    exact RelSkeinModule.mk_eq_mk_of_relIsotopic o _ ξ R A h

/-- **Arc slides in an `I`-bundle.**  Let the oriented 3-manifold `W` be an `I`-bundle over a
surface `F`, and measure the heights over a disc of `F` with a smooth trivialisation `e`.  Let `N`
be the part of `W` over the complement of the open disc, and let the handle `h` be the part over the
closed disc at the heights `[3/4, 1]`, attached along the circle at the height `7/8`.  The framed
points lie over the boundary of the disc below the height `5/8`, and `𝓛` consists of the links of
`N` which respect their directions.  Then the arc slides over `h` between links of `𝓛` generate the
same submodule of the skein module of `𝓛` as all pairs of links of `𝓛` which are isotopic in `N ∪
h`. -/
theorem span_isArcSlide_eq_span_relIsotopic_of_trivialization {E H W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {p : W → F}
    {e : Trivialization unitInterval p} (hJ : Module.finrank ℝ E' = 2)
    (hD : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hDe : range D ⊆ e.baseSet)
    (he : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source)
    (hes : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    {N h γ : Set W} (hN : N = {x | p x ∉ D '' Metric.ball 0 1})
    (hh : h = {x | p x ∈ D '' Metric.closedBall 0 1 ∧ 3 / 4 ≤ ((e x).2 : ℝ)})
    (hγ : γ = {x | p x ∈ D '' Metric.sphere 0 1 ∧ ((e x).2 : ℝ) = 7 / 8})
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) {k : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I N ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      p (ξ i t) ∈ D '' Metric.sphere 0 1 ∧ ((e (ξ i t)).2 : ℝ) < 5 / 8)
    {𝓛 : Set (Set W)} (h𝓛 : 𝓛 = {L | IsDirectedRelLink I N ξ L}) :
    Submodule.span R {x | ∃ L ∈ 𝓛, ∃ L' ∈ 𝓛, IsArcSlide o N h γ ξ L L' ∧
        x = FamilySkeinModule.mk o N ξ R A 𝓛 L - FamilySkeinModule.mk o N ξ R A 𝓛 L'} =
      Submodule.span R {x | ∃ L ∈ 𝓛, ∃ L' ∈ 𝓛,
        (∃ hL hL', RelIsotopic I (N ∪ h) ξ ⟨L, hL⟩ ⟨L', hL'⟩) ∧
        x = FamilySkeinModule.mk o N ξ R A 𝓛 L - FamilySkeinModule.mk o N ξ R A 𝓛 L'} := by
  subst hN hh hγ h𝓛
  obtain ⟨M, hM, -, h⟩ :=
    FurtherNotions.Column.exists_isTwoHandleAttachment_linearEquiv hJ hD hDe he hes o R A
  obtain ⟨-, f, hf⟩ := h k ξ hξ hc
  refine span_eq_span ?_ f hf ?_
  · rintro x ⟨L, hL, L', hL', hs, rfl⟩
    exact ⟨L, hL, L', hL', relIsotopic_of_isArcSlide hs, rfl⟩
  · rintro x ⟨L, hL, L', hL', ⟨h1, h2, h⟩, rfl⟩
    refine ⟨L, hL, L', hL', ?_, rfl⟩
    rw [hM.2]
    exact FamilySkeinModule.mk_eq_mk_of_relIsotopic o _ ξ R A _ h

end Skein
