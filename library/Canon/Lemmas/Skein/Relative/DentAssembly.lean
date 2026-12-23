/-
Theorem 3.10 (b) for the dented thickened surface, from the crossing of a cocore, the junctions
and the relations.
-/
import Canon.Lemmas.Skein.Relative.SlideInverse
import Canon.Lemmas.Skein.Relative.CocorePush.Equiv
import Canon.Lemmas.Skein.Relative.OffCocores
import Canon.Lemmas.Skein.Relative.IsoDent
import Canon.Lemmas.Skein.Relative.IsoLinks
import Canon.Lemmas.Skein.Relative.CocoreSlide.Slides
import Canon.Lemmas.Skein.Relative.RelationsDent

/-!
# The relative skein module of the dented thickened surface

Let `D` be a smooth embedding of the plane in a surface `F`.  The region `Skein.Dent.dented D`
of the thickened surface `F × [0, 1]` is the region `Skein.Dent.outer D` with a 2-handle
attached along the circle `D (unit circle) × {7/8}`
(`Skein.isTwoHandleAttachment_dent`).  This file assembles Theorem 3.10 (b) of Przytycki for
this handle from the complements of the cocores `{D w} × [3/4, 1]`, `w` in the open unit disc:

* every relative framed link of the dented surface can be moved off a cocore
  (`Skein.exists_relBandIsotopic_dent_disjoint_cocore`);
* the complement of a cocore has the relative skein module of the outer region
  (`Skein.exists_linearEquiv_dent_diff_cocore`);
* isotopies between links which miss cocores are chains of isotopies which miss a cocore each
  (`Skein.Directed.RelIsotopic.eqvGen_relCocoreStep_of_isRelLink`, with the junctions of
  `Skein.hasJunctions`).

* the isomorphisms of two cocore complements give, on the class of a link of both, values
  which differ by an element of the arc-slide ideal
  (`Skein.Dent.sub_mem_arcSlideIdeal_of_linearEquiv`).

* the pictures of the two relations of the dented surface are pictures of the complement of a
  cocore, up to isotopy of their links (`Skein.Dent.exists_isRelSkeinTriple_diff_cocore`,
  `Skein.Dent.exists_isRelTrivialUnion_diff_cocore`).

## Main results

* `Skein.Dent.exists_linearEquiv_slideQuotient`: the isomorphism for the dent.
-/

open scoped Manifold ContDiff

open Set Function

namespace Skein

namespace Dent

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F}

/-- **Theorem 3.10 (b) for the dent.**  Let the framed points lie on the part
`D (unit circle) × [0, 5/8)` of the boundary.  Then the quotient of the relative skein module of the
outer region by the arc-slide ideal of the handle, attached along the circle at the height `7/8`, is
isomorphic to the relative skein module of the dented surface, by the map which sends the class of
every relative framed link of the outer region to its class in the dented surface. -/
theorem exists_linearEquiv_slideQuotient [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval)) {k : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : (Directed.RelSkeinModule o (outer D) ξ R A ⧸ Directed.arcSlideIdeal o (outer D)
          ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
          ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}) ξ R A) ≃ₗ[R]
        Directed.RelSkeinModule o (dented D) ξ R A,
      ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
        f (Submodule.Quotient.mk (Directed.RelSkeinModule.mk o (outer D) ξ R A L)) =
          Directed.RelSkeinModule.mk o (dented D) ξ R A L := by
  have hDo := isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD
  have hlow : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4 := fun i t ht => by
    linarith [(hc i t ht).2]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_ball_self one_pos
  have : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨⟨0, h0⟩⟩
  choose e he using fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
    exists_linearEquiv_dent_diff_cocore hJ hD o w.2 hξ hc R A
  refine Directed.RelSkeinModule.exists_linearEquiv_slideQuotient_of_regions
    (U := fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 => dented D \ cocore D w)
    (isFramedPoints_dent hDo.continuous hDo.injective hξ hc)
    (fun w => isFramedPoints_dent_diff_cocore hDo.continuous hDo.injective w hξ hc)
    (fun w => subset_sdiff.2 ⟨subset_union_left,
      CocorePush.disjoint_outer_cocore (mem_ball_zero_iff.1 w.2)⟩)
    (fun w => sdiff_subset) e he
    (fun w w' X hX hX' => sub_mem_arcSlideIdeal_of_linearEquiv o R A hJ hD hξ hc w.2 w'.2
      (e w) (he w) (e w') (he w') hX hX')
    (fun Z hZ => ?_) (fun X Y hX hY hXY => ?_) (fun Lp L0 Li ht => ?_) (fun L L' hu => ?_)
  · obtain ⟨L', hiso, hL'⟩ := exists_relBandIsotopic_dent_disjoint_cocore hJ hD h0 hlow hZ
    exact ⟨⟨0, h0⟩, L', hL', Relation.EqvGen.rel _ _ hiso⟩
  · exact Directed.RelIsotopic.eqvGen_relCocoreStep_of_isRelLink
      (κ := fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 => cocore D w)
      (fun w => CocorePush.isClosed_cocore D w)
      (fun w i t ht hmem => absurd hmem.2 (not_le.2 (hlow i t ht)))
      (hasGenericPairs hJ hD (dented D) ξ) (hasJunctions _ _ _) hXY hX hY
  · obtain ⟨w, hw, Xp, X0, Xi, h⟩ := exists_isRelSkeinTriple_diff_cocore hJ hD hlow ht
    exact ⟨⟨w, hw⟩, Xp, X0, Xi, h⟩
  · obtain ⟨w, hw, X, X', h⟩ := exists_isRelTrivialUnion_diff_cocore hJ hD hlow hu
    exact ⟨⟨w, hw⟩, X, X', h⟩

end Dent

end Skein
