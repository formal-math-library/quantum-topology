import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow

/-!
# Crystals seen in a smooth scheme

Let the points of a prestack in groupoids cover a closed part of a smooth scheme, with the same maps
as their images, and let them map to another prestack so that rational points with one image are
isomorphic.  A crystal on the latter whose maps are seen on the former, and that is there a complex
of D-modules without cohomology above some degree, has no maps to crystals with bounds at charts
beyond it.

## Main definitions and results

* `SatakeTheory.CoversClosed`: covers of a closed part of a smooth scheme.
* `SatakeTheory.CoversClosed.hasChartBound_iff`: bounds at charts.
* `SatakeTheory.CoversClosed.subsingleton_hom`: crystals without maps.
-/

universe u w

open CategoryTheory Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {S : ClassicalPrestack k}
  {W : (smoothSeparatedFiniteType k).FullSubcategory}

/-- The points cover the closed part off `U` of a smooth scheme, of dimension `d` there, and have
the maps of their images. -/
structure CoversClosed (Ψ : S.toBasedCategory ⥤ᵇ (schemePrestack W.obj).toBasedCategory)
    (U : W.obj.left.Opens) (d : ℕ) : Prop where
  /-- The scheme has this dimension there. -/
  subset_dimensionLocus : (U : Set W.obj.left)ᶜ ⊆ ClassicalLanglands.dimensionLocus W.obj d
  /-- The points cover the closed part. -/
  coversLocus : CoversLocus Ψ {a | Set.range a.2.left ⊆ (U : Set W.obj.left)ᶜ}
  /-- Maps of points are maps of their images. -/
  bijective_map (a b : S.obj) : IsReduced (S.p.obj b) →
    Function.Bijective (Ψ.map : (a ⟶ b) → (Ψ.obj a ⟶ Ψ.obj b))

namespace CoversClosed

variable [CharZero k] [IsAlgClosed k]
  {Ψ : S.toBasedCategory ⥤ᵇ (schemePrestack W.obj).toBasedCategory} {U : W.obj.left.Opens} {d : ℕ}
  (h : CoversClosed Ψ U d) [HasDerivedCategory.{w} (DModule W.obj)]
  {E : DerivedCategory (DModule W.obj) ⥤ HoCrystals (schemePrestack W.obj)}
  (hE : IsCrystalComparison W E) {K : DerivedCategory (DModule W.obj)}
  (hK : withCohomology (dModulesOff W U) K)

include h hE hK

/-- **Bounds at charts are bounds of the cohomology.** -/
theorem hasChartBound_iff {G : (QCoh S.deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj G ≅ (hoPullback Ψ).obj (E.obj K)) (s : ℤ) :
    HasChartBound S s G ↔ K.IsGE (d - s) := by
  rw [← hE.hasChartBound_iff (Iso.refl (E.obj K)) h.subset_dimensionLocus hK s]
  have hK' := (hE.withCohomology_dModulesOff_iff (Iso.refl (E.obj K))).1 hK
  exact ⟨fun hG => hasChartBound_of_pullback Ψ (cutOut_range W U) h.coversLocus hK'
    (hG.of_retract (Retract.ofIso e.symm)), fun hG => (hG.pullback Ψ fun _ _ hb i =>
      nonempty_iso_of_obj hb i h.bijective_map).of_retract (Retract.ofIso e)⟩

variable {P : ClassicalPrestack k} {κ : S.toBasedCategory ⥤ᵇ P.toBasedCategory}
  (hκ : ∀ b b' : S.obj, Nonempty (S.p.obj b ≅ CommAlgCat.of k k) →
    Nonempty (κ.obj b ≅ κ.obj b') → Nonempty (b ≅ b'))
  {J : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}

include hκ

/-- **Complexes without cohomology above a degree** have no maps to crystals with bounds at charts
beyond it. -/
theorem subsingleton_hom {s : ℤ} [K.IsLE (d - s - 1)]
    (hJ : ∀ G, Function.Injective ((hoPullback κ).map : (hoObj J ⟶ G) → _))
    (e : (hoPullback κ).obj (hoObj J) ≅ (hoPullback Ψ).obj (E.obj K))
    {N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hN : HasChartBound P s N) :
    Subsingleton (hoObj J ⟶ hoObj N) := by
  have := hE.isEquivalence
  have hW := cutOut_range W U
  obtain ⟨M, hM, ⟨i⟩⟩ := h.coversLocus.exists_hoPullback_iso h.bijective_map hW
    ((hoPullback κ).obj (hoObj N))
  let j := E.objObjPreimageIso M
  have hL := (hE.withCohomology_dModulesOff_iff j).2 hM
  have : (E.objPreimage M).IsGE (d - s - 1 + 1) := by
    rw [sub_add_cancel]
    exact (h.hasChartBound_iff hE hL (G := (ClassicalPrestack.dmodPullback κ).app _ N)
      (i.symm ≪≫ (hoPullback Ψ).mapIso j.symm) s).1 (hN.pullback κ hκ)
  exact subsingleton_hom_of_counterparts (hoPullback κ) (E ⋙ hoPullback Ψ) (d - s - 1) e
    (i.symm ≪≫ (hoPullback Ψ).mapIso j.symm) (hJ _)
    ((h.coversLocus.bijective_hoPullback_map h.bijective_map hW
      ((hE.withCohomology_dModulesOff_iff (Iso.refl (E.obj K))).1 hK)).comp
        ((Functor.FullyFaithful.ofFullyFaithful E).map_bijective K _)).2

end CoversClosed

end SatakeTheory

end
