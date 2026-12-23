/-
Functors of presentable bimodule categories as transformations between their diagrams.
-/
import Canon.Lemmas.PrTensor.Proofs.LineCells.BimoduleDiagrams
import Canon.Lemmas.PrTensor.Proofs.LineReadings.LevelTransformations

/-!
# Functors of bimodule categories as transformations

A transformation between the diagrams of two presentable bimodule categories that keeps the indices
and is an identity at both ends is that of a functor of bimodule categories, up to an isomorphism
that is an identity at the ends.  The modifications between the transformations of two functors that
are identities at the ends are those of the transformations between the functors.

## Main results

* `PrTensor.exists_moritaHom_levelTrans_iso`: the functors.
* `PrTensor.existsUnique_moritaHom_levelTrans_map`: the transformations.
-/

universe w

noncomputable section

open CategoryTheory Simplicial InfinityCat
open BraidedDualizability.TensModel BraidedDualizability.TensModel.TensorCatBimodule
open ComparisonTheorems.TCPresentation (Diagrams chainShape endMap)
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictMap restrictFunctor)
open ComparisonTheorems.TCPresentation.Points (chainPlaces faithful_of_heq full_of_heq)

namespace PrTensor

variable {k : Type w} [Field k]

section Restriction

variable {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) {L L' : LevelData k 1 (Fin (a + 1))}

/-- Over the chains of elements of `[a']`, the transformation of a morphism that is an identity is
an identity. -/
theorem exists_pullbackTrans_obj_eq {A : LevelData k 1 (Fin (a' + 1))}
    (h : L.pullback (ColourMap.id 1) θ.toOrderHom = A)
    (h' : L'.pullback (ColourMap.id 1) θ.toOrderHom = A)
    {G : LevelHom (L.pullback (ColourMap.id 1) θ.toOrderHom)
      (L'.pullback (ColourMap.id 1) θ.toOrderHom)} (hG : G ≍ LevelHom.id A) :
    ∃ h, (pullbackTrans.{w, w + 2} θ L L').obj G = eqToHom h := by
  have key {L L' : LevelData k 1 (Fin (a' + 1))} {X Y : Diagrams (chainShape.{w + 2} a') (PrOp2 k)}
      (hX : X = levelDiagram (chainPlaces.{w + 2} a') L)
      (hY : Y = levelDiagram (chainPlaces.{w + 2} a') L') {F : LevelHom L L' ⥤ (X ⟶ Y)}
      (hF : F ≍ levelTrans (chainPlaces.{w + 2} a') L L') (h : L = A) (h' : L' = A)
      {G : LevelHom L L'} (hG : G ≍ LevelHom.id A) : ∃ h, F.obj G = eqToHom h := by
    subst h hX hY hF h' hG
    exact ⟨rfl, levelTrans_id _ _⟩
  exact key (restrictObj_chainPlaces θ L) (restrictObj_chainPlaces θ L') (pullbackTrans_heq θ L L')
    h h' hG

variable (hL : L.IsMoritaLevel) (h : L.HasCanonicalUnits) (h' : L'.HasCanonicalUnits)

include hL h h'

/-- Over the chains of elements of `[a']`, every modification between the transformations of two
morphisms of level diagrams is that of an icon. -/
theorem full_pullbackTrans : (pullbackTrans.{w, w + 2} θ L L').Full :=
  full_of_heq (restrictObj_chainPlaces θ L).symm (restrictObj_chainPlaces θ L').symm
    (pullbackTrans_heq θ L L').symm (full_levelTrans (hL.pullback _ _) (h.pullback _ _)
      (h'.pullback _ _))

/-- Over the chains of elements of `[a']`, icons are determined by the modifications that they give.
-/
theorem faithful_pullbackTrans : (pullbackTrans.{w, w + 2} θ L L').Faithful :=
  faithful_of_heq (restrictObj_chainPlaces θ L).symm (restrictObj_chainPlaces θ L').symm
    (pullbackTrans_heq θ L L').symm (faithful_levelTrans (hL.pullback _ _) (h.pullback _ _)
      (h'.pullback _ _))

end Restriction

variable {C D : Canon.TensorCat.{w, w, w + 1} k} (M N : Canon.TensorCatBimodule C D)

/-- The ends of the level diagram of a bimodule category. -/
theorem pullback_moritaLevel_eq (i : Fin 2) :
    (moritaLevel M).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom =
      LevelData.ofCollage (![TensorCat.collage D, TensorCat.collage C] i) := by
  fin_cases i
  · exact congrArg Subtype.val moritaLevel_pullback_target
  · exact congrArg Subtype.val moritaLevel_pullback_source

/-- The transformations at an end of the diagrams of two bimodule categories that morphisms between
the ends of their level diagrams give. -/
abbrev endTrans (i : Fin 2) : LevelHom
    ((moritaLevel M).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
    ((moritaLevel N).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) ⥤
      (restrictObj (endMap i) (levelDiagram (chainPlaces.{w + 2} 1) (moritaLevel M).1) ⟶
        restrictObj (endMap i) (levelDiagram (chainPlaces 1) (moritaLevel N).1)) :=
  pullbackTrans (SimplexCategory.δ i) _ _

variable {M N}

/-- A transformation between the diagrams of two bimodule categories that keeps the indices and is
an identity at both ends is that of a functor of bimodule categories, up to an isomorphism that is
an identity at the ends. -/
theorem exists_moritaHom_levelTrans_iso
    {σ : levelDiagram (chainPlaces.{w + 2} 1) (moritaLevel M).1 ⟶
      levelDiagram (chainPlaces 1) (moritaLevel N).1} (hσ : KeepsIndices σ)
    (hσ' : ∀ i, ∃ h, restrictMap (endMap i) σ = eqToHom h) :
    ∃ (F : BimHom k C.carrier D.carrier M.carrier N.carrier)
      (β : (levelTrans (chainPlaces 1) _ _).obj ((moritaHom M N).obj F) ≅ σ),
        ∀ i, ∃ h, (restrictFunctor (endMap i) _ _).map β.hom = eqToHom h := by
  have key {L L' A : LevelData k 1 (Fin (0 + 1))} (h : L = A) (h' : L' = A) :
      ∃ G : LevelHom L L', G ≍ LevelHom.id A := by
    subst h h'
    exact ⟨_, HEq.rfl⟩
  choose K hK using fun i => key (pullback_moritaLevel_eq M i) (pullback_moritaLevel_eq N i)
  have (i : Fin 2) : (endTrans M N i).Full :=
    full_pullbackTrans _ (moritaLevel M).2.1 (moritaLevel M).2.2 (moritaLevel N).2.2
  have (i : Fin 2) : (endTrans M N i).Faithful :=
    faithful_pullbackTrans _ (moritaLevel M).2.1 (moritaLevel M).2.2 (moritaLevel N).2.2
  exact exists_moritaHom_trans_iso (pointReading (moritaLevel M).1) (pointReading (moritaLevel N).1)
    (pointTransIso _ _) (Φ₀ := endTrans M N) (fun i => levelTrans_comp_restrictFunctor _ _ _)
    (keepsIndices_levelTrans _) (K := K) (hK 1) (hK 0) (fun i => exists_pullbackTrans_obj_eq _
      (pullback_moritaLevel_eq M i) (pullback_moritaLevel_eq N i) (hK i)) hσ hσ'

/-- The modifications between the transformations of two functors of bimodule categories that are
identities at both ends are those of transformations, each of exactly one. -/
theorem existsUnique_moritaHom_levelTrans_map
    {F F' : BimHom k C.carrier D.carrier M.carrier N.carrier}
    {γ : (levelTrans (chainPlaces.{w + 2} 1) _ _).obj ((moritaHom M N).obj F) ⟶
      (levelTrans (chainPlaces 1) _ _).obj ((moritaHom M N).obj F')}
    (hγ : ∀ i, ∃ h, (restrictFunctor (endMap i) _ _).map γ = eqToHom h) :
    ∃! t : F ⟶ F', (levelTrans (chainPlaces 1) _ _).map ((moritaHom M N).map t) = γ := by
  have := full_levelTrans (moritaLevel M).2.1 (moritaLevel M).2.2 (moritaLevel N).2.2
  have := faithful_levelTrans (moritaLevel M).2.1 (moritaLevel M).2.2 (moritaLevel N).2.2
  have (i : Fin 2) : (endTrans M N i).Faithful :=
    faithful_pullbackTrans _ (moritaLevel M).2.1 (moritaLevel M).2.2 (moritaLevel N).2.2
  exact existsUnique_map_moritaHom (Φ₀ := endTrans M N)
    (fun i => levelTrans_comp_restrictFunctor _ _ _) hγ

end PrTensor
