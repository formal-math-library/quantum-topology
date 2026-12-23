/-
Finite bimodule categories with given ends.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleExtension
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.BimoduleFunctors
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.InverseCells

/-!
# Finite bimodule categories with given ends

A diagram that is equivalent to that of a finite bimodule category and has the diagrams of two
finite tensor categories at its ends is equivalent to that of a finite bimodule category between
these, by a transformation that is an identity at the ends up to isomorphism.

## Main results

* `Supplements.exists_levelHom_of_trans`: transformations between the diagrams of level diagrams.
* `Supplements.exists_bimodule_trans`: the bimodule category.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial SSet Canon InfinityCat Bicategory
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Points
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictMap restrictFunctor)

namespace Supplements

variable {k : Type w} [Field k]

/-- Equal morphisms of equal level diagrams have equal transformations. -/
theorem levelTrans_obj_heq {m a : ℕ} {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a))
    {L L' A A' : LevelData k m (Fin (a + 1))} (h : L = A) (h' : L' = A') {G : LevelHom L L'}
    {G' : LevelHom A A'} (hG : G ≍ G') :
    (Points.levelTrans P L L').obj G ≍ (Points.levelTrans P A A').obj G' := by
  subst h h' hG
  rfl

/-- Values of equal functors to transformations between equal diagrams. -/
theorem obj_heq_of_heq {K : SSet.{u}} {B : Type*} [Bicategory B] {C : Type*} [Category C]
    {X Y X' Y' : Diagrams K B} (hX : X = X') (hY : Y = Y') {F : C ⥤ (X ⟶ Y)} {F' : C ⥤ (X' ⟶ Y')}
    (h : F ≍ F') (c : C) : F.obj c ≍ F'.obj c := by
  subst hX hY h
  rfl

/-- The restriction of the transformation of a morphism of level diagrams to the chains of elements
of `[a']` is that of its restriction. -/
theorem restrictMap_levelTrans_heq {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) {L L' : LevelData k 1 (Fin (a + 1))}
    {A A' : LevelData k 1 (Fin (a' + 1))} (h : L.pullback (ColourMap.id 1) θ.toOrderHom = A)
    (h' : L'.pullback (ColourMap.id 1) θ.toOrderHom = A') {F : LevelHom L L'} {G : LevelHom A A'}
    (hG : F.pullback (ColourMap.id 1) θ.toOrderHom ≍ G) :
    restrictMap ((NDelta.overFunctor 1).map fun _ => θ)
        ((Points.levelTrans (chainPlaces.{w + 2} a) L L').obj F) ≍
      (Points.levelTrans (chainPlaces.{w + 2} a') A A').obj G :=
  (heq_of_eq (Functor.congr_obj (levelTrans_comp_restrictFunctor θ L L') F)).trans
    ((obj_heq_of_heq (restrictObj_chainPlaces θ L) (restrictObj_chainPlaces θ L')
      (pullbackTrans_heq θ L L') _).trans (levelTrans_obj_heq _ h h' hG))

/-- A transformation between the diagrams of two level diagrams that keeps the indices and is an
equivalence at the chains with one value is that of a morphism of level diagrams. -/
theorem exists_levelHom_of_trans {a : ℕ} {L L' : LevelData k 1 (Fin (a + 1))}
    (hL : L.IsMoritaLevel) (h : L.HasCanonicalUnits) (h' : L'.HasCanonicalUnits)
    {X Y : Diagrams (chainShape.{w + 2} a) (RexOp.{w} k)} (hX : X = levelDiagram (chainPlaces a) L)
    (hY : Y = levelDiagram (chainPlaces a) L') {σ : X ⟶ Y} (hσ : KeepsIndices σ)
    (hσ' : ∀ i, (σ.app (chainVertex (chainPair (le_refl i)))).functor.IsEquivalence) :
    ∃ e : LevelHom L L', ∀ (Z : Diagrams (chainShape.{w + 2} a) (RexOp.{w} k))
      (_ : Z = levelDiagram (chainPlaces a) L') (φ : X ⟶ Z) (G : LevelHom L L')
      (_ : φ ≍ (Points.levelTrans (chainPlaces.{w + 2} a) L L').obj G) (_ : Nonempty (G ≅ e)),
        ∃ h : Z = Y, Nonempty (φ ≫ eqToHom h ≅ σ) := by
  subst hX hY
  have := isEquivalence_atPoint hL h h'
  obtain ⟨e, ⟨i⟩⟩ := exists_iso_of_written (levelReading L) (levelReading L') (atPoint L L') _
    (levelTransIso L L') (keepsIndices_levelTrans _) σ hσ hσ'
  refine ⟨e, fun Z hZ φ G hφ ⟨g⟩ => ⟨hZ, ⟨?_⟩⟩⟩
  subst hZ hφ
  exact Diagrams.rightUnitorMod _ ≪≫ (Points.levelTrans (chainPlaces a) L L').mapIso g ≪≫ i

section Compose

variable {K K' : SSet.{u}} {B : Type*} [Bicategory B] {X Y Z : Diagrams K B} (g : K' ⟶ K)

/-- Let a transformation agree with one over a part of the shape, up to isomorphism.  Its composite
with an inverse of the latter is an identity there. -/
theorem nonempty_restrictMap_comp_iso {φ : X ⟶ Y} {τ : Y ⟶ X} (ε : τ ≫ φ ≅ 𝟙 Y) {σ : X ⟶ Z}
    (h : restrictObj g Y = restrictObj g Z) (i : restrictMap g φ ≫ eqToHom h ≅ restrictMap g σ) :
    Nonempty (restrictMap g (τ ≫ σ) ≅ eqToHom h) := by
  have e : restrictMap g τ ≫ restrictMap g φ ≅ 𝟙 _ := (restrictFunctor g _ _).mapIso ε
  exact ⟨whiskerLeftIso (restrictMap g τ) i.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e (eqToHom h) ≪≫ λ_ _⟩

end Compose

/-- The 1-cells of the transformation of the inverse of a morphism of level diagrams have inverses.
-/
theorem hasInverse_levelTrans {m a : ℕ} {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a))
    {L L' : LevelData k m (Fin (a + 1))} (F : LevelHom L L')
    [∀ S i j h, ((F.hom S).app i j h).IsEquivalence] (s : K _⦋0⦌) :
    HasInverse (((Points.levelTrans P L' L).obj F.inverse).app s) :=
  ⟨((Points.levelTrans P L L').obj F).app s,
    ⟨Diagrams.isoApp (levelTransComp P F.inverseComp ≪≫ eqToIso (levelTrans_id _)) s⟩,
    ⟨Diagrams.isoApp (levelTransComp P F.compInverse ≪≫ eqToIso (levelTrans_id _)) s⟩⟩

section Ends

variable {i : Fin 2} {L L' : LevelData k 1 (Fin 1)} {A : LevelData k 1 (Fin 2)}
  {Y : Diagrams (chainShape.{w + 2} 1) (RexOp.{w} k)}

/-- A transformation from the diagram of a level diagram on an edge is that of a morphism over an
end.  Its composite with the inverse of any morphism that extends this one is an identity there. -/
theorem exists_levelHom_of_end (hL : L.IsMoritaLevel) (hc : L.HasCanonicalUnits)
    (hc' : L'.HasCanonicalUnits)
    (hA : A.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom = L)
    (hY : restrictObj (endMap i) Y = levelDiagram (chainPlaces 0) L')
    {σ : levelDiagram (chainPlaces 1) A ⟶ Y} (hσ : KeepsIndices σ)
    (hσ' : ∀ s, (σ.app s).functor.IsEquivalence) :
    ∃ e : LevelHom L L', ∀ (A' : LevelData k 1 (Fin 2))
      (_ : A'.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom = L') (F : LevelHom A A')
      [∀ S i j h, ((F.hom S).app i j h).IsEquivalence] (G : LevelHom L L')
      (_ : F.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom ≍ G) (_ : Nonempty (G ≅ e)),
        ∃ h, Nonempty (restrictMap (endMap i)
          ((Points.levelTrans (chainPlaces 1) A' A).obj F.inverse ≫ σ) ≅ eqToHom h) := by
  have hX {A : LevelData k 1 (Fin 2)} {L : LevelData k 1 (Fin 1)}
      (hA : A.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom = L) :
      restrictObj (endMap.{w + 2} i) (levelDiagram (chainPlaces 1) A) =
        levelDiagram (chainPlaces 0) L :=
    (restrictObj_chainPlaces (SimplexCategory.δ i) A).trans (congrArg _ hA)
  obtain ⟨e, he⟩ := exists_levelHom_of_trans hL hc hc' (hX hA) hY
    (σ := restrictMap (endMap i) σ) (fun s => hσ _) fun _ => hσ' _
  refine ⟨e, fun A' hA' F _ G hG g => ?_⟩
  obtain ⟨h, ⟨j⟩⟩ := he _ (hX hA') (restrictMap (endMap i) ((Points.levelTrans _ A A').obj F)) G
    (restrictMap_levelTrans_heq (SimplexCategory.δ i) hA hA' hG) g
  exact ⟨h, nonempty_restrictMap_comp_iso (endMap i)
    (levelTransComp (chainPlaces 1) F.inverseComp ≪≫ eqToIso (levelTrans_id _)) h j⟩

/-- The inverse of a morphism, followed by a transformation. -/
theorem exists_trans_of_ends {A' : LevelData k 1 (Fin 2)} (F : LevelHom A A')
    [∀ S i j h, ((F.hom S).app i j h).IsEquivalence] {σ : levelDiagram (chainPlaces 1) A ⟶ Y}
    (hσ : KeepsIndices σ) (hσ' : ∀ s, HasInverse (σ.app s))
    (h : ∀ i, ∃ h, Nonempty (restrictMap (endMap i)
      ((Points.levelTrans (chainPlaces 1) A' A).obj F.inverse ≫ σ) ≅ eqToHom h)) :
    ∃ ψ : levelDiagram (chainPlaces 1) A' ⟶ Y, KeepsIndices ψ ∧ (∀ s, HasInverse (ψ.app s)) ∧
      ∀ i, ∃ h, Nonempty (restrictMap (endMap i) ψ ≅ eqToHom h) :=
  ⟨_, (keepsIndices_levelTrans _ _).comp hσ, fun s => (hasInverse_levelTrans _ F s).comp (hσ' s), h⟩

end Ends

section Bimodules

variable {C D C' D' : FiniteTensorCat.{w, w, w + 1} k}
  {X Y : Diagrams (chainShape.{w + 2} 1) (RexOp.{w} k)}

/-- A diagram that is equivalent to that of a finite bimodule category and that has the diagrams of
two finite tensor categories at its ends is equivalent to that of a finite bimodule category between
these, by a transformation that is an identity at the ends up to isomorphism. -/
theorem exists_bimodule_trans (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
    (hX : X = levelDiagram (chainPlaces 1) M.moritaLevel.1)
    (hY₁ : restrictObj (endMap 1) Y =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage C'.collage))
    (hY₀ : restrictObj (endMap 0) Y =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage D'.collage))
    {σ : X ⟶ Y} (hσ : KeepsIndices σ) (hσ' : ∀ s, HasInverse (σ.app s)) :
    ∃ N : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier,
      ∀ X', X' = levelDiagram (chainPlaces 1) N.moritaLevel.1 → ∃ ψ : X' ⟶ Y, KeepsIndices ψ ∧
        (∀ s, HasInverse (ψ.app s)) ∧
          ∀ i, ∃ h, Nonempty (restrictMap (endMap i) ψ ≅ eqToHom h) := by
  subst hX
  have hC (C : FiniteTensorCat.{w, w, w + 1} k) :=
    (moritaCondition.ofCollage C.collage C.isMoritaDiagram_collage).2
  obtain ⟨e₁, h₁⟩ := exists_levelHom_of_end (i := 1) (hC C).1 (hC C).2 (hC C').2
    (congrArg Subtype.val M.moritaLevel_pullback_source) hY₁ hσ fun s => (hσ' s).isEquivalence
  obtain ⟨e₀, h₀⟩ := exists_levelHom_of_end (i := 0) (hC D).1 (hC D).2 (hC D').2
    (congrArg Subtype.val M.moritaLevel_pullback_target) hY₀ hσ fun s => (hσ' s).isEquivalence
  obtain ⟨N, F, hF, ⟨G₁, hG₁, g₁⟩, G₀, hG₀, g₀⟩ := exists_levelHom_of_ends M e₁ e₀
  exact ⟨N, fun X' hX' => hX' ▸ exists_trans_of_ends F hσ hσ' (Fin.forall_fin_two.2
    ⟨h₀ _ (congrArg Subtype.val N.moritaLevel_pullback_target) F G₀ hG₀ g₀,
      h₁ _ (congrArg Subtype.val N.moritaLevel_pullback_source) F G₁ hG₁ g₁⟩)⟩

end Bimodules

end Supplements
