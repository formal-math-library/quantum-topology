/-
The transformations of the diagrams of bimodule categories are bimodule functors.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.EndTransformations

/-!
# Bimodule functors from transformations

The transformations between the diagrams of two bimodule categories that keep the indices and are
identities at both ends are those of bimodule functors, up to modifications that are identities at
the ends.

## Main results

* `Supplements.nonempty_bimoduleFunctor`: there is a bimodule functor, namely zero.
* `Supplements.exists_bimoduleFunctor`: the bimodule functor of a transformation.
-/

universe w u

noncomputable section

open CategoryTheory Limits Simplicial SSet Canon InfinityCat
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Points
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictMap restrictFunctor)

namespace Supplements

variable {k : Type w} [Field k]

/-- The transformation of a morphism of level diagrams keeps the indices. -/
theorem keepsIndices_levelTrans {m a : ℕ} {K : SSet.{w + 2}} (P : K ⟶ nerve (Place.{w + 2} m a))
    {L L' : LevelData k m (Fin (a + 1))} (G : LevelHom L L') :
    KeepsIndices ((levelTrans P L L').obj G) :=
  fun _ _ => rfl

variable {C D : FiniteTensorCat.{w, w, w + 1} k}

section Zero

open MonoidalCategory ZeroObject

/-- There is a bimodule functor between any two bimodule categories, namely zero. -/
theorem nonempty_bimoduleFunctor (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    Nonempty (BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) := by
  have h₀ : IsZero (0 : N.carrier) := isZero_zero _
  have hl (c : C.carrier) : IsZero (MonoidalLeftActionStruct.actionObj c (0 : N.carrier)) := by
    have := (BimoduleCategory.left_actionLeft (k := k) (D := D.carrier)
      (M := N.carrier) c).additive
    exact (MonoidalLeftAction.actionLeft N.carrier c).map_isZero h₀
  have hr {n : N.carrier} (h : IsZero n) (d : D.carrier) :
      IsZero (MonoidalRightActionStruct.actionObj n d) := by
    have := (BimoduleCategory.right_actionRight (k := k) (C := C.carrier)
      (M := N.carrier) d).additive
    exact (MonoidalRightAction.actionRight N.carrier d).map_isZero h
  exact ⟨{
    toFunctor := (Functor.const _).obj 0
    rightExactLinear :=
      { additive := ⟨h₀.eq_of_src _ _⟩
        linear := ⟨fun _ _ => h₀.eq_of_src _ _⟩
        preservesFiniteColimits := ⟨fun J _ _ =>
          Functor.preservesColimitsOfShape_of_isZero _ (Functor.isZero _ fun _ => h₀) J⟩ }
    leftLinear :=
      { μₗ _ _ := 0
        μₗ_associativity _ _ _ := (hl _).eq_of_src _ _
        μₗ_unitality _ := h₀.eq_of_tgt _ _
        δₗ _ _ := 0
        δₗ_associativity _ _ _ := h₀.eq_of_src _ _
        δₗ_unitality_inv _ := h₀.eq_of_src _ _
        μₗ_comp_δₗ _ _ := (hl _).eq_of_src _ _
        δₗ_comp_μₗ _ _ := h₀.eq_of_src _ _ }
    rightLinear :=
      { μᵣ _ _ := 0
        μᵣ_associativity _ _ _ := (hr h₀ _).eq_of_src _ _
        μᵣ_unitality _ := h₀.eq_of_tgt _ _
        δᵣ _ _ := 0
        δᵣ_associativity _ _ _ := h₀.eq_of_src _ _
        δᵣ_unitality_inv _ := h₀.eq_of_src _ _
        μᵣ_comp_δᵣ _ _ := (hr h₀ _).eq_of_src _ _
        δᵣ_comp_μᵣ _ _ := h₀.eq_of_src _ _ }
    μ_middle _ _ _ := (hr (hl _) _).eq_of_src _ _ }⟩

end Zero

/-- An identity between equal level diagrams. -/
theorem exists_heq_id {m a : ℕ} {L L' A : LevelData k m (Fin (a + 1))} (h : L = A) (h' : L' = A) :
    ∃ G : LevelHom L L', G ≍ LevelHom.id A := by
  subst h h'
  exact ⟨_, HEq.rfl⟩

variable {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}

variable (M) in
/-- The ends of the level diagram of a bimodule category. -/
theorem pullback_moritaLevel_eq (i : Fin 2) :
    M.moritaLevel.1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom =
      ![LevelData.ofCollage D.collage, LevelData.ofCollage C.collage] i := by
  fin_cases i
  · exact congrArg Subtype.val M.moritaLevel_pullback_target
  · exact congrArg Subtype.val M.moritaLevel_pullback_source

/-- The transformation of a bimodule functor is an identity at both ends. -/
theorem exists_restrictMap_moritaHom_eq
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) (i : Fin 2) :
    ∃ h, restrictMap (endMap i)
      ((levelTrans (chainPlaces.{w + 2} 1) _ _).obj ((moritaHom M N).obj F)) = eqToHom h := by
  have hF : (LevelHom.pullbackFunctor (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom).obj
      ((moritaHom M N).obj F) ≍
        LevelHom.id (![LevelData.ofCollage D.collage, LevelData.ofCollage C.collage] i) := by
    fin_cases i
    · exact FiniteBimoduleCat.heq_pullback_target F
    · exact FiniteBimoduleCat.heq_pullback_source F
  obtain ⟨h, h'⟩ := exists_pullbackTrans_obj_eq.{w, w + 2} (SimplexCategory.δ i)
    (pullback_moritaLevel_eq M i) (pullback_moritaLevel_eq N i) hF
  exact ⟨h, (Functor.congr_obj (levelTrans_comp_restrictFunctor (SimplexCategory.δ i) _ _)
    ((moritaHom M N).obj F)).trans h'⟩

/-- A transformation between the diagrams of two bimodule categories that keeps the indices and is
an identity at both ends is that of a bimodule functor, up to a modification that is an identity at
the ends. -/
theorem exists_bimoduleFunctor
    {σ : levelDiagram (chainPlaces.{w + 2} 1) M.moritaLevel.1 ⟶
      levelDiagram (chainPlaces 1) N.moritaLevel.1} (hσ : KeepsIndices σ)
    (hσ' : ∀ i, ∃ h, restrictMap (endMap i) σ = eqToHom h) :
    ∃ (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
      (β : (levelTrans (chainPlaces 1) _ _).obj ((moritaHom M N).obj F) ≅ σ),
        ∀ i, ∃ h, (restrictFunctor (endMap i) _ _).map β.hom = eqToHom h := by
  choose K hK using fun i =>
    exists_heq_id (pullback_moritaLevel_eq M i) (pullback_moritaLevel_eq N i)
  let Φ₀ (i : Fin 2) : LevelHom
      (M.moritaLevel.1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
      (N.moritaLevel.1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) ⥤
        (restrictObj (endMap i) (levelDiagram (chainPlaces 1) M.moritaLevel.1) ⟶
          restrictObj (endMap i) (levelDiagram (chainPlaces 1) N.moritaLevel.1)) :=
    pullbackTrans (SimplexCategory.δ i) _ _
  have (i : Fin 2) : (Φ₀ i).Full :=
    full_pullbackTrans _ M.moritaLevel.2.1 M.moritaLevel.2.2 N.moritaLevel.2.2
  have (i : Fin 2) : (Φ₀ i).Faithful :=
    faithful_pullbackTrans _ M.moritaLevel.2.1 M.moritaLevel.2.2 N.moritaLevel.2.2
  exact exists_moritaHom_trans_iso (levelReading M.moritaLevel.1) (levelReading N.moritaLevel.1)
    (levelTransIso _ _) (Φ₀ := Φ₀) (fun i => levelTrans_comp_restrictFunctor _ _ _)
    (keepsIndices_levelTrans _) (K := K) (hK 1) (hK 0) (fun i => exists_pullbackTrans_obj_eq _
      (pullback_moritaLevel_eq M i) (pullback_moritaLevel_eq N i) (hK i)) hσ hσ'

end Supplements
