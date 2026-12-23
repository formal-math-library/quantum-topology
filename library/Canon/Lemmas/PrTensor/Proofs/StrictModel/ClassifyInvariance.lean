import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.GridMaps
import Canon.Lemmas.CircleCore.PathLifts
import Canon.Lemmas.Links3.Proofs.SimplicialSet.InjectivelyFibrant
import Canon.Lemmas.PrTensor.Proofs.StrictModel.ReedyFibrant

/-!
# Classifications are invariant under levelwise weak equivalences

A levelwise weak equivalence from a diagram that is a discretely fibrant Segal space along a
direction to an injectively fibrant one gives a levelwise weak equivalence of classifications in
this direction.

## Main results

* `Canon.GammaSpace.isLevelwiseWeakEquivalence_classifyMap`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace Canon

/-- A map of simplicial spaces that lifts against all monomorphisms gives one of vertices. -/
theorem SimplicialSpace.rlp_levelVerticesMap_of_rlp {X Y : SimplicialSpace.{u}} {F : X ⟶ Y}
    (hF : (MorphismProperty.monomorphisms SimplicialSpace.{u}).rlp F) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (levelVerticesMap F) := fun K L c hc ↦
  ⟨fun {u v} sq ↦ by
    have : Mono c := hc
    have := hF _ (mono_discreteSpaceMap c)
    have sq' : CommSq ((discreteHomEquiv K X).symm u) (discreteSpaceMap c) F
        ((discreteHomEquiv L Y).symm v) := ⟨(discreteHomEquiv K Y).injective (by
          refine Eq.trans ?_ (sq.w.trans ?_)
          · exact congrArg (· ≫ levelVerticesMap F) ((discreteHomEquiv K X).apply_symm_apply u)
          · exact congrArg (c ≫ ·) ((discreteHomEquiv L Y).apply_symm_apply v).symm)⟩
    exact ⟨⟨discreteHomEquiv L X sq'.lift,
      (congrArg (discreteHomEquiv K X) sq'.fac_left).trans (Equiv.apply_symm_apply _ _),
      (congrArg (discreteHomEquiv L Y) sq'.fac_right).trans (Equiv.apply_symm_apply _ _)⟩⟩⟩

namespace MultiSimplicialSpace

open SimplicialSpace

variable {n : ℕ} {i : Fin n} {X Y : MultiSimplicialSpace.{u} n}

/-- A map that is a trivial fibration of vertices along a direction gives trivial fibrations of
classifications. -/
theorem rlp_classifyFamilyMap {F : X ⟶ Y} (hX : IsSegalAlong i X) (hY : IsSegalAlong i Y)
    (hF : ∀ k, (MorphismProperty.monomorphisms SSet.{u}).rlp ((directionVerticesMap i F).app k))
    (k : (MultiSimplex n)ᵒᵖ) (b : SimplexCategoryᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (((classifyFamilyMap i F).app k).app b) := by
  have := quasicategory_directionVertices hX (op (zeroAbove i k.unop))
  have := quasicategory_directionVertices hY (op (zeroAbove i k.unop))
  refine rlp_pinnedDiagramMap_app _ (directionObjects_le_preimage_map i F k) (hF k) ?_ b
  exact rlp_restrictMap_map_image _ ((directionVerticesMap i F).naturality _)
    (SSet.core_le_preimage _) (directionObjects_le_preimage_map i F k) (SSet.rlp_coreMap
      (hasEquivalenceHornFillers_directionVertices hY _) _ (hF _))

open AdditionalLemmas.CircleCore (pathEnd pathsFrom pathsFromEnd)

/-- The paths in the lines of a diagram from the images of the points of another, in two forms. -/
theorem exists_direction_pathsFrom (F : X ⟶ Y) (k : MultiSimplex n) :
    ∃ e : direction (pathsFrom F) i k ≅
        pathsFrom (X := X.direction i k) (Y := Y.direction i k)
          (Functor.whiskerLeft (directionFunctor i k).op F),
      e.hom ≫ pullback.fst _ _ =
          Functor.whiskerLeft (directionFunctor i k).op (pullback.fst F (pathEnd Y 0)) ∧
        e.hom ≫ pathsFromEnd _ =
          Functor.whiskerLeft (directionFunctor i k).op (pathsFromEnd F) := by
  let R := (Functor.whiskeringLeft _ _ SSet.{u}).obj (directionFunctor i k).op
  have sq := (IsPullback.of_hasPullback F (pathEnd Y 0)).map R
  refine ⟨sq.isoPullback, sq.isoPullback_hom_fst, ?_⟩
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) sq.isoPullback_hom_snd)

/-- The constant paths in a diagram. -/
def constantPaths (Y : MultiSimplicialSpace.{u} n) : Y ⟶ AdditionalLemmas.CircleCore.pathDiagram Y where
  app j := HigherCat.pathSpace.const (Y.obj j)
  naturality _ _ _ :=
    (MonoidalClosed.curry_natural_left _ _).symm.trans ((congrArg MonoidalClosed.curry
      (CartesianMonoidalCategory.whiskerLeft_snd _ _)).trans
      (MonoidalClosed.curry_natural_right _ _))

theorem constantPaths_pathEnd (Y : MultiSimplicialSpace.{u} n) (e : Fin 2) :
    constantPaths Y ≫ pathEnd Y e = 𝟙 Y :=
  NatTrans.ext (funext fun j ↦ HigherCat.pathSpace.const_ev (Y.obj j) e)

/-- A levelwise weak equivalence from a discretely fibrant Segal space along a direction to an
injectively fibrant one gives a levelwise weak equivalence of classifications. -/
theorem isLevelwiseWeakEquivalence_classifyFunctor_map {F : X ⟶ Y}
    (hF : IsLevelwiseWeakEquivalence F) (hX : IsSegalAlong i X) (hY : IsInjectivelyFibrant Y) :
    IsLevelwiseWeakEquivalence ((classifyFunctor i).map F) := by
  have w : 𝟙 X ≫ F = (F ≫ constantPaths Y) ≫ pathEnd Y 0 := by
    rw [Category.assoc, constantPaths_pathEnd, Category.id_comp, Category.comp_id]
  let s : X ⟶ pathsFrom F := pullback.lift (𝟙 X) (F ≫ constantPaths Y) w
  let p : pathsFrom F ⟶ X := pullback.fst F (pathEnd Y 0)
  have hs : s ≫ p = 𝟙 X := pullback.lift_fst _ _ _
  have hq : s ≫ pathsFromEnd F = F := by
    rw [pullback.lift_snd_assoc, Category.assoc, constantPaths_pathEnd, Category.comp_id]
  have hY' := (Published3.Links.InjectivelyFibrant.isInjectivelyFibrant_iff Y).1 hY
  have hN k := (Published3.Links.InjectivelyFibrant.isInjectivelyFibrant_iff (X.direction i k)).1
    (hX.isDiscretelyFibrant k).isInjectivelyFibrant
  have hM k := (Published3.Links.InjectivelyFibrant.isInjectivelyFibrant_iff (Y.direction i k)).1
    (isInjectivelyFibrant_direction hY i k)
  have hp₁ : ∀ k, (MorphismProperty.monomorphisms SimplicialSpace.{u}).rlp
      (Functor.whiskerLeft (directionFunctor i k).op p) := fun k ↦ by
    obtain ⟨e, he, -⟩ := exists_direction_pathsFrom (i := i) F k
    rw [← he]
    exact MorphismProperty.comp_mem _ _ _ (fun _ _ _ _ ↦ inferInstance)
      (AdditionalLemmas.CircleCore.rlp_pathsFrom_fst (hM k))
  have hq₁ : ∀ k, (MorphismProperty.monomorphisms SimplicialSpace.{u}).rlp
      (Functor.whiskerLeft (directionFunctor i k).op (pathsFromEnd F)) := fun k ↦ by
    obtain ⟨e, -, he⟩ := exists_direction_pathsFrom (i := i) F k
    rw [← he]
    exact MorphismProperty.comp_mem _ _ _ (fun _ _ _ _ ↦ inferInstance)
      (AdditionalLemmas.CircleCore.rlp_pathsFromEnd (hN k) (hM k) fun _ ↦
        (HigherCat.Bridge.isWeakEquivalence_iff _).1 (hF _))
  have hd : ∀ k, (direction (pathsFrom F) i k).IsDiscretelyFibrant := fun k ↦
    (IsDiscreteFibration.of_isInjectiveFibration fun _ _ c hc _ ↦ hp₁ k c hc).isDiscretelyFibrant
      (hX.isDiscretelyFibrant k)
  have hE : IsSegalAlong i (pathsFrom F) := ⟨hd, fun k ↦
    (hX.isSegalSpace k).of_levelwise_target (F := Functor.whiskerLeft (directionFunctor i k).op p)
      (fun b ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2
        (AdditionalLemmas.CircleCore.isWeakEquivalence_pathsFrom_fst hY' _)) fun a ↦ by
          have := (hd k).kanComplex_mapSpace (SSet.stdSimplex.{u}.obj a.unop)
          exact isFibrant_of_fibration (evalStd a.unop _).inv⟩
  have hS : IsSegalAlong i Y := ⟨fun k ↦ isDiscretelyFibrant_direction hY i k, fun k ↦
    (hX.isSegalSpace k).of_levelwise (F := Functor.whiskerLeft (directionFunctor i k).op F)
      (fun b ↦ hF _) fun a ↦ hY.kanComplex_obj _⟩
  have hcp : IsLevelwiseWeakEquivalence ((classifyFunctor i).map p) := fun k ↦
    .of_rlp (rlp_classifyFamilyMap hE hX (fun k ↦ rlp_levelVerticesMap_of_rlp (hp₁ k.unop)) k _)
  have hcq : IsLevelwiseWeakEquivalence ((classifyFunctor i).map (pathsFromEnd F)) := fun k ↦
    .of_rlp (rlp_classifyFamilyMap hE hS (fun k ↦ rlp_levelVerticesMap_of_rlp (hq₁ k.unop)) k _)
  have hcs : IsLevelwiseWeakEquivalence ((classifyFunctor i).map s) := fun k ↦
    (IsWeakEquivalence.comp_iff_left (hcp k)).1 (by
      rw [← NatTrans.comp_app, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id]
      exact .id _)
  rw [← hq, Functor.map_comp]
  exact fun k ↦ (hcs k).comp (hcq k)

/-- Classification preserves monomorphisms. -/
theorem mono_classifyFunctor_map (F : X ⟶ Y) [Mono F] : Mono ((classifyFunctor i).map F) := by
  have h : ∀ k, Mono (((classifyFunctor i).map F).app k) := fun k ↦ by
    have : ∀ a, Mono (((directionVerticesMap i F).app k).app a) := fun a ↦
      (mono_iff_injective _).2 ((mono_iff_injective ((F.app _).app (op ⦋0⦌))).1 inferInstance)
    have : Mono ((directionVerticesMap i F).app k) := NatTrans.mono_of_mono_app _
    let P : SSet.{u} := SSet.stdSimplex.obj (k.unop i)
    have : (ihom P).PreservesMonomorphisms :=
      Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction P)
    have hm : Mono ((pinnedMaps (directionObjects i X k) P).ι ≫
      (ihom P).map ((directionVerticesMap i F).app k)) := mono_comp _ _
    have e : ((classifyFunctor i).map F).app k ≫ (pinnedMaps (directionObjects i Y k) P).ι =
      (pinnedMaps (directionObjects i X k) P).ι ≫
        (ihom P).map ((directionVerticesMap i F).app k) := rfl
    exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hm e
  exact NatTrans.mono_of_mono_app _

end MultiSimplicialSpace

namespace GammaSpace

open MultiSimplicialSpace

variable {n : ℕ} {i : Fin n} {A B : GammaSpace.{u} n}

/-- A levelwise weak equivalence from a discretely fibrant Segal space along a direction to an
injectively fibrant one gives a levelwise weak equivalence of classifications. -/
theorem isLevelwiseWeakEquivalence_classifyMap {F : A ⟶ B} (hF : IsLevelwiseWeakEquivalence F)
    (hA : ∀ m, IsSegalAlong i (A.level m)) (hB : IsInjectivelyFibrant B) :
    IsLevelwiseWeakEquivalence (classifyMap i F) := fun p ↦
  isLevelwiseWeakEquivalence_classifyFunctor_map (F := (Functor.curry.map F).app p.1)
    (fun _ ↦ hF _) (hA p.1.card) (hB.gammaLevel p.1) p.2

/-- Classification preserves monomorphisms. -/
theorem mono_classifyMap (F : A ⟶ B) [Mono F] : Mono (classifyMap i F) := by
  have h : ∀ p, Mono ((classifyMap i F).app p) := fun p ↦ by
    have : Mono ((Functor.curry.map F).app p.1) :=
      have : ∀ k, Mono (((Functor.curry.map F).app p.1).app k) := fun k ↦
        inferInstanceAs (Mono (F.app (p.1, k)))
      NatTrans.mono_of_mono_app _
    have := mono_classifyFunctor_map (i := i) ((Functor.curry.map F).app p.1)
    exact inferInstanceAs (Mono (((classifyFunctor i).map ((Functor.curry.map F).app p.1)).app p.2))
  exact NatTrans.mono_of_mono_app _

end GammaSpace

end Canon

end
