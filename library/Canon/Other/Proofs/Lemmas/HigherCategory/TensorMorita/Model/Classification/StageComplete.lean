import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Collapse
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Stage

/-!
# Stages below their direction

In a complete Segal space the degeneracies are weak equivalences onto the simplices with invertible
edges. So at indices vanishing from a direction on, with complete line in that direction, the map
into the stage of that direction is a weak equivalence, and the stage of a complete `n`-fold Segal
space is complete in the earlier directions.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

/-- Maps out of a terminal object are the values: the constant maps are an isomorphism. -/
theorem isIso_curry_snd_of_isTerminal {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {D : C} [Closed D] (hD : IsTerminal D) (Y : C) : IsIso (curry (snd D Y)) := by
  refine ⟨lift (hD.from _) (𝟙 _) ≫ (ihom.ev D).app Y, ?_, uncurry_injective ?_⟩
  · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, hD.comp_from,
      show lift (hD.from Y) (curry (snd D Y)) = lift (hD.from Y) (𝟙 Y) ≫ D ◁ curry (snd D Y) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), Category.assoc, ← uncurry_eq,
      uncurry_curry, CartesianMonoidalCategory.lift_snd]
  · rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      ← Category.assoc, show snd D _ ≫ lift (hD.from _) (𝟙 _) = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _ (hD.hom_ext _ _) (by simp), Category.id_comp,
      uncurry_id_eq_ev]

namespace SimplicialSpace

variable {Z : SimplicialSpace.{u}}

/-- In a complete Segal space the degeneracies are weak equivalences onto the simplices with
invertible edges. -/
theorem IsCompleteSegalSpace.isWeakEquivalence_componentsLift_degeneracy
    (h : Z.IsCompleteSegalSpace) (a : SimplexCategory) :
    IsWeakEquivalence (componentsLift (Z.invertibleSimplices a) (Z.degeneracy a)
      (Z.π₀_mk_degeneracy_mem a)) := by
  induction a using SimplexCategory.rec with | _ m =>
  have : SSet.KanComplex (Z _⦋m⦌) := h.isKan _
  let ι := (componentsSubcomplex (Z _⦋m⦌) (Z.invertibleSimplices ⦋m⦌)).ι
  refine IsWeakEquivalence.of_isHomotopic (g := ι ≫ Z.vertex ⦋m⦌ 0) ?_ (isHomotopic_of_comp_ι ?_)
  · refine IsHomotopic.of_eq ?_
    rw [componentsLift_ι_assoc, Z.degeneracy_vertex]
  · rw [Category.assoc, componentsLift_ι, Category.id_comp, Category.assoc]
    cases m with
    | zero =>
      refine IsHomotopic.of_eq ?_
      rw [← Z.map_comp, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id, Z.map_id,
        Category.comp_id]
    | succ m => exact (h.isHomotopic_degenerate m ι (π₀_mk_mem_of_componentsSubcomplex _) 0).symm

end SimplicialSpace

namespace MultiSimplicialSpace

open SimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ} {i : Fin n} {X : MultiSimplicialSpace.{u} n} {k : MultiSimplex n}

/-- A map into a multi-index vanishing from a direction on, which is an identity below that
direction, is an isomorphism. -/
theorem isIso_of_eqToHom_of_zero {a : MultiSimplex n} (φ : a ⟶ k)
    (hk : ∀ l, i ≤ l → a l = ⦋0⦌ ∧ k l = ⦋0⦌) (hφ : ∀ l < i, ∃ h : a l = k l, φ l = eqToHom h) :
    IsIso φ := by
  have : ∀ l, IsIso (φ l) := fun l ↦ by
    by_cases hl : i ≤ l
    · have : Subsingleton (a l ⟶ k l) := by rw [(hk l hl).2]; infer_instance
      rw [Subsingleton.elim (φ l) (eqToHom ((hk l hl).1.trans (hk l hl).2.symm))]
      exact (eqToIso ((hk l hl).1.trans (hk l hl).2.symm)).isIso_hom
    · obtain ⟨h, e⟩ := hφ l (not_le.1 hl)
      rw [e]
      exact (eqToIso h).isIso_hom
  exact (isIso_pi_iff φ).2 this

/-- The index vanishing above a direction of an index vanishing there is the index. -/
theorem isIso_toZeroAbove_of_zero (hk : ∀ l, i < l → k l = ⦋0⦌) : IsIso (toZeroAbove i k) := by
  have h : ∀ l, IsIso (toZeroAbove i k l) := fun l ↦ by
    by_cases hl : i < l
    · have hz : zeroAbove i k l = ⦋0⦌ := if_pos hl
      have : Subsingleton (k l ⟶ zeroAbove i k l) := by rw [hz]; infer_instance
      rw [Subsingleton.elim (toZeroAbove i k l) (eqToHom ((hk l hl).trans hz.symm))]
      exact (eqToIso ((hk l hl).trans hz.symm)).isIso_hom
    · rw [toZeroAbove, dif_neg hl]
      exact (eqToIso (if_neg hl : zeroAbove i k l = k l).symm).isIso_hom
  exact (isIso_pi_iff _).2 h

/-- At indices vanishing above a direction all simplices have degenerate vertices. -/
theorem isIso_pinnedEndsι_app (hk : ∀ l, i < l → k l = ⦋0⦌) :
    IsIso ((pinnedEndsι i X).app (op k)) := by
  have := isIso_toZeroAbove_of_zero hk
  let d := X.map (((directionFunctors i).map (toZeroAbove i k)).app ⦋0⦌).op
  have : ∀ l, IsIso (((pinnedEndsι i X).app (op k)).app l) := fun l ↦
    (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun x ↦
      ⟨⟨x, (mem_pinnedLevel_iff i X x).2 fun v ↦
        ⟨(inv d).app l ((X.map (directionVertex i k v).op).app l x),
          ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id d) l) _⟩⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The vertices of a point are terminal as a discrete simplicial space. -/
def isTerminalVertexPart (hk : k i = ⦋0⦌) :
    IsTerminal (discreteSpace (vertexPart ((directionShape.{u} i).obj k) : SSet.{u})) :=
  IsTerminal.ofUniqueHom
    (fun Z ↦
      { app := fun p ↦
          { app := fun l ↦ ↾fun _ ↦ ⟨_, SSet.stdSimplex.objEquiv.symm (eqToHom hk.symm), rfl⟩
            naturality := fun _ _ _ ↦ rfl }
        naturality := fun p q f ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
          Subtype.ext (SSet.stdSimplex.objEquiv.injective (by
            have : Subsingleton (q.unop ⟶ (Pi.eval (fun _ ↦ SimplexCategory) i).obj k) := by
              rw [show (Pi.eval (fun _ ↦ SimplexCategory) i).obj k = ⦋0⦌ from hk]; infer_instance
            exact Subsingleton.elim _ _)) })
    fun Z m ↦ NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun _ ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective (by
        have : Subsingleton (p.unop ⟶ (Pi.eval (fun _ ↦ SimplexCategory) i).obj k) := by
          rw [show (Pi.eval (fun _ ↦ SimplexCategory) i).obj k = ⦋0⦌ from hk]; infer_instance
        exact Subsingleton.elim _ _)))

/-- At a point the vertices are all simplices. -/
theorem isIso_vertexPart_ι (hk : k i = ⦋0⦌) :
    IsIso (vertexPart ((directionShape.{u} i).obj k)).ι := by
  have : ∀ l, IsIso ((vertexPart ((directionShape.{u} i).obj k)).ι.app l) := fun l ↦
    (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun x ↦
      ⟨⟨x, SSet.stdSimplex.objEquiv.symm (eqToHom hk.symm),
        SSet.stdSimplex.objEquiv.injective (by
          have : Subsingleton ((op l.unop).unop ⟶ (Pi.eval (fun _ ↦ SimplexCategory) i).obj k) := by
            rw [show (Pi.eval (fun _ ↦ SimplexCategory) i).obj k = ⦋0⦌ from hk]; infer_instance
          exact Subsingleton.elim _ _)⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- Over an index vanishing from a direction on, whose line in that direction is complete, the
pinned families are weak equivalences. -/
theorem isWeakEquivalence_pinnedSelf_of_zero
    (hl : (X.direction i (zeroAbove i k)).IsCompleteSegalSpace) (hk : ∀ l, i ≤ l → k l = ⦋0⦌)
    (p : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((pinnedSelf i X).app (op k)).app p) := by
  let D := discreteSpace (vertexPart ((directionShape.{u} i).obj k) : SSet.{u})
  let W := ((directions i).obj X).obj (op (zeroAbove i k))
  let A := (Functor.const SimplexCategoryᵒᵖ).obj ((pinnedEnds i X).obj (op k))
  have hD : IsTerminal D := isTerminalVertexPart (hk i le_rfl)
  have := isIso_vertexPart_ι (hk i le_rfl)
  have sq := isPullback_pinnedPower i X (op k)
  have : IsIso (discreteSpaceMap (vertexPart ((directionShape.{u} i).obj k)).ι) := inferInstance
  have : IsIso (MonoidalClosed.pre
      (discreteSpaceMap (vertexPart ((directionShape.{u} i).obj k)).ι)) :=
    ⟨MonoidalClosed.pre (inv (discreteSpaceMap (vertexPart ((directionShape.{u} i).obj k)).ι)),
      by rw [← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id],
      by rw [← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id]⟩
  have : IsIso ((MonoidalClosed.pre (discreteSpaceMap
      (vertexPart ((directionShape.{u} i).obj (op k).unop)).ι)).app
        (((directions i).obj X).obj (op k))) := inferInstance
  have hsnd := sq.isIso_snd_of_isIso
  let g : A ⟶ W.invertiblePart := lift (hD.from A) (𝟙 A) ≫ selfObjects i X (op k)
  have hg : pinnedSelfApp i X (op k) ≫ (pullback.snd (powerToVertices i X)
      (objectsPowerToPower i X)).app (op k) = g ≫ curry (snd D W.invertiblePart) := by
    refine (sq.lift_snd _ _ _).trans ?_
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd]
    refine congrArg curry ?_
    have e : snd D A ≫ lift (hD.from A) (𝟙 A) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (hD.hom_ext _ _) (by simp)
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) e.symm)).trans (Category.assoc _ _ _)
  have hgp : IsWeakEquivalence (g.app p) := by
    let v : (⦋0⦌ : SimplexCategory) ⟶ k i := eqToHom (hk i le_rfl).symm
    let φ := ((directionFunctors i).map (fromZeroAbove i k)).app ⦋0⦌ ≫ directionVertex i k v
    have hφ : IsIso φ := isIso_of_eqToHom_of_zero φ (fun l hl ↦ ⟨by
        by_cases h : l = i
        · subst h; exact directionFunctor_obj_self _
        · refine (directionFunctor_obj_of_ne h _).trans ((if_pos ?_))
          exact lt_of_le_of_ne hl (Ne.symm h), hk l hl⟩) fun l hl ↦ by
      have hz : zeroAbove i k l = k l := if_neg (not_lt.2 hl.le)
      refine ⟨(directionFunctor_obj_of_ne hl.ne _).trans hz, ?_⟩
      change dite _ _ _ ≫ (directionFunctor i k).map v l ≫ GammaSpace.directionSelf i k l = _
      refine (congrArg (· ≫ _) (dif_neg hl.ne)).trans ?_
      rw [GammaSpace.directionSelf, dif_neg hl.ne,
        directionFunctor_map_of_ne hl.ne, fromZeroAbove, dif_neg (not_lt.2 hl.le)]
      simp only [Category.assoc]
      repeat' erw [eqToHom_trans]
    have := isIso_pinnedEndsι_app (X := X) fun l hl ↦ hk l hl.le
    have e : g.app p ≫ W.invertiblePartι.app p =
        ((pinnedEndsι i X).app (op k) ≫ X.map φ.op) ≫ W.degeneracy p.unop := by
      rw [← NatTrans.comp_app, Category.assoc, selfObjects, invertiblePartLift_ι]
      refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      let a := ((hD.from A).app p).app l x
      change (X.map (((directionFunctors i).map (fromZeroAbove i k)).app p.unop).op).app l
          ((X.map (directionVertex i k (SSet.stdSimplex.objEquiv a.1)).op).app l x.1) =
        (X.map ((directionFunctor i (zeroAbove i k)).map
          (SimplexCategory.const p.unop ⦋0⦌ 0)).op).app l ((X.map φ.op).app l x.1)
      have key : ∀ {a b c : MultiSimplex n} (f : a ⟶ b) (g : b ⟶ c) (z : (X.obj (op c)).obj l),
          (X.map f.op).app l ((X.map g.op).app l z) = (X.map (f ≫ g).op).app l z := fun f g z ↦ by
        rw [op_comp, X.map_comp, NatTrans.comp_app]
        rfl
      refine (key _ _ _).trans (Eq.trans ?_ (key _ _ _).symm)
      refine congrArg (fun f ↦ (X.map (Quiver.Hom.op f)).app l x.1) ?_
      suffices H : ∀ w : p.unop ⟶ k i,
          ((directionFunctors i).map (fromZeroAbove i k)).app p.unop ≫ directionVertex i k w =
            (directionFunctor i (zeroAbove i k)).map (SimplexCategory.const p.unop ⦋0⦌ 0) ≫ φ from
        H _
      intro w
      have : Subsingleton (p.unop ⟶ k i) := by rw [hk i le_rfl]; infer_instance
      rw [Subsingleton.elim w (SimplexCategory.const p.unop ⦋0⦌ 0 ≫ v), directionVertex,
        Functor.map_comp, Category.assoc]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (((directionFunctors i).map (fromZeroAbove i k)).naturality
          (SimplexCategory.const p.unop ⦋0⦌ 0)).symm).trans (Category.assoc _ _ _))
    have e' : g.app p = ((pinnedEndsι i X).app (op k) ≫ X.map φ.op) ≫
        componentsLift (W.invertibleSimplices p.unop) (W.degeneracy p.unop)
          (W.π₀_mk_degeneracy_mem p.unop) :=
      (cancel_mono (componentsSubcomplex (W.obj p) (W.invertibleSimplices p.unop)).ι).1
        (e.trans ((congrArg (_ ≫ ·) (componentsLift_ι _ _ _).symm).trans
          (Category.assoc _ _ _).symm))
    rw [e']
    exact (IsWeakEquivalence.of_isIso _).comp
      (hl.isWeakEquivalence_componentsLift_degeneracy p.unop)
  have := isIso_curry_snd_of_isTerminal hD W.invertiblePart
  refine (IsWeakEquivalence.comp_iff_left
    (IsWeakEquivalence.of_isIso ((@asIso _ _ _ _ _ hsnd).app p).hom)).1 ?_
  refine ((NatTrans.congr_app hg p).symm ▸ ?_ :
    IsWeakEquivalence ((pinnedSelfApp i X (op k) ≫
      (pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app (op k)).app p))
  exact hgp.comp (IsWeakEquivalence.of_isIso ((curry (snd D W.invertiblePart)).app p))

/-- An injectively fibrant `n`-fold Segal space is Segal along every direction. -/
theorem isSegalAlong_of_isNFoldSegalSpace (hX : IsInjectivelyFibrant X)
    (hN : X.IsNFoldSegalSpace) (i : Fin n) : IsSegalAlong i X :=
  ⟨isDiscretelyFibrant_direction hX i, hN.isSegal i⟩

/-- At an index vanishing from a direction on, whose line in that direction is complete, an
injectively fibrant space maps by a weak equivalence into the stage of that direction. -/
theorem isWeakEquivalence_toStage_of_zero (hX : IsInjectivelyFibrant X)
    (hl : (X.direction i (zeroAbove i k)).IsCompleteSegalSpace) (hk : ∀ l, i ≤ l → k l = ⦋0⦌) :
    IsWeakEquivalence ((toStage i X).app (op k)) := by
  have := isIso_pinnedEndsι_app (X := X) fun l hl ↦ hk l hl.le
  have := hX.kanComplex_obj (op k)
  have : SSet.KanComplex ((pinnedEnds i X).obj (op k)) :=
    kanComplex_of_iso (asIso ((pinnedEndsι i X).app (op k))).symm
  refine IsWeakEquivalence.comp (isWeakEquivalence_constantVertexMap _
    (isDiscretelyFibrant_replacedRows_pinnedPower hX (op k)) fun p ↦ ?_)
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (op k))
  refine (IsWeakEquivalence.comp_iff_right
    (isWeakEquivalence_constantFamilyMaps inferInstance p.unop.len)).1 ?_
  change IsWeakEquivalence (constantFamilyMaps (SSet.stdSimplex.obj p.unop) _ ≫ _)
  rw [constantFamilyMaps_coherentPowers]
  exact (isWeakEquivalence_pinnedSelf_of_zero hl hk p).comp
    (isLevelwiseWeakEquivalence_replacedRowsUnit (op k) p)

/-- The stage of a direction of an injectively fibrant complete `n`-fold Segal space is complete
in the earlier directions, over indices vanishing above them. -/
theorem isCompleteSegalSpace_direction_stage_of_lt (hX : IsInjectivelyFibrant X)
    (hC : X.IsCompleteNFoldSegalSpace) {j : Fin n} (hji : j < i) (k : MultiSimplex n)
    (hk : ∀ l, j < l → k l = ⦋0⦌) : ((stage i X).direction j k).IsCompleteSegalSpace := by
  have hz : ∀ a l, i ≤ l → (directionFunctor j k).obj a l = ⦋0⦌ := fun a l hl ↦
    (directionFunctor_obj_of_ne (hji.trans_le hl).ne' _).trans (hk l (hji.trans_le hl))
  have hS := isInjectivelyFibrant_stage hX (isSegalAlong_of_isNFoldSegalSpace hX
    hC.toIsNFoldSegalSpace i)
  have hι : ∀ a, IsIso ((pinnedEndsι i X).app (op ((directionFunctor j k).obj a))) := fun a ↦
    isIso_pinnedEndsι_app fun l hl ↦ hz a l hl.le
  have hP : ((pinnedEnds i X).direction j k).IsCompleteSegalSpace :=
    (hC.isCompleteSegalSpace_direction hX j k).of_levelwise_target
      (F := Functor.whiskerLeft _ (pinnedEndsι i X))
      (fun a ↦ @IsWeakEquivalence.of_isIso _ _ _ (hι a.unop)) fun a ↦
        have := hX.kanComplex_obj (op ((directionFunctor j k).obj a.unop))
        kanComplex_of_iso (@asIso _ _ _ _ _ (hι a.unop)).symm
  exact hP.of_levelwise (F := Functor.whiskerLeft _ (toStage i X))
    (fun a ↦ isWeakEquivalence_toStage_of_zero hX (hC.isCompleteSegalSpace_direction hX i _)
      (hz a.unop)) fun _ ↦ hS.kanComplex_obj _

end MultiSimplicialSpace

end Canon
