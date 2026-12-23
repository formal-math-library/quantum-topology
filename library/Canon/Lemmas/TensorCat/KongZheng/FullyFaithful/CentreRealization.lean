/-
Realisations from bimodules of endofunctors, and back.
-/
import Canon.Lemmas.TensorCat.DoubleCentralizer.Equivalence
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.CentreComparison
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Comparison
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Intertwine

/-!
# Realisations and bimodules of endofunctors

Let `A` present `C ⊠ Dᵐᵒᵖ` and act on the copy of a bimodule category `M`, let `φ` be a
functor from `Z(C) × Z(D)` to the centre of a monoidal category `X` and `Ψ : Z(X) ⥤ Z(A)` a
braided functor that carries `φ` to the functor of `A`. A functor `Θ` from `X` to the bimodule
endofunctors of `M`, read as `F : X ⥤ (ModuleEnd k A M)ᴹᵒᵖ`, is compatible with the two functors
to the centres exactly when `F` realises `Ψ`.

* `TensorCat.FinTensorCat.Product.exists_realization`: from compatibility to a realisation;
* `TensorCat.FinTensorCat.Product.exists_compatible_iso`: and back;
* `TensorCat.FinTensorCat.Product.isEquivalence_liftedEnd`: the passage between the two sorts of
  endofunctors is an equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.OplaxLeftLinear
open scoped MonoidalLeftAction

noncomputable section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

namespace TensorCat

namespace KongZheng

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- A monoidal isomorphism after a fully faithful monoidal functor comes from one before it. -/
theorem exists_preimageIso {T T' : C ⥤ D} [T.Monoidal] [T'.Monoidal] (u : D ⥤ E) [u.Monoidal]
    [u.Full] [u.Faithful] (κ : T ⋙ u ≅ T' ⋙ u) [NatTrans.IsMonoidal κ.hom] :
    ∃ τ : T ≅ T', NatTrans.IsMonoidal τ.hom ∧ ∀ x, u.map (τ.hom.app x) = κ.hom.app x := by
  let τ : T ≅ T' := NatIso.ofComponents (fun x => u.preimageIso (κ.app x)) fun {x y} f =>
    u.map_injective (by simpa using κ.hom.naturality f)
  have h : ∀ x, u.map (τ.hom.app x) = κ.hom.app x := fun x => u.map_preimage _
  refine ⟨τ, ⟨u.map_injective ?_, fun x y => u.map_injective ?_⟩, h⟩
  · rw [u.map_comp, h, ← cancel_epi (ε u)]
    have := NatTrans.IsMonoidal.unit (τ := κ.hom)
    simpa using this
  · rw [u.map_comp, h, u.map_comp, ← cancel_epi (μ u (T.obj x) (T.obj y)), ← μ_natural_assoc, h, h]
    have := NatTrans.IsMonoidal.tensor (τ := κ.hom) x y
    simpa using this

/-- Intertwining an exchange with the image of one, in terms of the tensorators. -/
theorem intertwines_exchangeImage_right {F : C ⥤ D} [F.Monoidal] {A : D} {Y G : C}
    (a : A ⟶ F.obj Y) (t : A ⊗ F.obj G ⟶ F.obj G ⊗ A) (s : Y ⊗ G ⟶ G ⊗ Y) :
    Intertwines a (𝟙 (F.obj G)) t (exchangeImage F s) ↔
      a ▷ F.obj G ≫ μ F Y G ≫ F.map s = t ≫ F.obj G ◁ a ≫ μ F G Y := by
  unfold Intertwines exchangeImage
  rw [tensorHom_id, id_tensorHom, ← cancel_mono (μ F G Y)]
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  exact eq_comm

/-- Intertwining the image of an exchange with another, in terms of the tensorators. -/
theorem intertwines_exchangeImage_left {F : C ⥤ D} [F.Monoidal] {B : D} {Y G : C}
    (a : F.obj Y ⟶ B) (t : B ⊗ F.obj G ⟶ F.obj G ⊗ B) (s : Y ⊗ G ⟶ G ⊗ Y) :
    Intertwines a (𝟙 (F.obj G)) (exchangeImage F s) t ↔
      a ▷ F.obj G ≫ t = μ F Y G ≫ F.map s ≫ δ F G Y ≫ F.obj G ◁ a := by
  unfold Intertwines exchangeImage
  rw [tensorHom_id, id_tensorHom]
  simp only [Category.assoc]
  exact eq_comm

end KongZheng

namespace FinTensorCat.Product

attribute [local instance] FinBimodCat.pairAction

open KongZheng (centreAct centreObj Intertwines exchangeImage)
open DrinfeldCenter (halfBraiding)

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v} k}
  {A : FinTensorCat.{w, v, v + 1} k} (P : Product C.ulift D.ulift.mop A)
  {M : FinBimodCat k C D} [MonoidalLeftAction A.carrier M.ulift.carrier]
  [ActionLinear k A.carrier M.ulift.carrier]
  (l : LeftLinearOver P.functor (𝟭 M.ulift.carrier))
  [IsAlgClosed k] [IsSemisimple C.carrier] [IsSemisimple D.carrier]

omit [IsAlgClosed k] [IsSemisimple C.carrier] [IsSemisimple D.carrier] in
/-- Reading bimodule endofunctors on the copy is an equivalence. -/
instance isEquivalence_oppositeUliftEnd : (oppositeUliftEnd M).IsEquivalence :=
  inferInstanceAs M.uliftEnd.IsEquivalence

/-- The passage to bimodule endofunctors is an equivalence for a semisimple category. -/
theorem isEquivalence_liftedEnd [IsSemisimple M.carrier] : (P.liftedEnd l).IsEquivalence := by
  have : IsSemisimple M.ulift.carrier := M.isSemisimple_ulift
  have : IsSemisimple C.ulift.carrier := IsSemisimple.of_isEquivalence C.uliftUp
  have : IsSemisimple D.ulift.carrier := IsSemisimple.of_isEquivalence D.uliftUp
  have : IsSemisimple D.ulift.mop.carrier := D.ulift.isSemisimple_mop
  have : IsSemisimple A.carrier := P.isSemisimple
  have hP : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction A.carrier M.ulift.carrier) := by
    refine ⟨fun a => ⟨?_, ?_, ?_⟩, fun n => ⟨?_, ?_, ?_⟩⟩
    · exact ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) a f g⟩
    · exact ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r a f⟩
    · have : ((MonoidalLeftAction.curriedAction A.carrier M.ulift.carrier).obj a).Additive :=
        ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) a f g⟩
      have : ((MonoidalLeftAction.curriedAction A.carrier M.ulift.carrier).obj a).Linear k :=
        ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r a f⟩
      exact preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
    · exact ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g n⟩
    · exact ⟨fun {_ _} f r => ActionLinear.smul_actionHomLeft r f n⟩
    · have : ((MonoidalLeftAction.curriedAction A.carrier M.ulift.carrier).flip.obj n).Additive :=
        ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g n⟩
      have : ((MonoidalLeftAction.curriedAction A.carrier M.ulift.carrier).flip.obj n).Linear k :=
        ⟨fun {_ _} f r => ActionLinear.smul_actionHomLeft r f n⟩
      exact preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  have := l.isEquivalence_restrictModuleEnd P.isRexDense_functor hP M.ulift.isFiniteAbelian.abelian
  have : ((l.restrictModuleEnd (k := k)).mopLift).IsEquivalence := inferInstance
  exact (inferInstance :
    ((l.restrictModuleEnd (k := k)).mopLift ⋙ M.ulift.ofPairModuleEnd).IsEquivalence)

variable
  [∀ X : A.carrier, PreservesFiniteColimits (MonoidalLeftAction.actionLeft M.ulift.carrier X)]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison intertwines the half-braiding of the action with that of the bimodule. -/
theorem intertwines_actComparison (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier)
    (G : (ModuleEnd k A.carrier M.ulift.carrier)ᴹᵒᵖ) (U : M.oppositeEndCat)
    (e : (P.liftedEnd l).obj G ≅ (oppositeUliftEnd M).obj U) :
    Intertwines ((P.actComparison l).hom.app x) e.hom
      (exchangeImage (P.liftedEnd l) (halfBraiding (centreObj k (P.centreFunctor.obj x)) G).hom)
      (exchangeImage (oppositeUliftEnd M)
        (halfBraiding (M.oppositeEndCentreFunctor.obj x) U).hom) := by
  refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun n => ?_))
  have h := P.actComparison_halfBraiding l x G U e n
  change ((𝟙 _ ≫ 𝟙 _) ≫ δₗ G.unmop.toFunctor (P.functor.obj (pairOf x)) n ≫ 𝟙 _ ≫ 𝟙 _) ≫
      (P.functor.obj (pairOf x) ⊴ₗ e.hom.1.app n ≫
        (P.actComparisonApp l x).hom.1.app (((oppositeUliftEnd M).obj U).toFunctor.obj n)) =
    (G.unmop.toFunctor.map ((P.actComparisonApp l x).hom.1.app n) ≫
        e.hom.1.app ((pairEnd M x).toFunctor.obj n)) ≫
      𝟙 _ ≫ ((FinBimodCat.oppositeEndCat.toHom M).map
        (halfBraiding (M.oppositeEndCentreFunctor.obj x) U).hom).1.app n.down ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  exact (congrArg (δₗ G.unmop.toFunctor (P.functor.obj (pairOf x)) n ≫ ·)
    ((P.actComparisonApp l x).hom.1.naturality (e.hom.1.app n))).trans h

variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalCategory X]
  [MonoidalPreadditive X] [MonoidalLinear k X]
  {φ : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤ DrinfeldCenter X} [φ.Monoidal]
  {Ψ : DrinfeldCenter X ⥤ DrinfeldCenter A.carrier} [Ψ.Braided]
  (e : φ ⋙ Ψ ≅ P.centreFunctor)
  (F : X ⥤ (ModuleEnd k A.carrier M.ulift.carrier)ᴹᵒᵖ) [F.Monoidal]
  (Θ : X ⥤ M.oppositeEndCat) [Θ.Monoidal]
  (ι : F ⋙ P.liftedEnd l ≅ Θ ⋙ oppositeUliftEnd M)

omit [Preadditive X] [Linear k X] [MonoidalPreadditive X] [MonoidalLinear k X] [φ.Monoidal]
  [Ψ.Braided] in
/-- **The two compatibilities with half-braidings are equivalent.** -/
theorem intertwines_iff [IsSemisimple M.carrier] [NatTrans.IsMonoidal ι.hom]
    (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) (d : X)
    (a : (centreAct k A.carrier M.ulift.carrier).obj (Ψ.obj (φ.obj x)) ≅
      F.obj ((DrinfeldCenter.forget X).obj (φ.obj x)))
    (τ : Θ.obj ((DrinfeldCenter.forget X).obj (φ.obj x)) ≅
      (DrinfeldCenter.forget M.oppositeEndCat).obj (M.oppositeEndCentreFunctor.obj x))
    (h : (P.liftedEnd l).map a.hom ≫ ι.hom.app _ ≫ (oppositeUliftEnd M).map τ.hom =
      (P.liftedEnd l).map ((centreAct k A.carrier M.ulift.carrier).map (e.hom.app x)) ≫
        (P.actComparison l).hom.app x) :
    Intertwines a.hom (𝟙 (F.obj d)) (halfBraiding (centreObj k (Ψ.obj (φ.obj x))) (F.obj d)).hom
        (exchangeImage F (halfBraiding (φ.obj x) d).hom) ↔
      Intertwines τ.hom (𝟙 (Θ.obj d)) (exchangeImage Θ (halfBraiding (φ.obj x) d).hom)
        (halfBraiding (M.oppositeEndCentreFunctor.obj x) (Θ.obj d)).hom := by
  let E := P.liftedEnd l
  let U := oppositeUliftEnd M
  have := P.isEquivalence_liftedEnd l
  let s := (halfBraiding (φ.obj x) d).hom
  have hι : Intertwines (ι.hom.app ((DrinfeldCenter.forget X).obj (φ.obj x))) (ι.hom.app d)
      (exchangeImage E (exchangeImage F s)) (exchangeImage U (exchangeImage Θ s)) := by
    rw [← KongZheng.exchangeImage_comp, ← KongZheng.exchangeImage_comp]
    exact KongZheng.intertwines_natTrans ι.hom s
  have he : Intertwines ((centreAct k A.carrier M.ulift.carrier).map (e.hom.app x)) (𝟙 (F.obj d))
      (halfBraiding (centreObj k (Ψ.obj (φ.obj x))) (F.obj d)).hom
      (halfBraiding (centreObj k (P.centreFunctor.obj x)) (F.obj d)).hom := by
    unfold Intertwines
    rw [tensorHom_id, id_tensorHom]
    exact (((DoubleCentralizer.centerFunctor k A.carrier M.ulift.carrier).map
      (e.hom.app x)).comm (F.obj d)).symm
  have hc := (he.image E).comp (P.intertwines_actComparison l x (F.obj d) (Θ.obj d) (ι.app d))
  rw [← h, E.map_id, Category.id_comp] at hc
  change Intertwines (E.map a.hom ≫ ι.hom.app _ ≫ U.map τ.hom) (ι.hom.app d) _ _ at hc
  constructor
  · intro ha
    have ha' := (ha.image E).comp hι
    rw [E.map_id, Category.id_comp] at ha'
    refine KongZheng.Intertwines.of_image U ?_
    rw [U.map_id]
    refine KongZheng.Intertwines.of_comp_left
      (f := E.map a.hom ≫ ι.hom.app _) (g := ι.hom.app d) ?_ ha'
    rw [Category.assoc]
    erw [Category.comp_id]
    exact hc
  · intro hτ
    have hτ' := hι.comp (hτ.image U)
    rw [U.map_id] at hτ'
    erw [Category.comp_id] at hτ'
    refine KongZheng.Intertwines.of_image E ?_
    rw [E.map_id]
    refine KongZheng.Intertwines.of_comp_right
      (f' := ι.hom.app _ ≫ U.map τ.hom) (g' := ι.hom.app d) ?_ hτ'
    rw [Category.id_comp]
    exact hc

omit [IsAlgClosed k] [IsSemisimple C.carrier] [IsSemisimple D.carrier] in
/-- The action of the centre is additive. -/
theorem additive_centreAct : (centreAct k A.carrier M.ulift.carrier).Additive :=
  ⟨fun {_ _ f g} => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n =>
    ActionLinear.add_actionHomLeft (k := k) ((DrinfeldCenter.forget A.carrier).map f)
      ((DrinfeldCenter.forget A.carrier).map g) n)⟩

/-- **From compatibility to a realisation.** -/
theorem exists_realization [IsSemisimple M.carrier] [NatTrans.IsMonoidal e.hom]
    [NatTrans.IsMonoidal ι.hom] [F.Additive] [Ψ.Additive] (hφ : IsDeligneProduct k φ)
    (τ : φ ⋙ DrinfeldCenter.forget X ⋙ Θ ≅
      M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat)
    [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ x (d : X), τ.hom.app x ▷ Θ.obj d ≫
        (halfBraiding (M.oppositeEndCentreFunctor.obj x) (Θ.obj d)).hom =
      μ Θ ((DrinfeldCenter.forget X).obj (φ.obj x)) d ≫
        Θ.map (halfBraiding (φ.obj x) d).hom ≫
          δ Θ d ((DrinfeldCenter.forget X).obj (φ.obj x)) ≫ Θ.obj d ◁ τ.hom.app x) :
    Nonempty (KongZheng.Realization k Ψ F) := by
  let T := centreAct k A.carrier M.ulift.carrier
  let E := P.liftedEnd l
  let o := DrinfeldCenter.forget X
  have := P.isEquivalence_liftedEnd l
  have := P.isMonoidal_actComparison l
  let κ : (φ ⋙ Ψ ⋙ T) ⋙ E ≅ (φ ⋙ o ⋙ F) ⋙ E :=
    Functor.isoWhiskerRight ((Functor.associator φ Ψ T).symm ≪≫ Functor.isoWhiskerRight e T) E ≪≫
      Functor.associator _ _ _ ≪≫ P.actComparison l ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight τ.symm (oppositeUliftEnd M) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft φ (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft o ι.symm ≪≫
        (Functor.associator _ _ _).symm) ≪≫ (Functor.associator _ _ _).symm
  have : NatTrans.IsMonoidal κ.hom := by
    dsimp only [κ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv,
      Functor.isoWhiskerLeft_inv]
    set_option synthInstance.maxSize 1024 in infer_instance
  obtain ⟨a, ha, hκ⟩ := KongZheng.exists_preimageIso E κ
  have := additive_centreAct (k := k) (A := A) (M := M)
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k A.carrier M.ulift.carrier
  obtain ⟨ψ, hψ, hψa⟩ := hφ.exists_monoidal_iso (G := Ψ ⋙ T) (G' := o ⋙ F) a
  refine ⟨⟨ψ, hψ, fun Y d => ?_⟩⟩
  let θ : (Ψ ⋙ T) ⋙ tensorRight (F.obj d) ⟶ (o ⋙ tensorLeft d) ⋙ F :=
    { app := fun Y => ψ.hom.app Y ▷ F.obj d ≫ μ F (o.obj Y) d ≫ F.map (halfBraiding Y d).hom
      naturality := fun Y Y' f => by
        dsimp
        erw [← MonoidalCategory.comp_whiskerRight_assoc]
        erw [ψ.hom.naturality f]
        rw [MonoidalCategory.comp_whiskerRight_assoc]
        erw [μ_natural_left_assoc]
        simp only [Category.assoc, ← F.map_comp]
        erw [DrinfeldCenter.halfBraiding_comm f d] }
  let θ' : (Ψ ⋙ T) ⋙ tensorRight (F.obj d) ⟶ (o ⋙ tensorLeft d) ⋙ F :=
    { app := fun Y => (halfBraiding (centreObj k (Ψ.obj Y)) (F.obj d)).hom ≫
        F.obj d ◁ ψ.hom.app Y ≫ μ F d (o.obj Y)
      naturality := fun Y Y' f => by
        dsimp
        erw [reassoc_of% (((DoubleCentralizer.centerFunctor k A.carrier M.ulift.carrier).map
          (Ψ.map f)).comm (F.obj d))]
        erw [← MonoidalCategory.whiskerLeft_comp_assoc, ψ.hom.naturality f]
        erw [MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc]
        erw [μ_natural_right]
        rfl }
  refine congrArg (fun t => t.app Y) (hφ.app_ext _ _ (θ := θ) (θ' := θ') fun x => ?_)
  change ψ.hom.app (φ.obj x) ▷ F.obj d ≫ _ = _ ≫ F.obj d ◁ ψ.hom.app (φ.obj x) ≫ _
  rw [hψa x]
  refine (KongZheng.intertwines_exchangeImage_right _ _ _).1
    ((P.intertwines_iff l e F Θ ι x d (a.app x) (τ.app x) ?_).2
      ((KongZheng.intertwines_exchangeImage_left _ _ _).2 (hτ x d)))
  change E.map (a.hom.app x) ≫ _ = _
  rw [hκ x]
  simp [κ, E, T, o]

omit [Preadditive X] [Linear k X] [MonoidalPreadditive X] [MonoidalLinear k X] in
/-- **From a realisation to compatibility.** -/
theorem exists_compatible_iso [IsSemisimple M.carrier] [NatTrans.IsMonoidal e.hom]
    [NatTrans.IsMonoidal ι.hom] (θ : KongZheng.Realization k Ψ F) :
    ∃ (τ : φ ⋙ DrinfeldCenter.forget X ⋙ Θ ≅
        M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat)
      (_ : NatTrans.IsMonoidal τ.hom), ∀ x (d : X), τ.hom.app x ▷ Θ.obj d ≫
        (halfBraiding (M.oppositeEndCentreFunctor.obj x) (Θ.obj d)).hom =
      μ Θ ((DrinfeldCenter.forget X).obj (φ.obj x)) d ≫
        Θ.map (halfBraiding (φ.obj x) d).hom ≫
          δ Θ d ((DrinfeldCenter.forget X).obj (φ.obj x)) ≫ Θ.obj d ◁ τ.hom.app x := by
  let T := centreAct k A.carrier M.ulift.carrier
  let E := P.liftedEnd l
  let o := DrinfeldCenter.forget X
  have := P.isMonoidal_actComparison l
  have := θ.isMonoidal
  let κ : (φ ⋙ o ⋙ Θ) ⋙ oppositeUliftEnd M ≅
      (M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat) ⋙ oppositeUliftEnd M :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft φ (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft o ι.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ.iso.symm E) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((Functor.associator φ Ψ T).symm ≪≫ Functor.isoWhiskerRight e T) E ≪≫
      Functor.associator _ _ _ ≪≫ P.actComparison l ≪≫ (Functor.associator _ _ _).symm
  have : NatTrans.IsMonoidal κ.hom := by
    dsimp only [κ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv,
      Functor.isoWhiskerLeft_inv]
    set_option synthInstance.maxSize 1024 in infer_instance
  obtain ⟨τ, hm, hκ⟩ := KongZheng.exists_preimageIso (oppositeUliftEnd M) κ
  refine ⟨τ, hm, fun x d => (KongZheng.intertwines_exchangeImage_left _ _ _).1
    ((P.intertwines_iff l e F Θ ι x d (θ.iso.app (φ.obj x)) (τ.app x) ?_).1
      ((KongZheng.intertwines_exchangeImage_right _ _ _).2 (θ.comp_halfBraiding (φ.obj x) d)))⟩
  change _ ≫ _ ≫ (oppositeUliftEnd M).map (τ.hom.app x) = _
  rw [hκ x]
  simp [κ, E, T, o]

end FinTensorCat.Product

end TensorCat
