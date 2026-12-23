/-
The two products of finite semisimple linear categories.
-/
import Canon.Lemmas.DeligneMonoidal.BoxDense
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Cells
import Canon.TensorCat.DeligneIdempotent.Sanity

/-!
# The Deligne product of finite semisimple categories is their completed tensor product

A finite semisimple linear category is Cauchy complete.  The product that a Deligne structure on
the finite semisimple categories gives to two of them is equivalent, by pure tensors, to the
product that a completed structure on the Cauchy complete categories gives to them, and the two
products agree on functors and in their braidings.

* `SharedLemmasB.cauchyObj`, `SharedLemmasB.cauchyHom`: finite semisimple categories and their
  functors as Cauchy complete categories and their functors.
* `SharedLemmasB.exists_completedProduct_comparison`: the comparison of the two products.
-/

universe u

open CategoryTheory CategoryTheory.Limits Bicategory TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace SharedLemmasB

open HandleCalculus.CompletedTensor

variable {k : Type u} [Field k]

/-- A finite semisimple linear category as a Cauchy complete linear category. -/
def cauchyObj (C : FinSemisimpleLinCat.{u, u, u + 1} k) : TwoVect.{u, u, u + 1} k :=
  have : HasFiniteBiproducts C.carrier := inferInstance
  have : IsIdempotentComplete C.carrier := inferInstance
  ⟨{ carrier := C.carrier, isCauchyComplete := { } }⟩

/-- A functor between finite semisimple linear categories as a 1-cell between the Cauchy complete
ones. -/
def cauchyHom {C D : FinSemisimpleLinCat.{u, u, u + 1} k} (F : C ⟶ D) :
    cauchyObj C ⟶ cauchyObj D :=
  @homMk _ _ (cauchyObj C) (cauchyObj D) F.functor F.additive F.linear

/-- The 1-cells between two finite semisimple categories are those between them as Cauchy complete
categories. -/
theorem bijective_cauchyHom (C D : FinSemisimpleLinCat.{u, u, u + 1} k) :
    Function.Bijective (cauchyHom : (C ⟶ D) → (cauchyObj C ⟶ cauchyObj D)) := by
  refine ⟨fun F G h => ?_, fun F => ?_⟩
  · have e : F.functor = G.functor := congrArg linFunctor h
    cases F; cases G; cases e; rfl
  · exact ⟨@FinSemisimpleLinCat.Hom.mk _ _ C D (linFunctor F) (linFunctor_additive F)
      (linFunctor_linear F), rfl⟩

variable (V : FinSemisimpleLinCat.DeligneSymMonBicat.{u, u, u + 1} k) (W : CompletedSymMonBicat k)

/-- The two products of finite semisimple categories agree: there are equivalences between them
which carry pure tensors to pure tensors and commute, up to isomorphism, with the products of
functors and with the braidings. -/
theorem exists_completedProduct_comparison :
    ∃ e : ∀ C D : FinSemisimpleLinCat.{u, u, u + 1} k,
        cauchyObj (V.monoidal.tensorObj C D) ⟶
          W.monoidal.tensorObj (cauchyObj C) (cauchyObj D),
      (∀ C D, (linFunctor (e C D)).IsEquivalence) ∧
      (∀ C D, Nonempty (V.box.box C D ⋙ linFunctor (e C D) ≅
        W.box.box (cauchyObj C) (cauchyObj D))) ∧
      (∀ (C C' D D' : FinSemisimpleLinCat.{u, u, u + 1} k) (f : C ⟶ C') (g : D ⟶ D'),
        Nonempty (cauchyHom (V.monoidal.tensorHom f g) ≫ e C' D' ≅
          e C D ≫ W.monoidal.tensorHom (cauchyHom f) (cauchyHom g))) ∧
      ∀ C D, Nonempty (cauchyHom (V.symmetric.braiding.bApp C D) ≫ e D C ≅
        e C D ≫ W.symmetric.braiding.bApp (cauchyObj C) (cauchyObj D)) := by
  choose F hFa hFl hF using fun C D : FinSemisimpleLinCat.{u, u, u + 1} k =>
    (V.box.isDeligneProduct C D).exists_equivalence
      (W.box.isCompletedProduct (cauchyObj C) (cauchyObj D))
  let e : ∀ C D : FinSemisimpleLinCat.{u, u, u + 1} k, cauchyObj (V.monoidal.tensorObj C D) ⟶
      W.monoidal.tensorObj (cauchyObj C) (cauchyObj D) := fun C D =>
    @homMk _ _ (cauchyObj (V.monoidal.tensorObj C D)) _ (F C D).functor (hFa C D) (hFl C D)
  let c : ∀ C D, V.box.box C D ⋙ linFunctor (e C D) ≅ W.box.box (cauchyObj C) (cauchyObj D) :=
    fun C D => (hF C D).some
  have hd : ∀ C D : FinSemisimpleLinCat.{u, u, u + 1} k, IsLinearDense k
      (show C.carrier × D.carrier ⥤ Ob (cauchyObj (V.monoidal.tensorObj C D)) from
        V.box.box C D) := fun C D => (V.box.isDeligneProduct C D).isLinearDense
  refine ⟨e, fun C D => inferInstanceAs (F C D).functor.IsEquivalence, fun C D => ⟨c C D⟩,
    fun C C' D D' f g => ?_, fun C D => ?_⟩
  · exact ⟨homIsoMk ((hd C D).liftIso
      (F := linFunctor (cauchyHom (V.monoidal.tensorHom f g) ≫ e C' D'))
      (G := linFunctor (e C D ≫ W.monoidal.tensorHom (cauchyHom f) (cauchyHom g)))
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (V.box.boxMap f g) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (c C' D') ≪≫
        (W.box.boxMap (cauchyHom f) (cauchyHom g)).symm ≪≫
        Functor.isoWhiskerRight (c C D).symm _ ≪≫ Functor.associator _ _ _))⟩
  · exact ⟨homIsoMk ((hd C D).liftIso
      (F := linFunctor (cauchyHom (V.symmetric.braiding.bApp C D) ≫ e D C))
      (G := linFunctor (e C D ≫ W.symmetric.braiding.bApp (cauchyObj C) (cauchyObj D)))
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (NatIso.ofComponents (fun p : C.carrier × D.carrier =>
          V.braidPure p.1 p.2) (fun f => V.braidPure_natural f.1 f.2) :
            V.box.box C D ⋙ (V.symmetric.braiding.bApp C D).functor ≅
              CategoryTheory.Prod.swap C.carrier D.carrier ⋙ V.box.box D C) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (c D C) ≪≫
        (NatIso.ofComponents (fun p : Ob (cauchyObj C) × Ob (cauchyObj D) =>
          W.braidPure p.1 p.2) (fun f => W.braidPure_natural f.1 f.2) :
            W.box.box (cauchyObj C) (cauchyObj D) ⋙
                linFunctor (W.symmetric.braiding.bApp (cauchyObj C) (cauchyObj D)) ≅
              CategoryTheory.Prod.swap (Ob (cauchyObj C)) (Ob (cauchyObj D)) ⋙
                W.box.box (cauchyObj D) (cauchyObj C)).symm ≪≫
        Functor.isoWhiskerRight (c C D).symm _ ≪≫ Functor.associator _ _ _))⟩

end SharedLemmasB
