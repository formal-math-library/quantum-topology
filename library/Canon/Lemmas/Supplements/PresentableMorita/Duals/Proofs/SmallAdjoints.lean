/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare
import Canon.Lemmas.InfinityCat.PrLExchange.AtomicAdjoints
import Canon.Lemmas.InfinityCat.PrLExchange.FoldUniversal
import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.PointArrow
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.TensorAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafMembers
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.TensorColimits

/-!
# Objects of small infinity-categories have right adjoints that preserve colimits

An object of a small infinity-category is an operation without inputs.  In presentable
infinity-categories it gives a functor from the unit, whose right adjoint preserves small colimits.

## Main results

* `Supplements.PrLModel.exists_adjunction_of_small`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.PrLTensor

noncomputable section

namespace Supplements

attribute [local instance] TwoCells.homCategoryQCat

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)

/-- The presheaves on a family of small infinity-categories, with their natural map. -/
theorem ι₁_yoneda_product : ι₁ ≫ F.yoneda ≫ CatInftyTimes.product =
    SSet.uliftFunctor.{2, 1}.map F.functor ≫ S.categories := by
  rw [← Category.assoc, F.ι₁_yoneda]
  simp only [Category.assoc, PrLModel.categories]

/-- The map from a small infinity-category to its presheaves. -/
def presheafMap (x : CatInftyTimes.{0} _⦋0⦌) :=
  CatInfty.functor (MapEdge.component (F.yoneda ≫ CatInftyTimes.product) rfl
    (ι₁_yoneda_product F) ⟨x⟩)

/-- The map to presheaves is a free cocompletion. -/
theorem isFreeCocompletion_presheafMap {x : CatInftyTimes.{0} _⦋0⦌}
    (hx : CatInftyTimes.proj.app _ x = NFin.pt 1) :
    IsFreeCocompletion.{0} (presheafMap F x).hom := by
  have key (g : SSet.uliftFunctor.{2, 1}.obj CatInftyTimes.{0} ⟶ CatInfty.{1})
      (h : ι₁ ≫ F.yoneda ≫ CatInftyTimes.product = g) : IsFreeCocompletion.{0}
        (CatInfty.functor (MapEdge.component (F.yoneda ≫ CatInftyTimes.product) rfl h
          ⟨x⟩)).hom := by
    subst h
    exact F.isFreeCocompletion_yonedaMember x hx
  exact key _ _

/-- The map to presheaves is natural. -/
theorem areNaturallyEquivalent_presheafMap {x y : CatInftyTimes.{0} _⦋0⦌} (w : Edge x y) :
    AreNaturallyEquivalent ((CatInfty.functor (w.ulift.map
      (ι₀ ≫ F.yoneda ≫ CatInftyTimes.product))).hom ≫ (presheafMap F y).hom)
        ((presheafMap F x).hom ≫
          (CatInfty.functor ((w.map F.functor).ulift.map S.categories)).hom) := by
  obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_of_homotopy (F.yoneda ≫ CatInftyTimes.product) rfl
    (ι₁_yoneda_product F) w.ulift
  have := (CatInfty.obj ((SSet.uliftFunctor.{2, 1}.map F.functor ≫ S.categories).app _
    ⟨y⟩)).property
  exact (CatTransfer.areNaturallyEquivalent_functor_compStruct s).symm.trans
    (CatTransfer.areNaturallyEquivalent_functor_compStruct t)

/-- The product of the empty family is a point. -/
theorem nonempty_unique_categories {x : S.V _⦋0⦌} (hx : S.proj.app _ x = NFin.pt 0)
    (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((CatInfty.obj (S.categories.app _ ⟨x⟩)).obj.obj n)) := by
  have h : S.toPrL.app _ ⟨x⟩ = CoherentNerve.vertexOf PresentableFamily.empty := by
    refine PrLTensor.eq_vertexOf_empty ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app S.comp_proj _) ⟨x⟩).trans ?_
    exact (congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) hx).trans (ComposableArrows.ext₀ rfl)
  have e : S.categories.app _ ⟨x⟩ = (PrLTensor.inclusion ≫ CatInftyTimes.product).app _
      (CoherentNerve.vertexOf PresentableFamily.empty) :=
    congrArg (fun z => (PrLTensor.inclusion ≫ CatInftyTimes.product).app _ z) h
  rw [e]
  exact ⟨⟨⟨fun i : Fin 0 => i.elim0⟩, fun _ => funext fun i : Fin 0 => i.elim0⟩⟩

/-- The infinity-categories of a small family, in the next universe, are small. -/
theorem small_domain (y : CatInftyTimes.{0} _⦋0⦌) (n : SimplexCategoryᵒᵖ) : Small.{0}
    ((CatInfty.obj ((ι₀ ≫ F.yoneda ≫ CatInftyTimes.product).app _ ⟨y⟩)).obj.obj n) := by
  obtain ⟨Y, rfl⟩ := CoherentNerve.exists_eq_vertexOf y
  rw [← Category.assoc, F.ι₀_yoneda]
  exact inferInstanceAs (Small.{0} (∀ i : Fin Y.card, ULift.{1} ((Y.member i).obj n)))

/-- The product of the empty family has an object. -/
theorem nonempty_domain {x : CatInftyTimes.{0} _⦋0⦌} (hx : CatInftyTimes.proj.app _ x = NFin.pt 0) :
    Nonempty ((CatInfty.obj ((ι₀ ≫ F.yoneda ≫ CatInftyTimes.product).app _ ⟨x⟩)).obj _⦋0⦌) := by
  obtain ⟨⟨n, X⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  obtain rfl : n = 0 := congrArg (fun v => (nerveEquiv v).card) hx
  rw [← Category.assoc, F.ι₀_yoneda]
  exact ⟨fun i : Fin 0 => i.elim0⟩

/-- All functors out of the product of the empty family preserve colimits in each variable. -/
theorem isMulti_of_empty {x : S.V _⦋0⦌} (hx : S.proj.app _ x = NFin.pt 0) {E : SSet.QCat.{1}}
    (H : CatInfty.obj (S.categories.app _ ⟨x⟩) ⟶ E) : IsMulti (S.toPrL.app _ ⟨x⟩) E H := by
  have h : S.toPrL.app _ ⟨x⟩ = CoherentNerve.vertexOf PresentableFamily.empty :=
    PrLTensor.eq_vertexOf_empty (PrLModel.proj_toPrL_app hx)
  have key (z : PrLTensor.{0, 1} _⦋0⦌) (hz : z = CoherentNerve.vertexOf PresentableFamily.empty)
      (H : CatInfty.obj (toCatInfty.app _ z) ⟶ E) : IsMulti z E H := by
    subst hz
    exact fun i => Fin.elim0 i
  exact key _ h H

/-- **An object of a small infinity-category** is an operation without inputs.  Its functor out of
the unit has a right adjoint that preserves small colimits. -/
theorem PrLModel.exists_adjunction_of_small {x y : CatInftyTimes.{0} _⦋0⦌} (w : Edge x y)
    (hx : CatInftyTimes.proj.app _ x = NFin.pt 0) (hy : CatInftyTimes.proj.app _ y = NFin.pt 1)
    {v : S.V _⦋0⦌} (u : Edge (F.functor.app _ x) v) (hu : IsCoCartesianEdge S.proj u.edge)
    (hup : S.proj.app _ u.edge = (NFin.fold 0).edge) (ε : Edge v (F.functor.app _ y))
    (hε : S.proj.app _ ε.edge = NFin.{1}.σ 0 (NFin.pt 1))
    (s : Edge.CompStruct u ε (w.map F.functor)) :
    ∃ G, Nonempty (Bicategory.Adjunction (S.functorOf ε) G) ∧
      SSet.PreservesSmallColimits.{0} G.hom := by
  have hFx : S.proj.app _ (F.functor.app _ x) = NFin.pt 0 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app F.functor_proj _) x).trans hx
  have hFy : S.proj.app _ (F.functor.app _ y) = NFin.pt 1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app F.functor_proj _) y).trans hy
  have hv : S.proj.app _ v = NFin.pt 1 := by
    rw [← u.tgt_eq, δ_naturality_apply, hup]
    exact (NFin.fold 0).tgt_eq
  have small {a : S.V _⦋0⦌} (ha : S.proj.app _ a = NFin.pt 1) :
      HasSmall.{0} (CatInfty.obj (S.categories.app _ ⟨a⟩)) := fun K hK =>
    have := (CatInfty.obj (S.categories.app _ ⟨a⟩)).property
    hasColimitsOfShape_of_isCocomplete (PrLModel.isPresentable ha).1 hK
  -- the point
  have hΔ : Quasicategory (Δ[0] : SSet.{1}) :=
    SSet.ChainColimit.quasicategory_stdSimplex 0
  let Z : SSet.QCat.{1} := ⟨(Δ[0] : SSet.{1}), hΔ⟩
  let W := CatInfty.obj (S.categories.app _ ⟨F.functor.app _ x⟩)
  let W₀ (n : SimplexCategoryᵒᵖ) : Unique (W.obj.obj n) := (nonempty_unique_categories hFx n).some
  have hom_ext {A : SSet.{1}} (f g : A ⟶ W.obj) : f = g := by
    ext n a
    exact Subsingleton.elim (h := (W₀ n).instSubsingleton) _ _
  let k : Z ⟶ W := ObjectProperty.homMk (SSet.const (W₀ _).default)
  let l : W ⟶ Z := ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from _)
  have hP := (isUniversalFor_of_fold (u.ulift.map S.toPrL) (S.isCoCartesianEdge_toPrL hu)
    ((S.proj_toPrL u).trans ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) hup).trans
      (PrLTensor.ofULift_fold 0)))).precomp (W' := Z) (k := k) (l := l)
      (eqToIso (ObjectProperty.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)))
      (eqToIso (ObjectProperty.hom_ext _ (hom_ext _ _)))
  have hP' : IsUniversalFor.{0} (fun _ _ => True) (k ≫ S.functorOf u) :=
    ⟨fun {_} hE {_} _ => hP.exists_extension hE (isMulti_of_empty hFx _), hP.bijective⟩
  -- the object of the small infinity-category
  let A := ι₀ ≫ F.yoneda ≫ CatInftyTimes.product
  have hQ := (CatInfty.obj (A.app _ ⟨y⟩)).property
  have hs := small_domain F y
  obtain ⟨a₀⟩ := nonempty_domain F hx
  let c := (CatInfty.functor (w.ulift.map A)).hom.app _ a₀
  have hQy := (CatInfty.obj (S.categories.app _ ⟨F.functor.app _ y⟩)).property
  have := (CatInfty.obj ((SSet.uliftFunctor.{2, 1}.map F.functor ≫ S.categories).app _
    ⟨y⟩)).property
  have hc : AreNaturallyEquivalent ((k ≫ S.functorOf u) ≫ S.functorOf ε).hom
      (SSet.const ((presheafMap F y).hom.app _ c)) := by
    have h₁ := (areNaturallyEquivalent_presheafMap F w).comp_left (SSet.const a₀ : Δ[0] ⟶ _)
    have h₂ := (CatTransfer.areNaturallyEquivalent_functor_compStruct
      (s.ulift.map S.categories)).comp_left k.hom
    have e : SSet.const a₀ ≫ (presheafMap F x).hom = k.hom := hom_ext _ _
    have e₁ : SSet.const a₀ ≫ (CatInfty.functor (w.ulift.map A)).hom ≫ (presheafMap F y).hom =
        SSet.const (X := Δ[0]) ((presheafMap F y).hom.app _ c) := SSet.const_comp _ _
    have e₂ := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (CatInfty.functor ((w.map F.functor).ulift.map S.categories)).hom) e)
    exact (((congrArg₂ AreNaturallyEquivalent e₁ e₂).mp h₁).trans h₂).symm
  obtain ⟨G, ⟨hG⟩, hG'⟩ := exists_adjunction_of_isFreeCocompletion (small hFy) (small hv)
    (isFreeCocompletion_presheafMap F hy) c hP' (PrLModel.preservesSmallColimits_functorOf hε) hc
  exact ⟨G, (Adjunction.nonempty_iff_bicategory _ _).1 ⟨hG⟩, hG'⟩

end Supplements

end
