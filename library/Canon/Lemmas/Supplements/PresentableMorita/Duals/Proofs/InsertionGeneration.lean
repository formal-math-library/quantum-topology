import Canon.Lemmas.InfinityCat.CechNerveEquivalence
import Canon.Lemmas.InfinityCat.PrLExchange.FoldGeneration
import Canon.Lemmas.InfinityCat.Proofs.MapsOverFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.TensorAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.GeneratedPresheaves

/-!
# Tensoring with the objects of a small infinity-category

Let `D` be the tensor product of the presheaves on a small infinity-category `M` and a presentable
infinity-category `L`.  The functors `L ⟶ D` that tensor with the objects of `M` have values that
generate `D`.

## Main results

* `Supplements.PrLModel.mem_smallColimitClosure_of_insertions`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.Generation HigherCat
open SSet (Edge)

noncomputable section

namespace InfinityCat

/-- Properties that are closed under equivalence pass to objects with equivalent values. -/
theorem IsEquivalence.mem_of_app {A B : SSet.{1}} {E : A ⟶ B} (hE : IsEquivalence E)
    {P : Set (A _⦋0⦌)} (hP : IsReplete A P) {a b : A _⦋0⦌} (e : Edge (E.app _ a) (E.app _ b))
    (he : IsInvertibleEdge e) (ha : a ∈ P) : b ∈ P := by
  obtain ⟨hA, hB, F, h₁, h₂⟩ := hE
  obtain ⟨u, hu⟩ := h₁.exists_edge a
  obtain ⟨v, hv⟩ := h₁.symm.exists_edge b
  exact hP v hv (hP (e.map F) (he.map F) (hP u hu ha))

end InfinityCat

namespace Supplements.PrLModel

attribute [local instance] TwoCells.homCategoryQCat

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL) {m : CatInftyTimes.{0} _⦋0⦌}
  (hm : CatInftyTimes.proj.app _ m = NFin.pt 1) {x L D : S.V _⦋0⦌}
  {r₀ : Edge x (F.functor.app _ m)} {r₁ : Edge x L} {G : Edge x D}
  (hr₀ : S.proj.app _ r₀.edge = (NFin.rho 2 0).edge ∧ IsCoCartesianEdge S.proj r₀.edge)
  (hr₁ : S.proj.app _ r₁.edge = (NFin.rho 2 1).edge ∧ IsCoCartesianEdge S.proj r₁.edge)
  (hG : S.proj.app _ G.edge = (NFin.fold 2).edge ∧ IsCoCartesianEdge S.proj G.edge)

include hm hr₀ hr₁ hG

/-- The tensor products of small objects with others generate. -/
theorem mem_smallColimitClosure_of_pair {U : Set ((CatInfty.obj (S.categories.app _ ⟨D⟩)).obj _⦋0⦌)}
    (h : ∀ b (c : (CatInfty.obj (S.categories.app _ ⟨x⟩)).obj _⦋0⦌),
      (∃ e : Edge ((presheafMap F m).hom.app _ b) ((S.functorOf r₀).hom.app _ c),
        IsInvertibleEdge e) → (S.functorOf G).hom.app _ c ∈ smallColimitClosure.{0} _ U) (t) :
    t ∈ smallColimitClosure.{0} _ U := by
  have hq (y : CatInfty.{1} _⦋0⦌) : SSet.Quasicategory (CatInfty.obj y).obj :=
    (CatInfty.obj y).property
  have hD : S.proj.app _ D = NFin.pt 1 := (G.map S.proj).tgt_eq.symm.trans
    ((congrArg (NFin.{1}.δ 0) hG.1).trans (NFin.fold 2).tgt_eq)
  have hM : S.proj.app _ (F.functor.app _ m) = NFin.pt 1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app F.functor_proj _) m).trans hm
  have up {k : Fin 2} {z : S.V _⦋0⦌} {e : Edge x z}
      (h : S.proj.app _ e.edge = (NFin.rho 2 k).edge ∧ IsCoCartesianEdge S.proj e.edge) :
      PrLTensor.proj.app _ (e.ulift.map S.toPrL).edge = (NFin.rho 2 k).edge ∧
        IsCoCartesianEdge PrLTensor.proj (e.ulift.map S.toPrL).edge :=
    ⟨(S.proj_toPrL e).trans ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) h.1).trans
      (PrLTensor.ofULift_rho 2 k)), S.isCoCartesianEdge_toPrL h.2⟩
  let z : Fin 2 → S.V _⦋0⦌ := fun j => match j with
    | 0 => F.functor.app _ m
    | 1 => L
  let r : ∀ j, Edge x (z j) := fun j => match j with
    | 0 => r₀
    | 1 => r₁
  have hr (j : Fin 2) : S.proj.app _ (r j).edge = (NFin.rho 2 j).edge ∧
      IsCoCartesianEdge S.proj (r j).edge := match j with
    | 0 => hr₀
    | 1 => hr₁
  let R : ∀ j, Set ((CatInfty.obj (S.categories.app _ ⟨z j⟩)).obj _⦋0⦌) := fun j => match j with
    | 0 => {c | ∃ b, ∃ e : Edge ((presheafMap F m).hom.app _ b) c, IsInvertibleEdge e}
    | 1 => Set.univ
  have hRr (j : Fin 2) : IsReplete _ (R j) := match j with
    | 0 => fun e he ⟨b, e', he'⟩ => ⟨b, exists_isInvertibleEdge_composite he' he⟩
    | 1 => fun _ _ _ => trivial
  have hR (j : Fin 2) (hj : j ≠ 1) (c) : c ∈ smallColimitClosure.{0} _ (R j) := match j with
    | 0 => by
      refine forall_smallColimitClosure (fun c hc => subset_smallColimitClosure ?_)
        isReplete_smallColimitClosure isClosedUnderSmallColimits_smallColimitClosure
        ((isFreeCocompletion_presheafMap F hm).mem_smallColimitClosure (isPresentable hM).1 c)
      obtain ⟨b, rfl⟩ := hc
      exact ⟨b, Edge.id _, isInvertibleEdge_id _⟩
    | 1 => (hj rfl).elim
  refine PrLTensor.mem_smallColimitClosure_of_fold (G.ulift.map S.toPrL)
    (S.isCoCartesianEdge_toPrL hG.2) (n := 2) ((S.proj_toPrL G).trans ((congrArg (fun a =>
      NFin.ofULift.app _ ⟨a⟩) hG.1).trans (PrLTensor.ofULift_fold 2)))
    (fun K hK => hasColimitsOfShape_of_isCocomplete (isPresentable hD).1 hK)
    (r := fun j => (r j).ulift.map S.toPrL) (fun j => up (hr j)) 1 (R := R) hRr hR
    (fun c hc => ?_) t
  obtain ⟨b, hb⟩ := hc 0 (by decide)
  exact h b c hb

/-- **The functors that tensor with small objects generate** the tensor product. -/
theorem mem_smallColimitClosure_of_insertions {I : Type*} {e : I → Edge L x}
    (he₀ : ∀ b, ∃ i, ∀ l, ∃ ε : Edge ((presheafMap F m).hom.app _ b)
      ((S.functorOf r₀).hom.app _ ((S.functorOf (e i)).hom.app _ l)), IsInvertibleEdge ε)
    (he₁ : ∀ i l, ∃ ε : Edge ((S.functorOf r₁).hom.app _ ((S.functorOf (e i)).hom.app _ l)) l,
      IsInvertibleEdge ε) (t) :
    t ∈ smallColimitClosure.{0} _
      {t | ∃ i l, (S.functorOf G).hom.app _ ((S.functorOf (e i)).hom.app _ l) = t} := by
  refine mem_smallColimitClosure_of_pair F hm hr₀ hr₁ hG (fun b c ⟨ε, hε⟩ => ?_) t
  obtain ⟨i, hi⟩ := he₀ b
  have hq (y : CatInfty.{1} _⦋0⦌) : SSet.Quasicategory (CatInfty.obj y).obj :=
    (CatInfty.obj y).property
  have hx : S.proj.app _ x = NFin.pt 2 := (G.map S.proj).src_eq.symm.trans
    ((congrArg (NFin.{1}.δ 1) hG.1).trans (NFin.fold 2).src_eq)
  have up {k : Fin 2} {z : S.V _⦋0⦌} {e : Edge x z}
      (h : S.proj.app _ e.edge = (NFin.rho 2 k).edge ∧ IsCoCartesianEdge S.proj e.edge) :
      PrLTensor.proj.app _ (e.ulift.map S.toPrL).edge = (NFin.rho 2 k).edge ∧
        IsCoCartesianEdge PrLTensor.proj (e.ulift.map S.toPrL).edge :=
    ⟨(S.proj_toPrL e).trans ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) h.1).trans
      (PrLTensor.ofULift_rho 2 k)), S.isCoCartesianEdge_toPrL h.2⟩
  let z : Fin 2 → S.V _⦋0⦌ := fun j => match j with
    | 0 => F.functor.app _ m
    | 1 => L
  let r : ∀ j, Edge x (z j) := fun j => match j with
    | 0 => r₀
    | 1 => r₁
  have hr (j : Fin 2) : S.proj.app _ (r j).edge = (NFin.rho 2 j).edge ∧
      IsCoCartesianEdge S.proj (r j).edge := match j with
    | 0 => hr₀
    | 1 => hr₁
  have hE := PrLTensor.isEquivalence_pi_lift (proj_toPrL_app hx)
    (e := fun j => (r j).ulift.map S.toPrL) fun j => up (hr j)
  let c' := (S.functorOf (e i)).hom.app _ ((S.functorOf r₁).hom.app _ c)
  have hcc (j : Fin 2) : ∃ ε : Edge ((S.functorOf (r j)).hom.app _ c')
      ((S.functorOf (r j)).hom.app _ c), IsInvertibleEdge ε := match j with
    | 0 => by
      obtain ⟨ε', hε'⟩ := hi ((S.functorOf r₁).hom.app _ c)
      obtain ⟨I⟩ := hε'.nonempty_invStruct
      exact exists_isInvertibleEdge_composite (e₁ := I.inv) ⟨ε', ε', ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩ hε
    | 1 => he₁ i _
  let Z : Fin 2 → SSet.{1} := fun j => (CatInfty.obj (S.categories.app _ ⟨z j⟩)).obj
  obtain ⟨ε₂, hε₂⟩ := exists_invertibleEdge_pi (Z := Z)
    (x := (Pi.lift fun j => (S.functorOf (r j)).hom).app _ c')
    (y := (Pi.lift fun j => (S.functorOf (r j)).hom).app _ c) fun j => by
      have h₁ (d) : (Pi.π Z j).app (op ⦋0⦌) ((Pi.lift fun j => (S.functorOf (r j)).hom).app _ d) =
          (S.functorOf (r j)).hom.app _ d :=
        congrArg (fun g => g.app (op ⦋0⦌) d) (Pi.lift_π (fun j => (S.functorOf (r j)).hom) j)
      rw [h₁, h₁]
      exact hcc j
  exact hE.mem_of_app (P := {d | (S.functorOf G).hom.app _ d ∈ smallColimitClosure.{0} _
      {t | ∃ i l, (S.functorOf G).hom.app _ ((S.functorOf (e i)).hom.app _ l) = t}})
    (fun e he ha => isReplete_smallColimitClosure (e.map (S.functorOf G).hom) (he.map _) ha) ε₂ hε₂
    (subset_smallColimitClosure ⟨i, _, rfl⟩)

end Supplements.PrLModel

end
