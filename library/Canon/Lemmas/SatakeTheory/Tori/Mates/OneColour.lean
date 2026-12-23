import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingColour

/-!
# Universal colours and the action of one colour

The right adjoint of values of colours keeps coCartesian edges along all cartesian arrows as soon as
it does so along the actions of one colour on a module with the same labels, if each object is the
value of such an action.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.KeepsTransports.of_isIso`: edges over isomorphisms are kept.
* `SatakeTheory.ColourEmbedding.isCoCartesianEdge_adjoint_of_actOn`
-/

universe w

open CategoryTheory Functor SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Limits InfinityCat LanglandsStatement LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- **Edges over isomorphisms are kept.** -/
theorem KeepsTransports.of_isIso {D : Type w} [Category.{0} D] {A B : SSet.{w}} {p : A ⟶ nerve D}
    {q : B ⟶ nerve D} (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {Φ : A ⟶ B}
    (hΦ : Φ ≫ q = p) {x y : D} {f : x ⟶ y} (hf : IsIso f) : KeepsTransports p q Φ f := by
  have := hp.1
  have := hq.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration q
  have h : mapHomotopyCategory ((truncation 2).map Φ) ⋙ indexFunctor q = indexFunctor p :=
    (mapHomotopyCategory_comp_indexFunctor q Φ).trans (congrArg indexFunctor hΦ)
  refine .of_keepsAt hq fun a b φ hφ => ?_
  have := IsStronglyCocartesian.isIso_of_base_isIso (indexFunctor p) f φ
  have hl : (mapHomotopyCategory ((truncation 2).map Φ) ⋙ indexFunctor q).IsHomLift f φ := by
    rw [h]
    infer_instance
  have := isHomLift_map_of_comp (mapHomotopyCategory ((truncation 2).map Φ)) (indexFunctor q) f φ
  exact IsStronglyCocartesian.of_isIso (indexFunctor q) f _

namespace ColourEmbedding

open LabelledOperator

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col)

variable (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
    (∀ a, HeckeActionOperad.Hom.act f a = none) →
    Function.Bijective (HeckeActionOperad.Hom.label f) →
    ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
        fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
      IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F))
  (hR : ∀ X : LabelledOperator.{w},
    ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
          fibre r (nerveEquiv.symm X.operator.points))
      (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
          fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
      IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
        IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
          IsEquivalence (lift T T'))

/-- The universal colours keep the coCartesian edges over an arrow. -/
@[reducible] def Keeps {S T : LabelledOperator.{w}} (f : S ⟶ T) : Prop :=
  KeepsTransports (pullback.snd q (nerveMap LabelledOperator.relabel))
    (pullback.snd r (nerveMap LabelledOperator.colours)) Y.adjoint f

include hq hr hcol hcc hid hR

/-- Forgetting the colours is kept, and an arrow is kept if it is when these are forgotten. -/
theorem keeps_toModuleAlone (T : LabelledOperator.{w}) :
    Y.Keeps T.toModuleAlone ∧ ∀ {S : LabelledOperator.{w}} (f : S ⟶ T),
      Y.Keeps (f ≫ T.toModuleAlone) → Y.Keeps f := by
  have h := isCoCartesianEdge_adjoint_of_colours (ν := LabelledOperator.colours)
    (w := LabelledOperator.relabel) hq hr hcol hcc (IsPullback.of_hasPullback r _)
    (IsPullback.of_hasPullback q _) Y.orbit_comp (fun _ => Y.isCoCartesianEdge_orbit)
    Y.isTransportOf_kept Y.orbit_kept Y.isOver Y.adjoint_kept T.toModuleAlone (hR T)
    (hid (LabelledOperator.relabel.map T.toModuleAlone) (fun _ => rfl) Function.bijective_id)
  exact ⟨fun e he hec => h.1 e hec he, fun f hf e he hec => h.2 f (fun e he hec => hf e hec he) e
    hec he⟩

/-- Pulling a module alone back to the new labels is kept, and so is an arrow if it is after this
pullback. -/
theorem keeps_toLabelled_of_moduleObject (n m : ℕ) (l : Fin n → Fin (m + 1)) :
    Y.Keeps (toLabelled ⟨PlainOperator.moduleObject n, m, l⟩) ∧
      ∀ {S : LabelledOperator.{w}} (f : S ⟶ ⟨PlainOperator.moduleObject n, m, l⟩),
        Y.Keeps (f ≫ toLabelled _) → Y.Keeps f := by
  let X : LabelledOperator.{w} := ⟨PlainOperator.moduleObject n, m, l⟩
  have h := isCoCartesianEdge_adjoint_of_colours (ν := LabelledOperator.colours)
    (w := LabelledOperator.relabel) hq hr hcol hcc (IsPullback.of_hasPullback r _)
    (IsPullback.of_hasPullback q _) Y.orbit_comp (fun _ => Y.isCoCartesianEdge_orbit)
    Y.isTransportOf_kept Y.orbit_kept Y.isOver Y.adjoint_kept X.toLabelled
    (by
      obtain ⟨T, T', hT, hT', h⟩ := hR X
      refine ⟨T, T', hT, ?_, h⟩
      rw [colours_map_toLabelled]
      exact hT')
    (hid (LabelledOperator.relabel.map X.toLabelled) (fun _ => rfl) Function.bijective_id)
  exact ⟨fun e he hec => h.1 e hec he, fun f hf e he hec => h.2 f (fun e he hec => hf e hec he) e
    hec he⟩

/-- Pulling a module back to the new labels is kept. -/
theorem keeps_toLabelled (S : LabelledOperator.{w}) : Y.Keeps S.toLabelled := by
  have hpq : IsCoCartesianFibration (pullback.snd q (nerveMap LabelledOperator.relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq
  have hpr : IsCoCartesianFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  refine (Y.keeps_toModuleAlone hq hr hcol hcc hid hR _).2 _ ?_
  rw [toLabelled_comp_toModuleAlone]
  exact (Y.keeps_toModuleAlone hq hr hcol hcc hid hR S).1.comp hpq hpr.1
    (Y.keeps_toLabelled_of_moduleObject hq hr hcol hcc hid hR _ _ _).1

/-- Colours that are convolved with a first one are kept. -/
theorem keeps_absorb {P Q : FactorisationOperad.{w}} {m n : ℕ} (f : labelled P m ⟶ labelled Q n)
    (hf : Function.Bijective (Hom.label f)) : Y.Keeps (absorb f) := by
  have hpq : IsCoCartesianFibration (pullback.snd q (nerveMap LabelledOperator.relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq
  have hpr : IsCoCartesianFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  refine (Y.keeps_toModuleAlone hq hr hcol hcc hid hR _).2 _ ?_
  rw [absorb_comp_toModuleAlone]
  exact (Y.keeps_toModuleAlone hq hr hcol hcc hid hR _).1.comp hpq hpr.1
    (.of_isIso hpq hpr Y.isOver.2.1 (isIso_changeLabels hf))

/-- The action of a first colour is kept if it is when there are no others. -/
theorem keeps_actOn (P : FactorisationOperad.{w}) {m : ℕ}
    (h : Y.Keeps (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m)) : Y.Keeps (actOn P m) := by
  have hpq : IsCoCartesianFibration (pullback.snd q (nerveMap LabelledOperator.relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq
  have hpr : IsCoCartesianFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  refine (Y.keeps_toModuleAlone hq hr hcol hcc hid hR _).2 _ ?_
  have e := absorb_comp_actOn (Q := ⟨FinPtd.of 0, Fin.elim0⟩) (labelled P m).toModuleAlone
  exact e ▸ (Y.keeps_absorb hq hr hcol hcc hid hR _ Function.bijective_id).comp hpq hpr.1 h

/-- **The universal colours keep coCartesian edges** along cartesian arrows if they do when one
colour acts at all labels, and every object is the value of such an action. -/
theorem isCoCartesianEdge_adjoint_of_actOn
    (hact : ∀ m : ℕ, Y.Keeps (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m))
    (hval : ∀ (P : FactorisationOperad.{w}) (m : ℕ) (x : (relabelled q) _⦋0⦌),
      (pullback.snd q (nerveMap LabelledOperator.relabel)).app _ x =
          nerveEquiv.symm (labelled P m) →
        ∃ e : (relabelled q) _⦋1⦌, IsCoCartesianEdge (pullback.snd _ _) e ∧
          (relabelled q).δ 0 e = x ∧ (pullback.snd q (nerveMap LabelledOperator.relabel)).app _ e =
            ComposableArrows.mk₁ (actOn P m))
    {S T : LabelledOperator.{w}} (f : S ⟶ T)
    (hf : LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f) : Y.Keeps f := by
  have hpq : IsCoCartesianFibration (pullback.snd q (nerveMap LabelledOperator.relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq
  have hpr : IsCoCartesianFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have := hpq.1
  have := hpr.1
  have := quasicategory_of_innerFibration (pullback.snd q (nerveMap LabelledOperator.relabel))
  have := quasicategory_of_innerFibration (pullback.snd r (nerveMap LabelledOperator.colours))
  -- the operation on the modules with the new labels
  have key {P : FactorisationOperad.{w}} {m n : ℕ}
      (g : labelled P m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ n)
      (hg : Function.Bijective (Hom.label g)) : Y.Keeps g := by
    refine .of_keepsAt hpr fun x y φ hφ => ?_
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨e, he, rfl, hpe⟩ := hval P m x (nerveEquiv.injective (IsHomLift.domain_eq
      (indexFunctor (pullback.snd q (nerveMap LabelledOperator.relabel))) g φ))
    have hφ₀ := IsCoCartesianEdge.isStronglyCocartesian_homMk (e := Edge.mk' e) he _ hpe
    refine KeepsAt.of_comp ((mapHomotopyCategory_comp_indexFunctor _ Y.adjoint).trans
      (congrArg indexFunctor Y.isOver.2.1)) (HomotopyCategory.homMk (Edge.mk' e).toTruncated)
      ((Y.keeps_actOn hq hr hcol hcc hid hR P (hact m)).keepsAt hpq Y.isOver.2.1 _) ?_ φ hφ
    rw [← absorb_comp_actOn]
    exact ((Y.keeps_absorb hq hr hcol hcc hid hR g hg).comp hpq hpr.1 (hact n)).keepsAt hpq
      Y.isOver.2.1 _
  refine (Y.keeps_toModuleAlone hq hr hcol hcc hid hR T).2 f
    ((Y.keeps_toLabelled_of_moduleObject hq hr hcol hcc hid hR _ _ T.label).2 _ ?_)
  exact (congrArg Y.Keeps (toLabelled_naturality (f ≫ T.toModuleAlone))).mpr
    ((Y.keeps_toLabelled hq hr hcol hcc hid hR S).comp hpq hpr.1 (key _ (bijective_label f hf)))

end ColourEmbedding

end SatakeTheory
