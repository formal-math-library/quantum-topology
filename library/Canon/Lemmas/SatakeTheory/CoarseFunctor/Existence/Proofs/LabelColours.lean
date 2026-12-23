import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.WholeColours
import Canon.Lemmas.SatakeTheory.Tori.Localisation.FibreMarks
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluatedMarks
import Canon.Lemmas.SatakeTheory.Tori.Orbit.NewLabels

/-!
# The sets of labels over the module without labels

The new labels of the module without labels are all non-empty finite sets, with their surjections.
The colour for them is the Hecke colour with one cluster.

## Main definitions and results

* `SatakeTheory.labelFiber`, `SatakeTheory.fiberLabels`: the sets of labels over the module, with
  `SatakeTheory.fiberLabels_labelFiber`.
* `SatakeTheory.labelFiber_coloursLast`: their colours.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsTheory.RanTuples (wholeObj diagonal)
open FurtherNotions (LabelSet)

noncomputable section

namespace SatakeTheory

/-- A map between colours with one cluster that keeps the position is a diagonal. -/
theorem heq_diagonal {P Q : FactorisationOperad.{u + 1}} {m n : ℕ} (hP : P = wholeObj.{u} m)
    (hQ : Q = wholeObj.{u} n) (f : P ⟶ Q) {φ : Fin (m + 1) → Fin (n + 1)}
    (hφ : Function.Surjective φ) (hi : ∀ a, (FactorisationOperad.Hom.index f a).isSome)
    (hl : ∀ a b h (i : (P.colour a).Label) (j : Fin (m + 1)), i.val = j.val →
      (FactorisationOperad.Hom.label f a b h i).val = (φ j).val) : f ≍ diagonal.{u} φ hφ := by
  subst hP hQ
  refine heq_of_eq (factorisation_hom_ext (funext fun a => ?_) (fun a b h h' i => ?_) ?_)
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hi a)
    exact hb.trans (congrArg some (Subsingleton.elim (α := Fin 1) b a))
  · exact Fin.ext (hl a b h i i rfl)
  · intro b j a a' _ _ h
    obtain rfl : a = a' := Subsingleton.elim (α := Fin 1) a a'
    exact (FactorisationOperad.Hom.before_irrefl f b j a h).elim

/-- The sets of labels under none. -/
def newLabels : LabelSet.{u} ⥤ NewLabels.{u + 1} 0 where
  obj I := ⟨I.last, fun i => i.elim0⟩
  map f := ⟨f.1, f.2, fun i => i.elim0⟩

/-- **The sets of labels over the module without labels.** -/
def labelFiber :
    LabelSet.{u} ⥤ LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0) :=
  Functor.Fiber.inducedFunctor (p := LabelledOperator.proj)
    (F := newLabels.{u} ⋙ NewLabels.over (PlainOperator.moduleObject 0)) rfl

/-- The labels of the operators over the module. -/
def fiberLabels : LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0) ⥤ LabelSet.{u}
    where
  obj S := ⟨S.1.card⟩
  map f := ⟨LabelledOperator.Hom.label f.1, LabelledOperator.Hom.surjective f.1⟩

/-- These are all operators over the module. -/
theorem fiberLabels_labelFiber : fiberLabels ⋙ labelFiber.{u} = 𝟭 _ := by
  have h (S : LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0)) :
      ∃ I, labelFiber.obj I = S := by
    obtain ⟨⟨P, m, l⟩, hP⟩ := S
    obtain rfl : P = PlainOperator.moduleObject 0 := hP
    exact ⟨⟨m⟩, Subtype.ext (congrArg (LabelledOperator.mk _ m) (funext fun i => i.elim0))⟩
  refine Functor.hext (fun S => ?_) fun S S' f => ?_
  · obtain ⟨I, rfl⟩ := h S
    rfl
  · obtain ⟨I, rfl⟩ := h S
    obtain ⟨J, rfl⟩ := h S'
    refine heq_of_eq (Functor.Fiber.hom_ext (LabelledOperator.Hom.ext ?_ rfl))
    have := f.2
    have h := IsHomLift.fac' LabelledOperator.proj (𝟙 (PlainOperator.moduleObject 0)) f.1
    exact (h.trans
      ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))).symm

/-- **The colour for the new labels** is the Hecke colour with one cluster. -/
theorem labelFiber_coloursLast :
    labelFiber ⋙ Functor.Fiber.fiberInclusion ⋙ LabelledOperator.coloursLast =
      LabelSet.toColour.{u} := by
  have ho (I : LabelSet.{u}) : LabelledOperator.coloursLast.obj (labelFiber.obj I).1 =
      wholeObj.{u} I.last := by
    refine congrArg (FactorisationOperad.mk (FinPtd.of 1)) (funext fun a => ?_)
    obtain rfl : a = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact withLast_last (P := (labelFiber.obj I).1.operator.points) (m := I.last)
  refine Functor.hext ho fun I J f => heq_diagonal (ho I) (ho J) _ f.2 (fun a =>
    (LabelledOperator.underMarks 0).colourMarks.hasOnePosition.isSome (labelFiber.map f) a) ?_
  intro a b h i j hij
  obtain rfl : a = firstLast _ 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : b = firstLast _ 0 := Subsingleton.elim (α := Fin 1) _ _
  exact LabelledOperator.label_coloursLast (labelFiber.map f).1 (a := 0) (b := 0) rfl h j i hij.symm

/-- The same over the operators. -/
theorem fiberLabels_toColour : fiberLabels ⋙ LabelSet.toColour.{u} =
    Functor.Fiber.fiberInclusion ⋙ LabelledOperator.coloursLast := by
  rw [← labelFiber_coloursLast, ← Functor.assoc, fiberLabels_labelFiber, Functor.id_comp]

end SatakeTheory

end
