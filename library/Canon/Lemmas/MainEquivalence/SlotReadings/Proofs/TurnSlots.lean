import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ColourCommutators
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.PairSlots

/-!
# Two colours beside a module, with labels

Two colours beside a module without labels have labels in a common set.  The first may act, and then
the second beside the value, or both may be joined.

## Main definitions

* `SatakeTheory.MainEquivalence.CommonSlots.turnSlots`: two colours with their labels.
* `SatakeTheory.MainEquivalence.CommonSlots.turnToSecond`: the first colour acts.
* `SatakeTheory.MainEquivalence.CommonSlots.turnToJoin`: both colours are joined.
-/

universe u

open CategoryTheory LanglandsTheory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory.MainEquivalence.CommonSlots

variable {r q n : ℕ} (φ : Fin (r + 1) → Fin (n + 1)) (ψ : Fin (q + 1) → Fin (n + 1))

/-- Two colours beside a module without labels, with labels in a common set. -/
@[simps operator]
def turnSlots : CommonSlots.{u + 1} (Fin (n + 1)) where
  operator := ModuleFibre.withModule (pairObject r q).points 0
  cluster p := match p with
    | .colour (0 : Fin 2) => fun _ _ => trivial
    | .colour (1 : Fin 2) => fun _ _ => trivial
    | .module => fun i => i.elim0
  mark p := match p with
    | .colour (0 : Fin 2) => φ
    | .colour (1 : Fin 2) => ψ
    | .module => Fin.elim0

variable {φ ψ}

/-- The first colour is kept. -/
def turnToFirst : turnSlots.{u} φ ψ ⟶ (relabel φ).obj (pairSlots true id Fin.elim0) :=
  ⟨PlainOperator.besideModule.map (keepFirst r q), fun p p' h i => by
    match p, p', h with
    | .colour (0 : Fin 2), .colour _, _ => rfl
    | .module, .module, _ => exact i.elim0⟩

/-- The first colour acts. -/
def turnToSecond : turnSlots.{u} φ ψ ⟶ pairSlots true ψ φ :=
  ⟨actFirstMap r q, fun p p' h i => by
    match p, p', h with
    | .colour (0 : Fin 2), .module, _ => rfl
    | .colour (1 : Fin 2), .colour _, _ => rfl
    | .module, .module, _ => exact i.elim0⟩

/-- The colours as a couple. -/
def turnToPair : colours.obj (turnSlots.{u} φ ψ) ⟶ pairLabels φ ψ :=
  ⟨actingPair r q, fun (a : Fin 2) (b : Fin 2) h i => by
    match a, b, h with
    | 0, 0, _ => rfl
    | 1, 1, _ => rfl⟩

/-- Both colours are joined. -/
def turnToJoin (h : AreJointlySurjective φ ψ) : turnSlots.{u} φ ψ ⟶ pairSlots true id Fin.elim0 :=
  ⟨PlainOperator.besideModule.map (actingPair r q ≫ joinPair h (Equiv.refl _)), fun p p' e i => by
    match p, p', e with
    | .colour (0 : Fin 2), .colour (0 : Fin 1), _ =>
      exact (turnToPair ≫ pairedJoin h (Equiv.refl _)).2 (0 : Fin 2) (0 : Fin 1) rfl i
    | .colour (1 : Fin 2), .colour (0 : Fin 1), _ =>
      exact (turnToPair ≫ pairedJoin h (Equiv.refl _)).2 (1 : Fin 2) (0 : Fin 1) rfl i
    | .module, .module, _ => exact i.elim0⟩

end SatakeTheory.MainEquivalence.CommonSlots

end
