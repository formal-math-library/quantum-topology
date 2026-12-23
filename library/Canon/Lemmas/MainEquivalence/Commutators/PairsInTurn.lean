import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Operations
import Canon.Lemmas.MainEquivalence.Commutators.LabelledJoins

/-!
# Two colours that act in turn, and their joins

The operations on two colours that act in turn, which belong to the module over a curve, are those
on a couple of colours: the parts, and the join in the order of the action.

## Main definitions and results

* `SatakeTheory.MainEquivalence.actingPair`, `SatakeTheory.MainEquivalence.actingPairSwap`: the couple,
  in its order and in the other one.
* `SatakeTheory.MainEquivalence.actingPair_joinPair`,
  `SatakeTheory.MainEquivalence.actingPairSwap_joinPair`: the join is the convolution, restricted to a
  diagonal.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad LanglandsTheory
open HeckeActionOperad (pairObject actFirstMap convolveMap colourDiagonal leftLabel rightLabel)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {n r t : ℕ}

/-- Convolution is ordered by position. -/
theorem isOrderedBy_convolveMap :
    IsOrderedBy (convolveMap.{w} n r).points fun a : Fin 2 => a.val := by
  refine fun b j (a a' : Fin 2) => ⟨fun h => ?_, fun ⟨⟨_, _, h⟩, ⟨_, _, h'⟩, hlt⟩ => ⟨h, h', hlt⟩⟩
  have := (convolveMap.{w} n r).points.meets_of_before b j a a' h
  exact ⟨this.1, this.2, h.2.2⟩

variable (n r) in
/-- Two colours that act in turn, as a couple of colours. -/
def actingPair : (pairObject.{w} n r).points ⟶ pairColours n r :=
  ofOrder (fun a : Fin 2 => some a)
    (fun (a : Fin 2) (b : Fin 2) _ => match a, b with
      | 0, 0 => id
      | 1, 1 => id
      | _, _ => fun _ => 0)
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 2) _ _ _ _ _ => match a with | 0 => trivial | 1 => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j => ⟨(0 : Fin 2), rfl, j, rfl⟩
      | 1 => fun j => ⟨(1 : Fin 2), rfl, j, rfl⟩)

variable (n r) in
/-- Two colours that act in turn, as a couple of colours in the other order. -/
def actingPairSwap : (pairObject.{w} n r).points ⟶ pairColours r n :=
  ofOrder (fun a : Fin 2 => some (Equiv.swap (0 : Fin 2) 1 a))
    (fun (a : Fin 2) (b : Fin 2) _ => match a, b with
      | 0, 1 => id
      | 1, 0 => id
      | _, _ => fun _ => 0)
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 2) _ _ _ _ _ => match a with | 0 => trivial | 1 => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j => ⟨(1 : Fin 2), rfl, j, rfl⟩
      | 1 => fun j => ⟨(0 : Fin 2), rfl, j, rfl⟩)

theorem actingPair_positionMap_zero :
    actingPair.{w} n r ≫ positionMap (pairColours n r) (0 : Fin 2) = keepFirst n r :=
  comp_positionMap_eq_of_injective (of_decide_eq_true rfl)
    (by decide : ∀ a : Fin 2, some a = some (0 : Fin 2) ↔
      (Fin.cons (some (0 : Fin 1)) fun _ => none : Fin 2 → Option (Fin 1)) a = some 0)
    fun (a : Fin 2) e _ _ => match a, e with
      | 0, _ => rfl

theorem actingPair_positionMap_one :
    actingPair.{w} n r ≫ positionMap (pairColours n r) (1 : Fin 2) = (actFirstMap n r).points :=
  comp_positionMap_eq_of_injective (of_decide_eq_true rfl)
    (by decide : ∀ a : Fin 2, some a = some (1 : Fin 2) ↔
      (Fin.cons none fun _ => some (0 : Fin 1) : Fin 2 → Option (Fin 1)) a = some 0)
    fun (a : Fin 2) e _ _ => match a, e with
      | 1, _ => rfl

theorem actingPairSwap_positionMap_one :
    actingPairSwap.{w} n r ≫ positionMap (pairColours r n) (1 : Fin 2) = keepFirst n r :=
  comp_positionMap_eq_of_injective (of_decide_eq_true rfl)
    (by decide : ∀ a : Fin 2, some (Equiv.swap (0 : Fin 2) 1 a) = some (1 : Fin 2) ↔
      (Fin.cons (some (0 : Fin 1)) fun _ => none : Fin 2 → Option (Fin 1)) a = some 0)
    fun (a : Fin 2) e _ _ => match a, e with
      | 0, _ => rfl

theorem actingPairSwap_positionMap_zero :
    actingPairSwap.{w} n r ≫ positionMap (pairColours r n) (0 : Fin 2) = (actFirstMap n r).points :=
  comp_positionMap_eq_of_injective (of_decide_eq_true rfl)
    (by decide : ∀ a : Fin 2, some (Equiv.swap (0 : Fin 2) 1 a) = some (0 : Fin 2) ↔
      (Fin.cons none fun _ => some (0 : Fin 1) : Fin 2 → Option (Fin 1)) a = some 0)
    fun (a : Fin 2) e _ _ => match a, e with
      | 1, _ => rfl

theorem positionMap_pairObject_zero :
    positionMap (pairObject.{w} n r).points (0 : Fin 2) = keepFirst n r :=
  (Category.id_comp _).symm.trans (comp_positionMap_eq_of_injective (of_decide_eq_true rfl)
    (by decide : ∀ a : Fin 2, some a = some (0 : Fin 2) ↔
      (Fin.cons (some (0 : Fin 1)) fun _ => none : Fin 2 → Option (Fin 1)) a = some 0)
    fun (a : Fin 2) e _ _ => match a, e with
      | 0, _ => rfl)

theorem positionMap_pairObject_one :
    positionMap (pairObject.{w} n r).points (1 : Fin 2) = (actFirstMap n r).points :=
  (Category.id_comp _).symm.trans (comp_positionMap_eq_of_injective (of_decide_eq_true rfl)
    (by decide : ∀ a : Fin 2, some a = some (1 : Fin 2) ↔
      (Fin.cons none fun _ => some (0 : Fin 1) : Fin 2 → Option (Fin 1)) a = some 0)
    fun (a : Fin 2) e _ _ => match a, e with
      | 1, _ => rfl)

variable {φ : Fin (n + 1) → Fin (t + 1)} {ψ : Fin (r + 1) → Fin (t + 1)}
  {q : Fin (n + r + 1 + 1) → Fin (t + 1)} (hq : Function.Surjective q)
  (hφ : q ∘ leftLabel n r = φ) (hψ : q ∘ rightLabel n r = ψ)

include hφ hψ

/-- **Convolution** is the join in the order of the action. -/
theorem actingPair_joinPair (h : AreJointlySurjective φ ψ) :
    actingPair.{w} n r ≫ joinPair h (Equiv.refl _) =
      (convolveMap n r).points ≫ (colourDiagonal q hq).points :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp_of_total (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    isOrderedBy_convolveMap (isOrderedBy_single _)
    (fun a : Fin 2 => a.val) (fun a : Fin 2 => a) (fun _ => (0 : Fin 1)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ _ i => match a with
      | 0 => (congrFun hφ i).symm
      | 1 => (congrFun hψ i).symm)
    (show ∀ _ _ : Fin 2, _ from of_decide_eq_true rfl)
    (show ∀ _ _ : Fin 2, _ from of_decide_eq_true rfl)

/-- **Convolution** is the join in the order of the action, for a couple in the other order. -/
theorem actingPairSwap_joinPair (h : AreJointlySurjective ψ φ) :
    actingPairSwap.{w} n r ≫ joinPair h (Equiv.swap 0 1) =
      (convolveMap n r).points ≫ (colourDiagonal q hq).points :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp_of_total (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    isOrderedBy_convolveMap (isOrderedBy_single _)
    (fun a : Fin 2 => a.val) (fun a : Fin 2 => Equiv.swap (0 : Fin 2) 1 a) (fun _ => (0 : Fin 1))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ _ i => match a with
      | 0 => (congrFun hφ i).symm
      | 1 => (congrFun hψ i).symm)
    (show ∀ _ _ : Fin 2, _ from of_decide_eq_true rfl)
    (show ∀ _ _ : Fin 2, _ from of_decide_eq_true rfl)

end SatakeTheory.MainEquivalence
