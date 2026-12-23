/-
A closed braid that is no closure of its word read backwards.
-/
import Canon.Braid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.QuandleStateSumCount
import Canon.Lemmas.Links3.Braid.QuandleClosure

/-!
# Braids read backwards

Two braids with a common closure fix equally many tuples of elements of a quandle under the Hurwitz
action.  The braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻³ σ₀³ σ₁⁻¹` on three strands and the braid of its word read
backwards fix `320` and `220` triples of affine maps of the integers modulo `5`, so they have no
common closure: the closure of a braid depends on the order of the letters.

## Main results

* `Supplements.natCard_fixedTuples_eq_of_isClosure`: the number of fixed tuples.
* `Supplements.exists_isClosedBraid_not_isClosure_reverse`: the order of the letters matters.
-/

open scoped Manifold Quandles
open Braid ClosedBraid Published3 Diagram

namespace Supplements

/-- Two diagrams of one oriented link have equally many colourings by a quandle. -/
theorem natCard_quandleColouring_eq {X : Type*} [Quandle X] {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} (h : P.IsDiagramOf o L) (h' : P'.IsDiagramOf o' L) :
    Nat.card (P.QuandleColouring o X) = Nat.card (P'.QuandleColouring o' X) := by
  have key : ∀ (D : PD) (p : D.Orientation), Nat.card (D.QuandleColouring p X) =
      D.cocycleCount (fun _ _ : X => ()) p () := fun D p => by
    rw [Nat.card_congr (PD.quandleColouringEquiv D p), ← PD.card_colourings_eq_cocycleCount]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl).symm
  rw [key, key]
  exact PD.cocycleCount_eq_of_isDiagramOf (fun _ => rfl) (fun _ _ _ => rfl) h h' _

/-- **Quandle colourings of a closure.**  Two braids with a common closure fix equally many tuples
of elements of a quandle under the Hurwitz action. -/
theorem natCard_fixedTuples_eq_of_isClosure {n m k : ℕ} {β : BraidGroup n} {γ : BraidGroup m}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hβ : IsClosure β L) (hγ : IsClosure γ L) (X : Type*) [Quandle X] :
    Nat.card {x : Fin n → X // hurwitzAction n X β x = x} =
      Nat.card {x : Fin m → X // hurwitzAction m X γ x = x} := by
  obtain ⟨w, rfl, hw⟩ := hβ.exists_isDiagramOf
  obtain ⟨v, rfl, hv⟩ := hγ.exists_isDiagramOf
  rw [← Nat.card_congr (quandleColouringEquiv X w), ← Nat.card_congr (quandleColouringEquiv X v)]
  exact natCard_quandleColouring_eq (hw.reverse fun _ => rfl) (hv.reverse fun _ => rfl)

/-- The affine maps `x ↦ 2 x - b` and `x ↦ x + b` of the integers modulo `5`. -/
private structure AffineMap where
  /-- The map is a translation. -/
  isTranslation : Bool
  /-- The number `b`. -/
  shift : ZMod 5
deriving DecidableEq, Fintype

/-- Affine maps act on each other by conjugation. -/
private instance : Quandle AffineMap where
  act f g := ⟨g.1, match f.1, g.1 with
    | false, false => 2 * g.2 - f.2
    | false, true => 2 * g.2
    | true, false => g.2 + f.2
    | true, true => g.2⟩
  invAct f g := ⟨g.1, match f.1, g.1 with
    | false, false => 3 * (g.2 + f.2)
    | false, true => 3 * g.2
    | true, false => g.2 - f.2
    | true, true => g.2⟩
  self_distrib {f g h} := by
    revert f g h
    decide +kernel
  left_inv f g := by
    revert f g
    decide +kernel
  right_inv f g := by
    revert f g
    decide +kernel
  fix {f} := by
    revert f
    decide +kernel

/-- The number of fixed triples of a braid on three strands, letter by letter. -/
private theorem natCard_fixedTriples (w : List (Fin (3 - 1) × Bool)) :
    Nat.card {x : Fin 3 → AffineMap //
        hurwitzAction 3 AffineMap (BraidGroup.mk 3 (FreeGroup.mk w)) x = x} =
      (Finset.univ.filter fun x : Fin 3 → AffineMap => levelTuple w x 0 = x).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [levelTuple_zero])

/-- **The order of the letters matters.**  The closed braid of the word
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹ σ₁⁻¹ σ₁⁻¹ σ₀ σ₀ σ₀ σ₁⁻¹` on three strands is no closure of the braid of this word
read backwards. -/
theorem exists_isClosedBraid_not_isClosure_reverse :
    let w : List (Fin (3 - 1) × Bool) := [(0, true), (1, false), (0, true), (1, false), (1, false),
      (1, false), (0, true), (0, true), (0, true), (1, false)]
    ∃ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraid w L ∧ ¬ IsClosure (BraidGroup.mk 3 (FreeGroup.mk w.reverse)) L := by
  intro w
  obtain ⟨L, hL⟩ := exists_isClosedBraid w
  refine ⟨_, L, hL, fun h => ?_⟩
  have h1 := natCard_fixedTuples_eq_of_isClosure (isClosure_of_isClosedBraid hL) h AffineMap
  rw [natCard_fixedTriples, natCard_fixedTriples] at h1
  revert h1
  decide +kernel

end Supplements
