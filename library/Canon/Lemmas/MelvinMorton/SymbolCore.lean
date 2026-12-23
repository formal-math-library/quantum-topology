import Canon.Lemmas.Jacobi.ChordSpan
import Canon.Lemmas.Jacobi.ConwayWeight
import Canon.Lemmas.Jacobi.ConvInverseConnected
import Canon.Lemmas.Jacobi.WheelGraph
import Canon.Lemmas.Vassiliev.InverseSymbol
import Canon.Lemmas.Vassiliev.SymbolUnique
import Canon.Lemmas.MelvinMorton.ConwayOrder
import Canon.Lemmas.MelvinMorton.ConwaySymbol
import Canon.Lemmas.MelvinMorton.MarkovInvariance

/-!
# The symbols of the Alexander–Conway power series and of its inverse

Let `A` and `MM` be invariants of knots with values in power series in `h` that on the closure
of a braid word are the Alexander–Conway power series and the highest order part of the coloured
Jones polynomial of the word. The functional on closed diagrams with the values of the symbol of
`A` on chord diagrams is the state sum `Jacobi.conwayWeight`, and the one for `MM` is its inverse
for the convolution product. The invariants are hypotheses here, so that the results apply to
any way of passing from braid words to knots.

## Main results

* `MelvinMorton.isSymbolAt_conwayWeight`, `MelvinMorton.isSymbolAt_convInverse_conwayWeight`:
  the two functionals have the values of the symbols on chord diagrams.
* `MelvinMorton.eq_conwayWeight_of_forall_isSymbolAt`,
  `MelvinMorton.eq_convInverse_of_forall_isSymbolAt`: they are the only such functionals.
* `MelvinMorton.convInverse_conwayWeight_closedWheel`: the inverse of the state sum is `2` on the
  wheels with an even number of spokes.
-/

open scoped Manifold

namespace MelvinMorton

open Jacobi

variable
  {A MM : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ}

/-- On every chord diagram the state sum `Jacobi.conwayWeight` takes the value of the symbol of
the coefficient of an invariant of knots that on the closure of a braid word is the
Alexander–Conway power series of the word. -/
theorem isSymbolAt_conwayWeight
    (hA : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      [NeZero n] (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        A K = alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    (D : ChordDiagram.OnCircles 1) :
    Vassiliev.IsSymbolAt (fun K => PowerSeries.coeff D.order (A K)) D
      (conwayWeight ℚ (TangleSpace.of ℚ _ (ofChordDiagram D))) := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [conwayWeight_ofChordDiagram ℚ hw]
  exact isSymbolAt_coeff_of_forall_isClosure hA hw

/-- The product of the two invariants of the Melvin–Morton conjecture is `1` on every knot. -/
theorem mul_eq_one_of_forall_isClosure
    (hA : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      [NeZero n] (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        A K = alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    (hMM : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K → MM K = highestOrderPart n w)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    MM K * A K = 1 := by
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosure_mk K
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp (hw.one_le_of_one_le le_rfl)⟩
  rw [hMM K n w hw, hA K n w hw, highestOrderPart_mul_alexanderConwaySeries hw]

/-- On every chord diagram the inverse of the state sum for the convolution product takes the
value of the symbol of the coefficient of an invariant of knots that on the closure of a braid
word is the highest order part of the coloured Jones polynomial of the word. -/
theorem isSymbolAt_convInverse_conwayWeight
    (hA : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      [NeZero n] (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        A K = alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    (hMM : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K → MM K = highestOrderPart n w)
    (D : ChordDiagram.OnCircles 1) :
    Vassiliev.IsSymbolAt (fun K => PowerSeries.coeff D.order (MM K)) D
      (convInverse (conwayWeight ℚ) (TangleSpace.of ℚ _ (ofChordDiagram D))) :=
  Vassiliev.isSymbolAt_convInverse A MM (conwayWeight ℚ) (conwayWeight_of_card_eq_zero ℚ)
    (isSymbolAt_conwayWeight hA) (isVassilievOfOrderLE_coeff_of_forall_isClosure hA)
    (mul_eq_one_of_forall_isClosure hA hMM) D

/-- A linear functional on closed diagrams with the values of the symbol of the Alexander–Conway
power series on chord diagrams is the state sum. -/
theorem eq_conwayWeight_of_forall_isSymbolAt
    (hA : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      [NeZero n] (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        A K = alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    {S : ClosedSpace ℚ →ₗ[ℚ] ℚ}
    (hS : ∀ D : ChordDiagram.OnCircles 1,
      Vassiliev.IsSymbolAt (fun K => PowerSeries.coeff D.order (A K)) D
        (S (TangleSpace.of ℚ _ (ofChordDiagram D)))) :
    S = conwayWeight ℚ :=
  ClosedSpace.hom_ext_ofChordDiagram fun D =>
    Vassiliev.isSymbolAt_unique (hS D) (isSymbolAt_conwayWeight hA D)

/-- A linear functional on closed diagrams with the values of the symbol of the highest order
part of the coloured Jones polynomial on chord diagrams is the inverse of the state sum for the
convolution product. -/
theorem eq_convInverse_of_forall_isSymbolAt
    (hA : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      [NeZero n] (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        A K = alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    (hMM : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K → MM K = highestOrderPart n w)
    {S : ClosedSpace ℚ →ₗ[ℚ] ℚ}
    (hS : ∀ D : ChordDiagram.OnCircles 1,
      Vassiliev.IsSymbolAt (fun K => PowerSeries.coeff D.order (MM K)) D
        (S (TangleSpace.of ℚ _ (ofChordDiagram D)))) :
    S = convInverse (conwayWeight ℚ) :=
  ClosedSpace.hom_ext_ofChordDiagram fun D =>
    Vassiliev.isSymbolAt_unique (hS D) (isSymbolAt_convInverse_conwayWeight hA hMM D)

/-- The inverse of the state sum for the convolution product is `2` on the wheel with `2 m`
spokes, `m ≥ 1`: the wheel is connected, and the state sum is `-2` on it. -/
theorem convInverse_conwayWeight_closedWheel (m : ℕ) (hm : 1 ≤ m) :
    convInverse (conwayWeight ℚ) (closedWheel ℚ (2 * m)) = 2 := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * m = j + 1 := ⟨2 * m - 1, by omega⟩
  have h := conwayWeight_closedWheel ℚ m hm
  rw [hj] at h ⊢
  rw [closedWheel] at h ⊢
  rw [convInverse_of_connected _ (conwayWeight_of_card_eq_zero ℚ) _ (wheelGraph_connected j), h]
  norm_num

end MelvinMorton
