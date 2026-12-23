/-
A split Chern–Simons theory that is not unimodular.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Mathlib.Tactic.FinCases

/-!
# The double of the affine line

The Lie algebra of the affine group of the line acts on its dual, and their semidirect sum pairs
the two halves invariantly.  The adjoint action of the translation-scaling generator composed with
the projection to the first half has trace one, so split Chern–Simons theory of this split algebra
is not unimodular and is none of the theories with vanishing short loops.

## Main definitions

* `QuantisationTheory.BVBFV.AffineDouble`: the semidirect sum.
* `QuantisationTheory.BVBFV.threeSphere`: the 3-sphere as a polarised manifold.

## Main results

* `QuantisationTheory.BVBFV.doublePairing_invariant`, `QuantisationTheory.BVBFV.doublePairing_basis`:
  the pairing is invariant and the split is adapted to it.
* `QuantisationTheory.BVBFV.not_isUnimodular_splitChernSimons_double`
* `QuantisationTheory.BVBFV.not_isBFOrSplitChernSimons_double`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Module (Basis)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- The plane with `[x₀, x₁] = x₁` plus its dual, on which it acts by the coadjoint action, in the
coordinates `x₀, x₁` and the dual ones. -/
def AffineDouble : Type :=
  Fin 4 → ℝ

instance : AddCommGroup AffineDouble :=
  inferInstanceAs (AddCommGroup (Fin 4 → ℝ))

instance : Module ℝ AffineDouble :=
  inferInstanceAs (Module ℝ (Fin 4 → ℝ))

namespace AffineDouble

@[simp]
theorem add_apply (x y : AffineDouble) (i : Fin 4) :
    (x + y : AffineDouble) i = (x i + y i : ℝ) :=
  rfl

@[simp]
theorem smul_apply (t : ℝ) (x : AffineDouble) (i : Fin 4) :
    (t • x : AffineDouble) i = (t * x i : ℝ) :=
  rfl

@[simp]
theorem zero_apply (i : Fin 4) : (0 : AffineDouble) i = (0 : ℝ) :=
  rfl

/-- The coordinates of the bracket, over any ring. -/
def bracketCoordinates {R : Type*} [CommRing R] (x y : Fin 4 → R) : Fin 4 → R :=
  ![0, x 0 * y 1 - x 1 * y 0, x 1 * y 3 - x 3 * y 1, x 3 * y 0 - x 0 * y 3]

/-- The coordinates of the pairing, over any ring. -/
def pairingCoordinates {R : Type*} [CommRing R] (x y : Fin 4 → R) : R :=
  x 0 * y 2 + x 2 * y 0 + x 1 * y 3 + x 3 * y 1

/-- The bracket. -/
def bracket (x y : AffineDouble) : AffineDouble :=
  bracketCoordinates (R := ℝ) x y

@[simp]
theorem bracket_apply (x y : AffineDouble) (i : Fin 4) :
    (x.bracket y) i = bracketCoordinates (R := ℝ) x y i :=
  rfl

instance : LieRing AffineDouble where
  bracket := AffineDouble.bracket
  add_lie x y z := by funext i; fin_cases i <;> simp [bracketCoordinates] <;> ring
  lie_add x y z := by funext i; fin_cases i <;> simp [bracketCoordinates] <;> ring
  lie_self x := by funext i; fin_cases i <;> simp [bracketCoordinates] <;> ring
  leibniz_lie x y z := by funext i; fin_cases i <;> simp [bracketCoordinates] <;> ring

@[simp]
theorem lie_eq (x y : AffineDouble) : ⁅x, y⁆ = x.bracket y :=
  rfl

instance : LieAlgebra ℝ AffineDouble where
  lie_smul t x y := by funext i; fin_cases i <;> simp [bracketCoordinates] <;> ring

end AffineDouble

open AffineDouble

/-- The pairing of the two halves. -/
def doublePairing : LinearMap.BilinForm ℝ AffineDouble :=
  LinearMap.mk₂ ℝ (fun x y : AffineDouble => pairingCoordinates (R := ℝ) x y)
    (fun x y z => by simp [pairingCoordinates]; ring) (fun t x y => by simp [pairingCoordinates]; ring)
    (fun x y z => by simp [pairingCoordinates]; ring) (fun t x y => by simp [pairingCoordinates]; ring)

/-- The coordinate axes, the first two for the affine line. -/
def doubleBasis : Basis (Fin 2 ⊕ Fin 2) ℝ AffineDouble :=
  (Pi.basisFun ℝ (Fin 4)).reindex (finSumFinEquiv (m := 2) (n := 2)).symm

/-- The axes in coordinates. -/
theorem doubleBasis_apply (s : Fin 2 ⊕ Fin 2) (j : Fin 4) :
    (doubleBasis s : AffineDouble) j =
      (((if j = finSumFinEquiv s then 1 else 0 : ℤ)) : ℝ) := by
  refine (congrFun ((Basis.reindex_apply (Pi.basisFun ℝ (Fin 4))
    (finSumFinEquiv (m := 2) (n := 2)).symm s).trans (Pi.basisFun_apply ℝ (Fin 4) _)) j).trans ?_
  rw [Pi.single_apply, Equiv.symm_symm]
  split_ifs <;> simp

/-- **The pairing is symmetric and invariant.** -/
theorem doublePairing_invariant (x y z : AffineDouble) :
    doublePairing x y = doublePairing y x ∧ doublePairing ⁅x, y⁆ z = doublePairing x ⁅y, z⁆ := by
  constructor <;>
    simp [doublePairing, pairingCoordinates, bracketCoordinates] <;> ring

/-- **The split is adapted to the pairing.** -/
theorem doublePairing_basis (i j : Fin 2) :
    doublePairing (doubleBasis (Sum.inl i)) (doubleBasis (Sum.inl j)) = 0 ∧
      doublePairing (doubleBasis (Sum.inr i)) (doubleBasis (Sum.inr j)) = 0 ∧
      doublePairing (doubleBasis (Sum.inl i)) (doubleBasis (Sum.inr j)) = if i = j then 1 else 0 := by
  have hv : ∀ s t : Fin 2 ⊕ Fin 2, doublePairing (doubleBasis s) (doubleBasis t) =
      ((pairingCoordinates (R := ℤ) (fun k => if k = finSumFinEquiv s then 1 else 0)
        (fun k => if k = finSumFinEquiv t then 1 else 0) : ℤ) : ℝ) := fun s t => by
    simp [doublePairing, pairingCoordinates, doubleBasis_apply]
  have hz : ∀ i j : Fin 2, pairingCoordinates (R := ℤ)
        (fun k => if k = finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 2) then 1 else 0)
        (fun k => if k = finSumFinEquiv (Sum.inl j : Fin 2 ⊕ Fin 2) then 1 else 0) = 0 ∧
      pairingCoordinates (R := ℤ)
        (fun k => if k = finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 2) then 1 else 0)
        (fun k => if k = finSumFinEquiv (Sum.inr j : Fin 2 ⊕ Fin 2) then 1 else 0) = 0 ∧
      pairingCoordinates (R := ℤ)
        (fun k => if k = finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 2) then 1 else 0)
        (fun k => if k = finSumFinEquiv (Sum.inr j : Fin 2 ⊕ Fin 2) then 1 else 0) =
          if i = j then 1 else 0 := by decide
  obtain ⟨h1, h2, h3⟩ := hz i j
  rw [hv, hv, hv, h1, h2, h3]
  split_ifs <;> simp

/-- The coefficient of a monomial, six times over and in integers. -/
def doubleTable (t : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) : ℤ :=
  pairingCoordinates (R := ℤ) (fun j => if j = finSumFinEquiv t.1 then 1 else 0)
    (bracketCoordinates (R := ℤ) (fun j => if j = finSumFinEquiv t.2.1 then 1 else 0)
      fun j => if j = finSumFinEquiv t.2.2 then 1 else 0)

/-- The monomials in integers. -/
theorem doublePairing_lie_basis (t : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) :
    doublePairing (doubleBasis t.1) ⁅doubleBasis t.2.1, doubleBasis t.2.2⁆ =
      (doubleTable t : ℝ) := by
  simp [doublePairing, doubleTable, pairingCoordinates, bracketCoordinates, doubleBasis_apply]

set_option maxHeartbeats 2000000 in
-- the kernel computes the finite sum over all loops with one free leg
/-- The integer loop sum of the double with the free leg along `x₀` is not zero. -/
theorem doubleLoopSum_ne_zero :
    (∑ i : Fin 2, ∑ t : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2), ∑ a : Fin 3,
      ∑ b : Fin 3, ∑ σ : {p : Fin 3 // p ≠ a ∧ p ≠ b} → Fin [(Sum.inl 0 : Fin 2 ⊕ Fin 2)].length,
        if ![t.1, t.2.1, t.2.2] a = Sum.inl i ∧ ![t.1, t.2.1, t.2.2] b = Sum.inr i ∧
            Function.Bijective σ ∧ ∀ p : {p : Fin 3 // p ≠ a ∧ p ≠ b},
              [(Sum.inl 0 : Fin 2 ⊕ Fin 2)].get (σ p) = ![t.1, t.2.1, t.2.2] ↑p then
          ((sortingSign (α := WithBot (WithBot (WithBot (Fin [(Sum.inl 0 : Fin 2 ⊕ Fin 2)].length))))
            ((((0 : ℕ) : ℤ), WithBot.some (WithBot.some ⊥)) ::
              (List.finRange 3).map fun p => (fieldDegree 2 (![t.1, t.2.1, t.2.2] p),
                if h : p ≠ a ∧ p ≠ b then WithBot.some (WithBot.some (WithBot.some (σ ⟨p, h⟩)))
                else if p = a then ⊥ else WithBot.some ⊥)) : ℤˣ) : ℤ) *
            doubleTable t
        else 0) ≠ 0 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
-- unfolding the loop coefficient of a split theory
/-- **Split Chern–Simons theory of the double of the affine line is not unimodular.** -/
theorem not_isUnimodular_splitChernSimons_double {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [Nonempty M] :
    ¬ (Interaction.splitChernSimons M doublePairing doubleBasis).IsUnimodular := fun h => by
  obtain ⟨x⟩ := ‹Nonempty M›
  have h0 := h [Sum.inl 0] x 0 Fin.elim0
  have hw : ∀ r : ℝ, wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
      (EuclideanSpace ℝ (Fin (2 + 1))) (Fin 0) r⟩ : HomForm (EuclideanSpace ℝ (Fin (2 + 1))))]
      (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin (2 + 1))) = r := fun r => by
    rw [wedgeValue_cons _ [] (d := 0) (N := 0) rfl rfl]
    simp [wedgeValue_nil]
  have hh : ∀ (p : Prop) [Decidable p] (z a : ℤ),
      (if p then (z : ℝ) * ((6 : ℝ)⁻¹ * (a : ℝ)) else 0) =
        (6 : ℝ)⁻¹ * ((if p then z * a else 0 : ℤ) : ℝ) := by
    intro p _ z a
    split_ifs <;> push_cast <;> ring
  unfold Interaction.loopCoefficient at h0
  dsimp only [Interaction.splitChernSimons, Interaction.coeffAt, constantForm] at h0
  simp only [hw, doublePairing_lie_basis, hh, ← Finset.mul_sum, ← Int.cast_sum] at h0
  have h1 := Int.cast_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (by norm_num))
  exact doubleLoopSum_ne_zero h1

/-- The 3-sphere as a polarised manifold without boundary. -/
def threeSphere : PolarisedManifold 2 where
  M := (BordismB.sphere 2).carrier
  orientation := (BordismB.sphere 2).orientation
  N := (BordismB.ClosedOrientedManifold.empty 2).carrier
  boundaryOrientation := (BordismB.ClosedOrientedManifold.empty 2).orientation
  incl := (BordismB.sphere 2).outEnd
  smooth_incl := (BordismB.sphere 2).contMDiff_outEnd
  isBoundary := BordismB.isBoundary_outEnd_of_empty (BordismB.sphere 2)
  aPart := Set.univ
  isClopen_aPart := isClopen_univ

/-- **Split Chern–Simons theory of the double of the affine line is none of the theories**,
whatever gauge-fixing data and constants go with it. -/
theorem not_isBFOrSplitChernSimons_double
    (S : ∀ P : PolarisedManifold 2, Set (ResidualSpace P)) (Z : Set (LaurentSeries ℂ)) :
    ¬ IsBFOrSplitChernSimons (fun P : PolarisedManifold 2 =>
      Interaction.splitChernSimons P.M doublePairing doubleBasis) S Z := fun h =>
  have : Nonempty threeSphere.M := BordismB.nonempty_sphere_carrier 2
  not_isUnimodular_splitChernSimons_double (isUnimodular_of_isBFOrSplitChernSimons h threeSphere)

end QuantisationTheory.BVBFV

end
