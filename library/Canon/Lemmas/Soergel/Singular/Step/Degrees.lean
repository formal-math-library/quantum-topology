import Canon.Lemmas.Soergel.Singular.Step.SourcePiece
import Canon.Lemmas.Soergel.Singular.Step.Target

/-!
# The degrees of the maps of the step

On homogeneous generators `Ψ1` and `Φ1` keep the degree, `Ψ2` raises it by
`2 i` and `Φ2` lowers it by `2 i`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.residue_mem`: a residue of a homogeneous polynomial is homogeneous.
* `Soergel.Singular.psiOne_free_mem`, `psiTwo_free_mem`, `phiOne_free_mem`, `phiTwo_free_mem`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

section Poly

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {𝒜 : ℤ → Submodule k R}

variable (𝒜) in
/-- The homogeneous polynomials of one degree. -/
def polyPiece (d : ℤ) : Submodule k R[X] where
  carrier := {F | IsHomogeneousPoly 𝒜 d F}
  add_mem' := IsHomogeneousPoly.add
  zero_mem' t := by simp
  smul_mem' r F hF t := by simpa using Submodule.smul_mem _ r (hF t)

theorem mem_polyPiece {d : ℤ} {F : R[X]} : F ∈ polyPiece 𝒜 d ↔ IsHomogeneousPoly 𝒜 d F := Iff.rfl

variable [SetLike.GradedMonoid 𝒜]

instance gradedMonoid_polyPiece : SetLike.GradedMonoid (polyPiece 𝒜) where
  one_mem := by
    show IsHomogeneousPoly 𝒜 0 (1 : R[X])
    simpa using IsHomogeneousPoly.X_pow (𝒜 := 𝒜) 0
  mul_mem _ _ _ _ hF hG := IsHomogeneousPoly.mul hF hG

theorem X_mem_polyPiece : (X : R[X]) ∈ polyPiece 𝒜 2 := by
  rw [mem_polyPiece]
  simpa using IsHomogeneousPoly.X_pow (𝒜 := 𝒜) 1

omit [SetLike.GradedMonoid 𝒜] in
/-- A homogeneous polynomial with its coefficients as constants. -/
theorem IsHomogeneousPoly.map_C {d : ℤ} {F : R[X]} (hF : IsHomogeneousPoly 𝒜 d F) :
    IsHomogeneousPoly (polyPiece 𝒜) d (F.map C) :=
  hF.map fun _ _ hr => IsHomogeneousPoly.C_of_mem hr

/-- **A residue of a homogeneous polynomial is homogeneous.** -/
theorem residue_mem {P f : R[X]} (hP : P.Monic)
    (hPhom : IsHomogeneousPoly 𝒜 (2 * P.natDegree) P) {d : ℤ} (hf : IsHomogeneousPoly 𝒜 d f) :
    residue P f ∈ 𝒜 (d - 2 * ((P.natDegree - 1 : ℕ) : ℤ)) := by
  rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [residue_C_mul, residue_apply]
  exact mem_of_eq (SetLike.GradedMul.mul_mem (hf n)
    (IsHomogeneousPoly.X_pow_modByMonic hP hPhom n (P.natDegree - 1))) (by ring)

theorem isHomogeneousPoly_one : IsHomogeneousPoly 𝒜 0 (1 : R[X]) := by
  simpa using IsHomogeneousPoly.X_pow (𝒜 := 𝒜) 0

end Poly

variable {k : Type} [CommRing k] {a c i : ℕ}

theorem isHomogeneousPoly_targetPoly {d : ℤ} {n : ℕ} {g : Fin n → SquareGen a (c + 1) i}
    (h : IsHomogeneousPoly (squarePiece k a (c + 1) i) d (squarePoly k a (c + 1) i g)) :
    IsHomogeneousPoly (targetPiece k a c i) d (targetPoly k g) :=
  h.map fun _ _ hx => algebraMap_mem_rootPiece _ hx

/-- A polynomial in the coefficients of a homogeneous monic polynomial. -/
theorem commonValue_mem {R : Type*} [CommRing R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
    [SetLike.GradedMonoid 𝒜] {n : ℕ} {Y : R[X]} (hY : IsHomogeneousPoly 𝒜 (2 * n) Y)
    {ξ : MvPolynomial (Fin n) k} {d : ℤ}
    (hξ : MvPolynomial.IsWeightedHomogeneous (fun r : Fin n => 2 * ((n : ℤ) - r)) ξ d) :
    commonValue k Y ξ ∈ 𝒜 d :=
  aeval_mem (g := fun r : Fin n => Y.coeff r) (fun r => mem_of_eq (hY r) (by ring)) hξ

variable {ξ : MvPolynomial (Fin i) k} {d : ℤ}

/-- `Ψ1` keeps the degree. -/
theorem psiOne_free_mem (hc : i ≤ c)
    (hξ : MvPolynomial.IsWeightedHomogeneous (fun r : Fin i => 2 * ((i : ℤ) - r)) ξ d) :
    psiOne hc (commonValue k (targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i)) ξ) ∈
      stepPiece k a c i (zeroRel k a c i) d := by
  rw [psiOne_free]
  exact commonValue_mem (isHomogeneousPoly_stepPoly _ fun _ => rfl) hξ

/-- `Φ1` keeps the degree. -/
theorem phiOne_free_mem (hc : i ≤ c) (m : ℕ)
    (hξ : MvPolynomial.IsWeightedHomogeneous (fun r : Fin i => 2 * ((i : ℤ) - r)) ξ d) :
    phiOne hc (stepBeta _ ^ m *
        commonValue k (stepPoly (zeroRel k a c i) SquareGen.common) ξ) ∈
      targetPiece k a c i (2 * m + d) := by
  rw [phiOne_free]
  have hY := isHomogeneousPoly_targetPoly (isHomogeneousPoly_squarePoly_common k
    (a := a) (b := c + 1) (i := i))
  have hB := isHomogeneousPoly_targetPoly (isHomogeneousPoly_squarePoly k a (c + 1) i
    (g := SquareGen.leftSecond) fun _ => rfl)
  have hC := isHomogeneousPoly_targetPoly (isHomogeneousPoly_squarePoly k a (c + 1) i
    (g := SquareGen.rightFirst) fun _ => rfl)
  have hγ : targetGamma k a c i ∈ targetPiece k a c i 2 := root_mem_rootPiece _
  nontriviality StepTarget k a c i
  have hn := (hasTop_targetPoly k
    (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) i)).natDegree_eq
  refine mem_of_eq (SetLike.GradedMul.mul_mem (commonValue_mem hY hξ)
    (residue_mem (hasTop_targetPoly k _).monic (by rw [hn]; exact hB)
      (((IsHomogeneousPoly.C_of_mem (hY.eval_mem hγ)).mul (hC.divByMonic_X_sub_C hγ)).mul
        (IsHomogeneousPoly.X_pow m)))) ?_
  rw [hn]
  push_cast [Nat.add_sub_cancel, Nat.cast_sub (show i ≤ c + 1 by omega)]
  ring

/-- `Ψ2` raises the degree by `2 i`. -/
theorem psiTwo_free_mem (ha : i < a) (hc : i ≤ c) {ξ : MvPolynomial (Fin (i + 1)) k}
    (hξ : MvPolynomial.IsWeightedHomogeneous
      (fun r : Fin (i + 1) => 2 * (((i + 1 : ℕ) : ℤ) - r)) ξ d) :
    psiTwo ha hc (commonValue k (targetPoly k
        (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))) ξ) ∈
      stepPiece k a c i (oneRel k a c i) (d + 2 * i) := by
  rw [psiTwo_free]
  nontriviality StepOne k a c i
  have hY := isHomogeneousPoly_stepPoly (oneRel k a c i) (g := SquareGen.common) fun _ => rfl
  have hB := isHomogeneousPoly_stepPoly (oneRel k a c i) (g := SquareGen.leftSecond) fun _ => rfl
  have hC := isHomogeneousPoly_stepPoly (oneRel k a c i) (g := SquareGen.rightFirst) fun _ => rfl
  have hG : HasTop (1 + (c - i)) (oneG : (StepOne k a c i)[X]) :=
    (hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)
  have hJ : IsHomogeneousPoly (polyPiece (stepPiece k a c i (oneRel k a c i)))
      (2 * (((i + 1 : ℕ) : ℤ))) (joinCommon (stepPoly (oneRel k a c i) SquareGen.common)) := by
    rw [show 2 * (((i + 1 : ℕ) : ℤ)) = 2 * (i : ℤ) + 2 by push_cast; ring]
    exact hY.map_C.mul (IsHomogeneousPoly.X_sub_C X_mem_polyPiece)
  refine mem_of_eq (residue_mem hG.monic ?_ (hB.mul (commonValue_mem hJ hξ))) ?_
  · rw [hG.natDegree_eq]
    intro t
    refine mem_of_eq (((IsHomogeneousPoly.X_sub_C (stepGamma_mem _)).mul hC) t) ?_
    push_cast [Nat.cast_sub hc]
    ring
  · rw [hG.natDegree_eq]
    push_cast [show 1 + (c - i) - 1 = c - i by omega, Nat.cast_sub hc]
    ring

/-- `Φ2` lowers the degree by `2 i`. -/
theorem phiTwo_free_mem (ha : i < a) (hc : i ≤ c) (m : ℕ)
    (hξ : MvPolynomial.IsWeightedHomogeneous (fun r : Fin i => 2 * ((i : ℤ) - r)) ξ d) :
    phiTwo ha hc (stepBeta _ ^ m *
        commonValue k (stepPoly (oneRel k a c i) SquareGen.common) ξ) ∈
      targetPiece k a c (i + 1) (2 * m + d - 2 * i) := by
  rw [phiTwo_free]
  nontriviality StepTarget k a c (i + 1)
  have hY := isHomogeneousPoly_targetPoly (isHomogeneousPoly_squarePoly_common k
    (a := a) (b := c + 1) (i := i + 1))
  have hB := isHomogeneousPoly_targetPoly (isHomogeneousPoly_squarePoly k a (c + 1) (i + 1)
    (g := SquareGen.leftSecond) fun _ => rfl)
  have hC := isHomogeneousPoly_targetPoly (isHomogeneousPoly_squarePoly k a (c + 1) (i + 1)
    (g := SquareGen.rightFirst) fun _ => rfl)
  have hγ : targetGamma k a c (i + 1) ∈ targetPiece k a c (i + 1) 2 := root_mem_rootPiece _
  have hD : IsHomogeneousPoly (polyPiece (targetPiece k a c (i + 1))) (2 * (i : ℤ))
      (divided (targetPoly k
        (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1)))) := by
    rw [show 2 * (i : ℤ) = 2 * ((i + 1 : ℕ) : ℤ) - 2 by push_cast; ring]
    exact hY.map_C.divByMonic_X_sub_C X_mem_polyPiece
  have hnY := (hasTop_targetPoly k
    (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))).natDegree_eq
  have hnB := (hasTop_targetPoly k
    (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) (i + 1))).natDegree_eq
  refine mem_of_eq (SetLike.GradedMul.mul_mem
    (residue_mem (hasTop_targetPoly k _).monic (by rw [hnY]; exact hY)
      (IsHomogeneousPoly.mul (commonValue_mem hD hξ) (hY.divByMonic_X_sub_C hγ)))
    (residue_mem (hasTop_targetPoly k _).monic (by rw [hnB]; exact hB)
      (hC.mul (IsHomogeneousPoly.X_pow m)))) ?_
  rw [hnY, hnB]
  push_cast [Nat.add_sub_cancel, Nat.cast_sub (show i ≤ c by omega),
    show c + 1 - (i + 1) = c - i by omega]
  ring

end Soergel.Singular
