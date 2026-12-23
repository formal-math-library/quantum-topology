import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.AtAll
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Graded
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Permute
import Canon.Lemmas.TensorCat.VecG.CoendModels
import Canon.TensorCat.CoendTwist

/-!
# The operators of the coend for the toric code

The coend of the toric code over the field with three elements has the basis `e_(p, q)` for `p` and
`q` in `ℤ/2`. The Fourier transform of the second coordinate conjugates the twist of the coend, its
conjugate under the quantum Fourier transform and the twist of the inner strands of two factors to
permutations of the basis.

## Main definitions

* `StatementNotions.toricThree`, `StatementNotions.toricCoend`: the toric code and its coend.
* `StatementNotions.toricFourier`: the quantum Fourier transform.
* `StatementNotions.toricHalf`: the Fourier transform of the second coordinate.
* `StatementNotions.toricCoordinates`: the basis of the tensor powers of the coend.

## Main results

* `StatementNotions.atFactor_twist_toric`, `StatementNotions.atFactor_fourier_toric`,
  `StatementNotions.atPair_join_toric`: the operators as permutations.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology BraidRep Function
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace StatementNotions

open TensorCat TensorCat.VecG

/-- The toric code over the field with three elements. -/
abbrev toricThree : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 3)ˣ :=
  toricCocycle (ZMod 3)

/-- The coend of the toric code. -/
abbrev toricCoend : VecG (ZMod 3) (toCocycle toricThree) :=
  coendObj (ZMod 3) (toCocycle toricThree)

/-- The associator of the toric code is trivial. -/
theorem toricThree_assoc :
    ∀ a b c : Multiplicative (ZMod 2 × ZMod 2), (toCocycle toricThree).1 a b c = 1 :=
  fun _ _ _ => rfl

/-- All degrees of the coend are trivial. -/
theorem deg_toricCoend (x : toricCoend.ι) : toricCoend.deg x = 1 := rfl

section Matrices

/-- The matrices of the endomorphisms of the coend. -/
abbrev ToricMatrix : Type :=
  Matrix (Multiplicative (ZMod 2 × ZMod 2)) (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 3)

/-- The automorphism of the coend with a given invertible matrix. -/
def toricIso (M N : ToricMatrix) (h : M * N = 1) : toricCoend ≅ toricCoend where
  hom := ofMat M fun _ _ h => absurd rfl h
  inv := ofMat N fun _ _ h => absurd rfl h
  hom_inv_id := hom_ext fun x y => congrFun (congrFun h x) y
  inv_hom_id := hom_ext fun x y => congrFun (congrFun (mul_eq_one_comm.1 h : N * M = 1) x) y

/-- The sign `(-1) ^ x`. -/
def toricSign (x : ZMod 2) : ZMod 3 := if x = 0 then 1 else -1

/-- The matrix of a map of the basis. -/
def moveMatrix (τ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) : ToricMatrix :=
  .of fun x y => if y.toAdd = τ x.toAdd then 1 else 0

/-- The matrix of the quantum Fourier transform. -/
def fourierMatrix : ToricMatrix :=
  .of fun x y => toricSign (x.toAdd.1 * y.toAdd.2 + y.toAdd.1 * x.toAdd.2)

/-- The matrix of the twist. -/
def twistMatrix : ToricMatrix :=
  .of fun x y => if x = y then toricSign (x.toAdd.1 * x.toAdd.2) else 0

/-- The Fourier matrix of the second coordinate. -/
def halfMatrix : ToricMatrix :=
  .of fun x y => if x.toAdd.1 = y.toAdd.1 then toricSign (x.toAdd.2 * y.toAdd.2) else 0

/-- The relations of the matrices. -/
theorem toric_relations :
    fourierMatrix * fourierMatrix = 1 ∧ halfMatrix * -halfMatrix = 1 ∧
      twistMatrix * halfMatrix = halfMatrix * moveMatrix (fun x => (x.1, x.2 + x.1)) ∧
      fourierMatrix * twistMatrix * fourierMatrix * halfMatrix =
        halfMatrix * moveMatrix (fun x => (x.1 + x.2, x.2)) := by
  decide

/-- The map `(p, q), (p', q') ↦ (p, q + p + p'), (p', q' + p + p')`. -/
def joinMap (x : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2)) :
    Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) :=
  (.ofAdd (x.1.toAdd.1, x.1.toAdd.2 + (x.1.toAdd.1 + x.2.toAdd.1)),
    .ofAdd (x.2.toAdd.1, x.2.toAdd.2 + (x.1.toAdd.1 + x.2.toAdd.1)))

/-- It is an involution. -/
theorem joinMap_involutive : Involutive joinMap := by
  change ∀ x, joinMap (joinMap x) = x
  decide

/-- The relation of the matrices for two factors. -/
theorem toric_join (x y : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2)) :
    toricSign (x.1.toAdd.1 * x.2.toAdd.2 + x.2.toAdd.1 * x.1.toAdd.2) *
      (toricSign (x.1.toAdd.1 * x.1.toAdd.2) * halfMatrix x.1 y.1 *
        (toricSign (x.2.toAdd.1 * x.2.toAdd.2) * halfMatrix x.2 y.2)) =
      halfMatrix x.1 (joinMap y).1 * halfMatrix x.2 (joinMap y).2 := by
  revert x y
  decide

end Matrices

section Coend

/-- The signs of the toric code. -/
theorem coe_zsign (x : ZMod 2) : ((zsign (ZMod 3) x : (ZMod 3)ˣ) : ZMod 3) = toricSign x := by
  unfold zsign toricSign
  split_ifs <;> rfl

/-- The braiding of the toric code. -/
theorem coe_braid_toricThree (x y : Multiplicative (ZMod 2 × ZMod 2)) :
    ((toricThree.1.2 x y : (ZMod 3)ˣ) : ZMod 3) = toricSign (x.toAdd.1 * y.toAdd.2) := by
  rw [toricCocycle_braid, coe_zsign]

/-- The quantum Fourier transform of the integral `∑ e_x`. -/
def toricFourier : toricCoend ≅ toricCoend :=
  toricIso fourierMatrix fourierMatrix toric_relations.1

/-- It is the quantum Fourier transform. -/
theorem toricFourier_hom : toricFourier.hom =
    sTransformMinus (𝟭 _) (isCoendCounit_coendCounit toricThree_assoc)
      (isCoendMonodromy_coendMonodromyIso toricThree_assoc) (coendUniform toricThree 1) :=
  hom_ext fun (x : Multiplicative (ZMod 2 × ZMod 2)) y => by
    refine Eq.trans ?_ (mat_sTransformMinus toricThree_assoc 1 x y).symm
    rw [one_mul, pairingScalar_toricCocycle, coe_zsign]
    rfl

/-- The Fourier transform of the second coordinate. -/
def toricHalf : toricCoend ≅ toricCoend :=
  toricIso halfMatrix (-halfMatrix) toric_relations.2.1

/-- The automorphism `e_(p, q) ↦ e_(p, q + p)`. -/
def toricShearSnd : toricCoend ≅ toricCoend :=
  toricIso (moveMatrix fun x => (x.1, x.2 + x.1)) (moveMatrix fun x => (x.1, x.2 + x.1)) (by decide)

/-- The automorphism `e_(p, q) ↦ e_(p + q, q)`. -/
def toricShearFst : toricCoend ≅ toricCoend :=
  toricIso (moveMatrix fun x => (x.1 + x.2, x.2)) (moveMatrix fun x => (x.1 + x.2, x.2)) (by decide)

/-- The automorphism of the permutation `joinMap` of the basis. -/
def toricJoin : toricCoend ⊗ toricCoend ≅ toricCoend ⊗ toricCoend :=
  monoIso (X := toricCoend ⊗ toricCoend) (Y := toricCoend ⊗ toricCoend)
    joinMap_involutive.toPerm (fun _ => rfl) fun _ => 1

/-- The matrix of the twist of the coend. -/
theorem mat_coendTwistIso_toric : mat (coendTwistIso toricThree).hom = twistMatrix := by
  ext x y
  exact if_congr Iff.rfl (coe_braid_toricThree x x) rfl

/-- The Fourier transform of the second coordinate conjugates the twist to a permutation. -/
theorem twist_trans_toricHalf :
    coendTwistIso toricThree ≪≫ toricHalf = toricHalf ≪≫ toricShearSnd := by
  ext1
  apply mat_injective
  rw [Iso.trans_hom, Iso.trans_hom, mat_comp, mat_comp, mat_coendTwistIso_toric]
  exact toric_relations.2.2.1

/-- It conjugates the Fourier conjugate of the twist to a permutation. -/
theorem fourier_twist_trans_toricHalf :
    (toricFourier ≪≫ coendTwistIso toricThree ≪≫ toricFourier.symm) ≪≫ toricHalf =
      toricHalf ≪≫ toricShearFst := by
  ext1
  apply mat_injective
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, mat_comp, mat_comp, mat_comp,
    mat_comp, mat_coendTwistIso_toric, ← Matrix.mul_assoc]
  exact toric_relations.2.2.2

/-- It conjugates the twist of the inner strands of two factors to a permutation. -/
theorem join_trans_toricHalf :
    (coendMonodromyIso toricThree ≪≫ (coendTwistIso toricThree ⊗ᵢ coendTwistIso toricThree)) ≪≫
      (toricHalf ⊗ᵢ toricHalf) = (toricHalf ⊗ᵢ toricHalf) ≪≫ toricJoin := by
  ext1
  refine hom_ext fun x y => Eq.trans ?_ ((toric_join x y).trans
    ((mat_comp_mono (toricHalf.hom ⊗ₘ toricHalf.hom) _ (fun _ => rfl) _ x y).trans
      (mul_one _)).symm)
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, tensorIso_hom, tensorIso_hom,
    tensorHom_comp_tensorHom, coendMonodromyIso, monoIso_hom, mat_mono_comp, mat_tensorHom,
    coendTwistIso, monoIso_hom, mat_mono_comp, mat_mono_comp]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) (congrArg (· * _) ?_) (congrArg (· * _) ?_))
  · exact (congrArg Units.val (pairingScalar_toricCocycle _ _)).trans (coe_zsign _)
  · exact coe_braid_toricThree _ _
  · exact coe_braid_toricThree _ _

end Coend

/-- The basis vectors of the tensor powers of the coend. -/
def toricCoordinates (n : ℕ) : (tensorPow toricCoend n).ι ≃ (Fin n → ZMod 2 × ZMod 2) :=
  (factors toricCoend n).trans (Equiv.piCongrRight fun _ => Multiplicative.toAdd)

variable {n : ℕ}

/-- The twist in one factor. -/
theorem atFactor_twist_toric {i : Fin n} {σ : Equiv.Perm (tensorPow toricCoend n).ι}
    (hσ : ∀ p, toricCoordinates n (σ p) = update (toricCoordinates n p) i
      ((toricCoordinates n p i).1, (toricCoordinates n p i).2 + (toricCoordinates n p i).1)) :
    atFactor (coendTwistIso toricThree) n i ≪≫ atAll toricHalf n =
      atAll toricHalf n ≪≫ permute deg_toricCoend σ :=
  (atFactor_trans_atAll twist_trans_toricHalf n i).trans (congrArg (atAll toricHalf n ≪≫ ·)
    (atFactor_eq_permute (f := toricShearSnd) (τ := fun x => (x.1, x.2 + x.1)) deg_toricCoend
      (fun _ _ => rfl) hσ))

/-- The Fourier conjugate of the twist in one factor. -/
theorem atFactor_fourier_toric {i : Fin n} {σ : Equiv.Perm (tensorPow toricCoend n).ι}
    (hσ : ∀ p, toricCoordinates n (σ p) = update (toricCoordinates n p) i
      ((toricCoordinates n p i).1 + (toricCoordinates n p i).2, (toricCoordinates n p i).2)) :
    atFactor (toricFourier ≪≫ coendTwistIso toricThree ≪≫ toricFourier.symm) n i ≪≫
      atAll toricHalf n = atAll toricHalf n ≪≫ permute deg_toricCoend σ :=
  (atFactor_trans_atAll fourier_twist_trans_toricHalf n i).trans (congrArg (atAll toricHalf n ≪≫ ·)
    (atFactor_eq_permute (f := toricShearFst) (τ := fun x => (x.1 + x.2, x.2)) deg_toricCoend
      (fun _ _ => rfl) hσ))

/-- The twist of the inner strands of two neighbouring factors. -/
theorem atPair_join_toric {i : Fin n} {σ : Equiv.Perm (tensorPow toricCoend (n + 1)).ι}
    (hσ : ∀ p, toricCoordinates (n + 1) (σ p) =
      let x := toricCoordinates (n + 1) p i.castSucc
      let y := toricCoordinates (n + 1) p i.succ
      update (update (toricCoordinates (n + 1) p) i.castSucc (x.1, x.2 + (x.1 + y.1))) i.succ
        (y.1, y.2 + (x.1 + y.1))) :
    atPair (coendMonodromyIso toricThree ≪≫
      (coendTwistIso toricThree ⊗ᵢ coendTwistIso toricThree)) n i ≪≫ atAll toricHalf (n + 1) =
        atAll toricHalf (n + 1) ≪≫ permute deg_toricCoend σ :=
  (atPair_trans_atAll join_trans_toricHalf n i).trans (congrArg (atAll toricHalf (n + 1) ≪≫ ·)
    (atPair_eq_permute (f := toricJoin) (τ := joinMap) deg_toricCoend
      (fun _ _ => if_congr eq_comm rfl rfl) hσ))

end StatementNotions

end
