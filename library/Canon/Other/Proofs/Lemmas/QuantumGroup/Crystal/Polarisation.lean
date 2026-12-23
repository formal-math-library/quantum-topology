import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Serre
import Canon.Other.Proofs.QuantumGroup.Crystal.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The polarisation of `V(λ)`

The symmetric bilinear form on `V(λ)` with `(v_λ, v_λ) = 1` for which `F i` is adjoint to
`q_i • E i * K i` and every `K γ` is self-adjoint, and the parts of fixed degree of `V(λ)`.

## Main definitions

* `Canon.QuantumGroup.adjointF`, `Canon.QuantumGroup.adjointHom`
* `Canon.QuantumGroup.polarisation`: the form.
* `Canon.QuantumGroup.degreeSpace`, `Canon.QuantumGroup.degreeWeight`,
  `Canon.QuantumGroup.degreePairing`
-/

noncomputable section

open MulOpposite

namespace Canon.QuantumGroup

open VermaModule

variable {I : Type*} (D : CartanDatum I)

/-- The adjoint `q_i • E i * K i` of `F i` for the polarisation. -/
def adjointF (i : I) : QuantumGroup D.rootLattice qVar :=
  ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (E i * Ki i)

lemma quantumSerre_op_adjointF {i j : I} (h : i ≠ j) :
    D.quantumSerre qVar (fun l => op (adjointF D l)) i j = 0 := by
  obtain ⟨z, m, hz⟩ := D.exists_quantumSerre_mul qVar
    (E (R := D.rootLattice) (q := qVar)) (Ki (R := D.rootLattice) (q := qVar)) i j
    (Ki_mul_E i i) (Ki_mul_E i j)
    (by rw [Ki_mul_E, D.symmetrizable i j |> fun e =>
      show (qVar ^ D.d j) ^ D.a j i = (qVar ^ D.d i) ^ D.a i j by
        rw [← zpow_natCast qVar (D.d i), ← zpow_natCast qVar (D.d j), ← zpow_mul, ← zpow_mul, e]])
    (by rw [Ki_eq, Ki_eq, K_comm])
  unfold adjointF
  rw [show (fun l => op (((qVar ^ D.d l : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      ((E l : QuantumGroup D.rootLattice qVar) * Ki l))) =
    fun l => ((qVar ^ D.d l : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      op ((E l : QuantumGroup D.rootLattice qVar) * Ki l) from rfl,
    D.quantumSerre_smul_family, D.quantumSerre_op, hz, quantumSerre_E h]
  simp

/-- The anti-homomorphism from `f` to the quantum group that sends `θ_i` to the adjoint of
`F i`. -/
def adjointHom : NegativeHalf D →ₐ[RatFunc ℚ] (QuantumGroup D.rootLattice qVar)ᵐᵒᵖ :=
  NegativeHalf.lift (fun i => op (adjointF D i)) fun _ _ h => quantumSerre_op_adjointF D h

@[simp] lemma adjointHom_theta (i : I) :
    adjointHom D (NegativeHalf.theta i) = op (adjointF D i) :=
  NegativeHalf.lift_theta _ _ i

variable (n : I → ℕ)

/-- The polarisation read on `f`, which is mapped onto `V(λ)` by `P ↦ P v_λ`. -/
def polarisationPullback : LinearMap.BilinForm (RatFunc ℚ) (NegativeHalf D) :=
  LinearMap.mk₂ (RatFunc ℚ)
    (fun x y => negativeHalfCounit (action D (fun l => (n l : ℤ)) (adjointHom D x).unop y))
    (fun x x' y => by simp) (fun c x y => by simp) (fun x y y' => by simp)
    (fun c x y => by simp)

variable {D n}

lemma polarisationPullback_apply (x y : NegativeHalf D) : polarisationPullback D n x y =
    negativeHalfCounit (action D (fun l => (n l : ℤ)) (adjointHom D x).unop y) := rfl

lemma polarisationPullback_one_left (y : NegativeHalf D) :
    polarisationPullback D n 1 y = negativeHalfCounit y := by
  simp [polarisationPullback_apply]

lemma polarisationPullback_theta_mul (i : I) (x y : NegativeHalf D) :
    polarisationPullback D n (NegativeHalf.theta i * x) y =
      polarisationPullback D n x (action D (fun l => (n l : ℤ)) (adjointF D i) y) := by
  simp [polarisationPullback_apply, Module.End.mul_apply]

lemma negativeHalfCounit_opK (γ : I →₀ ℤ) (y : NegativeHalf D) :
    negativeHalfCounit (opK D (fun l => (n l : ℤ)) γ y) =
      ((qVar ^ weightExp D (fun l => (n l : ℤ)) γ : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        negativeHalfCounit y := by
  induction y using NegativeHalf.induction_left with
  | one => simp [opK_one]
  | theta l x _ => simp [opK_mul, negativeHalfCounit]
  | add a b ha hb => simp [ha, hb, mul_add]
  | smul c a ha => simp only [map_smul, smul_eq_mul, ha]; ring

/-- Every `K γ` is self-adjoint. -/
lemma polarisationPullback_opK (γ : I →₀ ℤ) (x y : NegativeHalf D) :
    polarisationPullback D n (opK D (fun l => (n l : ℤ)) γ x) y =
      polarisationPullback D n x (opK D (fun l => (n l : ℤ)) γ y) := by
  induction x using NegativeHalf.induction_left generalizing y with
  | one => simp [opK_one, polarisationPullback_one_left, negativeHalfCounit_opK]
  | theta l x ih =>
    have h : (K γ : QuantumGroup D.rootLattice qVar) *
        ((E l : QuantumGroup D.rootLattice qVar) * Ki l) =
        ((qVar ^ ((D.d l : ℤ) * D.rootLattice.coroot l γ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          ((E l : QuantumGroup D.rootLattice qVar) * Ki l * K γ) := by
      rw [← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, Ki_eq, K_comm γ, ← mul_assoc]
    rw [opK_mul, map_smul, LinearMap.smul_apply, polarisationPullback_theta_mul, ih,
      polarisationPullback_theta_mul, ← action_K (n := fun l => (n l : ℤ)) γ,
      ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, adjointF,
      mul_smul_comm, smul_mul_assoc, h]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, rescaleExp]
    rw [← mul_assoc, mul_comm ((qVar ^ _ : (RatFunc ℚ)ˣ) : RatFunc ℚ), mul_assoc,
      ← mul_assoc ((qVar ^ (-_) : (RatFunc ℚ)ˣ) : RatFunc ℚ), ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_mul]
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => simp [ha]

open scoped Classical in
/-- The adjoint of `F i` past `F j`. -/
lemma adjointF_mul_F (i j : I) :
    adjointF D i * F j = (((qVar ^ D.d i) ^ (-D.a i j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (F j * adjointF D i) +
      if i = j then ((((qVar ^ D.d i) ^ (-1 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        commutatorScalar D i) • (Ki i * Ki i - 1) else 0 := by
  have hE : (E i : QuantumGroup D.rootLattice qVar) * F j =
      F j * E i + if i = j then commutatorScalar D i • (Ki i - K (-D.rootLattice.root i))
        else 0 := by
    split_ifs with h
    · subst h
      rw [commutatorScalar, ← E_mul_F_self]
      abel
    · rw [E_mul_F_of_ne h, add_zero]
  rw [adjointF, smul_mul_assoc, mul_assoc, Ki_mul_F, mul_smul_comm, ← mul_assoc, hE, add_mul,
    smul_add, smul_add, mul_assoc, smul_comm, mul_smul_comm]
  congr 1
  split_ifs with h
  · subst h
    rw [smul_mul_assoc, sub_mul, ← Ki_mul_K_neg (R := D.rootLattice) (q := qVar) i,
      Ki_eq, K_comm (-D.rootLattice.root i), smul_smul, smul_smul, D.a_self]
    congr 1
    rw [← Units.val_mul]
    congr 2
    rw [← zpow_one_add]
    norm_num
  · simp

open scoped Classical in
/-- The polarisation is symmetric in the sense of the defining adjunction. -/
lemma polarisationPullback_mul_theta (j : I) (x y : NegativeHalf D) :
    polarisationPullback D n x (NegativeHalf.theta j * y) =
      polarisationPullback D n (action D (fun l => (n l : ℤ)) (adjointF D j) x) y := by
  induction x using NegativeHalf.induction_left generalizing y with
  | one =>
    simp [polarisationPullback_one_left, negativeHalfCounit, adjointF, action_Ki,
      Module.End.mul_apply, opE_one]
  | theta i x ih =>
    have hswap (i j : I) (z : NegativeHalf D) :
        action D (fun l => (n l : ℤ)) (adjointF D i) (NegativeHalf.theta j * z) =
          (((qVar ^ D.d i) ^ (-D.a i j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
            (NegativeHalf.theta j * action D (fun l => (n l : ℤ)) (adjointF D i) z) +
          if i = j then ((((qVar ^ D.d i) ^ (-1 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
              commutatorScalar D i) •
            (opK D (fun l => (n l : ℤ)) (D.rootLattice.root i)
              (opK D (fun l => (n l : ℤ)) (D.rootLattice.root i) z) - z) else 0 := by
      rw [show NegativeHalf.theta j * z = action D (fun l => (n l : ℤ)) (F j) z by
          rw [action_F]; rfl,
        ← Module.End.mul_apply, ← map_mul, adjointF_mul_F, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, map_mul, Module.End.mul_apply, action_F]
      split_ifs <;> simp [opF, Ki_eq, Module.End.mul_apply]
    rw [polarisationPullback_theta_mul, hswap, hswap, map_add, map_add, LinearMap.add_apply,
      map_smul, map_smul, LinearMap.smul_apply, ih, polarisationPullback_theta_mul]
    congr 1
    · rw [← zpow_natCast qVar (D.d i), ← zpow_natCast qVar (D.d j), ← zpow_mul, ← zpow_mul,
        mul_neg, mul_neg, D.symmetrizable i j]
    · rcases eq_or_ne i j with rfl | h
      · simp [polarisationPullback_opK]
      · simp [h, h.symm]
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => simp [ha]

lemma polarisationPullback_comm (x y : NegativeHalf D) :
    polarisationPullback D n x y = polarisationPullback D n y x := by
  induction x using NegativeHalf.induction_left generalizing y with
  | one =>
    rw [polarisationPullback_one_left, polarisationPullback_apply]
    induction y using NegativeHalf.induction_left with
    | one => simp
    | theta l y _ =>
      simp [Module.End.mul_apply, adjointF, action_Ki, opE_one, negativeHalfCounit]
    | add a b ha hb => simp [ha, hb]
    | smul c a ha => simp [ha]
  | theta i x ih =>
    rw [polarisationPullback_theta_mul, polarisationPullback_mul_theta, ih]
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => simp [ha]

lemma polarisationPullback_eq_zero_of_mem {x : NegativeHalf D} (hx : x ∈ dominantKernel D n)
    (y : NegativeHalf D) : polarisationPullback D n x y = 0 := by
  rw [polarisationPullback_comm, polarisationPullback_apply]
  exact negativeHalfCounit_eq_zero (action_mem_dominantKernel _ hx)

lemma polarisationPullback_congr {x x' y y' : NegativeHalf D}
    (hx : projHighestWeight D n x = projHighestWeight D n x')
    (hy : projHighestWeight D n y = projHighestWeight D n y') :
    polarisationPullback D n x y = polarisationPullback D n x' y' := by
  have key {u u' : NegativeHalf D} (w : NegativeHalf D)
      (h : projHighestWeight D n u = projHighestWeight D n u') :
      polarisationPullback D n u w = polarisationPullback D n u' w := by
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
    exact polarisationPullback_eq_zero_of_mem
      ((projHighestWeight_eq_zero_iff _).1 (by rw [map_sub, h, sub_self])) w
  rw [key y hx, polarisationPullback_comm, key x' hy, polarisationPullback_comm]

/-- A preimage in `f` of a vector of `V(λ)`. -/
def polarisationLift (v : HighestWeightModule D n) : NegativeHalf D :=
  Function.surjInv projHighestWeight_surjective v

@[simp] lemma proj_polarisationLift (v : HighestWeightModule D n) :
    projHighestWeight D n (polarisationLift v) = v :=
  Function.surjInv_eq projHighestWeight_surjective v

variable (D n)

/-- The polarisation of `V(λ)`. -/
def polarisation : LinearMap.BilinForm (RatFunc ℚ) (HighestWeightModule D n) :=
  LinearMap.mk₂ (RatFunc ℚ)
    (fun v w => polarisationPullback D n (polarisationLift v) (polarisationLift w))
    (fun v v' w => by
      rw [← LinearMap.add_apply, ← map_add]
      exact polarisationPullback_congr (by simp) rfl)
    (fun c v w => by
      rw [← LinearMap.smul_apply, ← map_smul]
      exact polarisationPullback_congr (by simp) rfl)
    (fun v w w' => by
      rw [← map_add]
      exact polarisationPullback_congr rfl (by simp))
    (fun c v w => by
      rw [← map_smul]
      exact polarisationPullback_congr rfl (by simp))

/-- The part of `V(λ)` of degree `ν`: the `P v_λ` with `P` in `f_ν`. -/
def degreeSpace (ν : I →₀ ℕ) : Submodule (RatFunc ℚ) (HighestWeightModule D n) :=
  (NegativeHalf.weightSpace ν).map (projHighestWeight D n)

/-- The value at the coroot `h_j` of the weight of the part of degree `ν`. -/
def degreeWeight (ν : I →₀ ℕ) (j : I) : ℤ := n j - ν.sum fun l m => (m : ℤ) * D.a j l

/-- The exponent `(λ, ν)` by which `K` passes `v_λ` to the degree `ν`. -/
def degreePairing (ν : I →₀ ℕ) : ℕ := ν.sum fun l m => D.d l * m * n l

variable {D n}

@[simp] lemma polarisation_proj (x y : NegativeHalf D) :
    polarisation D n (projHighestWeight D n x) (projHighestWeight D n y) =
      polarisationPullback D n x y :=
  polarisationPullback_congr (by simp) (by simp)

lemma polarisation_comm (v w : HighestWeightModule D n) :
    polarisation D n v w = polarisation D n w v :=
  polarisationPullback_comm _ _

@[simp] lemma polarisation_highestWeightVector :
    polarisation D n (highestWeightVector D n) (highestWeightVector D n) = 1 := by
  rw [← projHighestWeight_one, polarisation_proj, polarisationPullback_one_left, map_one]

lemma polarisation_F_smul (i : I) (v w : HighestWeightModule D n) :
    polarisation D n ((F i : QuantumGroup D.rootLattice qVar) • v) w =
      polarisation D n v (adjointF D i • w) := by
  obtain ⟨x, rfl⟩ := projHighestWeight_surjective v
  obtain ⟨y, rfl⟩ := projHighestWeight_surjective w
  rw [← projHighestWeight_theta_mul, ← projHighestWeight_action, polarisation_proj,
    polarisation_proj, polarisationPullback_theta_mul]

lemma polarisation_K_smul (γ : I →₀ ℤ) (v w : HighestWeightModule D n) :
    polarisation D n ((K γ : QuantumGroup D.rootLattice qVar) • v) w =
      polarisation D n v ((K γ : QuantumGroup D.rootLattice qVar) • w) := by
  obtain ⟨x, rfl⟩ := projHighestWeight_surjective v
  obtain ⟨y, rfl⟩ := projHighestWeight_surjective w
  rw [← projHighestWeight_opK, ← projHighestWeight_opK, polarisation_proj, polarisation_proj,
    polarisationPullback_opK]

end Canon.QuantumGroup

end
