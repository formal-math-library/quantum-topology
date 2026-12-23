/-
The polarization of the root lattice form, read on the integrable highest weight modules.
-/
import Mathlib.Algebra.Field.GeomSum
import Canon.Lemmas.Crystal.Loop.Polarization
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice

/-!
# The form of the grand loop on `V(λ)`

The form `QuantumGroup.IntegrableModule.RootForm.polarization C n` is built on the root lattice form
of `V(λ)`. Here its laws are stated for the module over the quantum group with the torus `q ^ h`.

## Main results

* `Published3.QuantumCrystal.loopForm_F_smul`: the adjoint of `F_i` is `q_i⁻¹ t_i E_i`.
* `Published3.QuantumCrystal.eq_loopForm`: the form is determined by this law, its symmetry and
  its value `1` on the highest weight vector.
* `Published3.QuantumCrystal.loopForm_F_vector`: the value on `F_i u_λ`.
-/

namespace Published3.QuantumCrystal

open _root_.QuantumGroup IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The element `q_i⁻¹ t_i E_i` of the quantum group with the torus `q ^ h` acts on `V(lam)` as the
operator `q_i⁻¹ K_i E_i` of the root lattice form. -/
theorem smul_K_E_smul (i : I) (y : IntegrableModule W lam hlam) :
    ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum
            (W.torusDatum.root i) •
          Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i • y =
      RootForm.opG C (labels W lam) i y := by
  rw [E_smul]
  refine congrArg (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • ·) ((K_smul W lam hlam _ _).trans ?_)
  exact DFunLike.congr_fun (opTorus_root C _ W.torusDatum (eval_torus_root W lam hlam) i) _

/-- The form of the grand loop as a bilinear form on `V(lam)`. -/
noncomputable def loopForm : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam) :=
  RootForm.polarization C (labels W lam)

/-- `(F_i x, y) = (x, q_i⁻¹ t_i E_i y)`. -/
theorem loopForm_F_smul (i : I) (x y : IntegrableModule W lam hlam) :
    loopForm W lam hlam
        (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i • x) y =
      loopForm W lam hlam x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum
            (W.torusDatum.root i) •
          Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i • y) := by
  rw [smul_K_E_smul, F_smul]
  exact RootForm.polarization_opF C (labels W lam) i x y

/-- The form is symmetric. -/
theorem loopForm_symm (x y : IntegrableModule W lam hlam) :
    loopForm W lam hlam x y = loopForm W lam hlam y x :=
  RootForm.polarization_symm C (labels W lam) x y

/-- The form is `1` on the highest weight vector. -/
theorem loopForm_vector :
    loopForm W lam hlam (vector W lam hlam) (vector W lam hlam) = 1 :=
  RootForm.polarization_vector C (labels W lam)

/-- The form is determined by its symmetry, its value `1` on the highest weight vector and the
adjoint of `F_i`. -/
theorem eq_loopForm {B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam)}
    (hsymm : ∀ x y, B x y = B y x) (hv : B (vector W lam hlam) (vector W lam hlam) = 1)
    (hF : ∀ (i : I) (x y : IntegrableModule W lam hlam),
      B (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i • x) y =
        B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum
              (W.torusDatum.root i) •
            Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i • y)) :
    B = loopForm W lam hlam := by
  refine RootForm.eq_polarization C (labels W lam) B hsymm hv
    fun i (x y : IntegrableModule W lam hlam) => ?_
  have h1 := hF i x y
  rwa [smul_K_E_smul, F_smul] at h1

/-- The value on `F_i u_lam` is `1 + q_i² + ⋯ + q_i^(2 (n - 1))`, with `n = ⟨h_i, lam⟩`. -/
theorem loopForm_F_vector (i : I) :
    loopForm W lam hlam
        (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i •
          vector W lam hlam)
        (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i •
          vector W lam hlam) =
      ∑ k ∈ Finset.range (W.coroot i lam).toNat, ((RatFunc.X : RatFunc ℚ) ^ (2 * C.d i)) ^ k := by
  have h1 := RootForm.opG_opF C (labels W lam) i i (vector_mem_weightSpace C (labels W lam))
  rw [RootForm.opG_vector, map_zero, smul_zero, zero_add, if_pos rfl] at h1
  have h2 : RootForm.polarization C (labels W lam) (Carrier.vector C (labels W lam))
      (RootForm.polarScalar C (labels W lam) i 0 • Carrier.vector C (labels W lam)) =
        RootForm.polarScalar C (labels W lam) i 0 := by
    rw [map_smul, smul_eq_mul]
    exact (congrArg _ (RootForm.polarization_vector C _)).trans (mul_one _)
  rw [F_smul]
  refine (RootForm.polarization_opF C (labels W lam) i _ _).trans
    ((congrArg (RootForm.polarization C (labels W lam) _) h1).trans (h2.trans ?_))
  have hd : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hd2 : (RatFunc.X : RatFunc ℚ) ^ (2 * C.d i) ≠ 1 :=
    LusztigFree.X_pow_ne_one (mul_ne_zero two_ne_zero (C.d_pos i).ne')
  rw [geom_sum_eq hd2, RootForm.polarScalar, Finsupp.sum_zero_index, sub_zero, ← pow_mul,
    show 2 * ((C.d i : ℤ) * labels W lam i) = ((2 * C.d i * (W.coroot i lam).toNat : ℕ) : ℤ) by
      rw [labels]; push_cast; ring, zpow_natCast, eq_div_iff (sub_ne_zero.mpr hd2)]
  have hd3 : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2 - 1 ≠ 0 := by
    rwa [← pow_mul, mul_comm, sub_ne_zero]
  field_simp
  rw [mul_comm 2 (C.d i), pow_mul _ (C.d i) 2, mul_comm]

end Published3.QuantumCrystal
