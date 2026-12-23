import Canon.RingTheory.NoncommutativeTorus.Laurent
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Canon.Lemmas.Skein.QuantumTorusSymmetric
import Canon.Lemmas.Skein.QuantumTorusGroupAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases

/-!
# The Laurent polynomial model of the noncommutative torus: first results

The Laurent algebra `NoncommutativeTorus.LaurentAlgebra θ` is presented by two invertible
generators `l`, `m` with `l * m = t ^ 2 • (m * l)`, `t = exp (π i θ)`. It is identified here with
the twisted group algebra `Skein.QuantumTorus ℂ t Skein.detForm` of the lattice `ℤ × ℤ`, in which
the product of basis vectors is Rieffel's rule, and the basis, the multiplication rule of the
vectors `e p q` and the description of the `Θ`-invariant part are carried over.

## Main results

* `NoncommutativeTorus.parameter_surjective`: every nonzero complex number is a parameter.
* `NoncommutativeTorus.LaurentAlgebra.existsUnique_lift`: the universal property.
* `NoncommutativeTorus.LaurentAlgebra.equivQuantumTorus`: the isomorphism with the twisted group
  algebra of `ℤ × ℤ`, sending `e p q` to the basis vector of `(p, q)`.
* `NoncommutativeTorus.LaurentAlgebra.e_mul_e`: Rieffel's multiplication rule.
* `NoncommutativeTorus.LaurentAlgebra.basis`: the basis `e p q`.
* `NoncommutativeTorus.LaurentAlgebra.theta_e`: `Θ (e p q) = e (-p) (-q)`.
* `NoncommutativeTorus.LaurentAlgebra.invariantSubalgebra_toSubmodule`: the `Θ`-invariant part
  is spanned by the noncommutative cosines.
-/

namespace NoncommutativeTorus

/-! ### The parameter -/

/-- The parameter is not zero. -/
theorem parameter_ne_zero (θ : ℂ) : parameter θ ≠ 0 :=
  Complex.exp_ne_zero _

/-- At `θ = 0` the parameter is `1`. -/
theorem parameter_zero : parameter 0 = 1 := by
  simp [parameter]

/-- At `θ = 1` the parameter is `-1`. -/
theorem parameter_one : parameter 1 = -1 := by
  simp [parameter, Complex.exp_pi_mul_I]

/-- The parameter turns sums into products. -/
theorem parameter_add (θ θ' : ℂ) : parameter (θ + θ') = parameter θ * parameter θ' := by
  rw [parameter, mul_add, Complex.exp_add]
  rfl

/-- The square of the parameter is `exp (2 π i θ)`. -/
theorem parameter_sq (θ : ℂ) : parameter θ ^ 2 = Complex.exp (2 * Real.pi * Complex.I * θ) := by
  rw [parameter, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The commutation factor is the square of the parameter. -/
theorem commFactor_eq_sq (θ : ℂ) : commFactor θ = parameter θ ^ 2 :=
  rfl

/-- The commutation factor is `exp (2 π i θ)`. -/
theorem commFactor_eq_exp (θ : ℂ) :
    commFactor θ = Complex.exp (2 * Real.pi * Complex.I * θ) :=
  parameter_sq θ

/-- At `θ = 1 / 2` the parameter is `i`. -/
theorem parameter_half : parameter (1 / 2) = Complex.I := by
  rw [parameter, show (Real.pi : ℂ) * Complex.I * (1 / 2) = (Real.pi : ℂ) / 2 * Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

/-- Every nonzero complex number is the parameter of some `θ`. -/
theorem parameter_surjective {z : ℂ} (hz : z ≠ 0) : ∃ θ : ℂ, parameter θ = z := by
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  refine ⟨Complex.log z / (Real.pi * Complex.I), ?_⟩
  rw [parameter, mul_div_cancel₀ _ hpi, Complex.exp_log hz]

/-- For real `θ` the parameter has absolute value `1`. -/
theorem norm_parameter_ofReal (x : ℝ) : ‖parameter x‖ = 1 := by
  rw [parameter, show (Real.pi : ℂ) * Complex.I * x = ((Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The parameter, as a unit of the complex numbers. -/
noncomputable def parameterUnit (θ : ℂ) : ℂˣ :=
  Units.mk0 (parameter θ) (parameter_ne_zero θ)

/-- The value of the parameter as a unit. -/
theorem coe_parameterUnit (θ : ℂ) : (parameterUnit θ : ℂ) = parameter θ :=
  rfl

/-- Integer powers of the parameter as a unit. -/
theorem coe_parameterUnit_zpow (θ : ℂ) (n : ℤ) :
    ((parameterUnit θ ^ n : ℂˣ) : ℂ) = parameter θ ^ n := by
  rw [Units.val_zpow_eq_zpow_val, coe_parameterUnit]

namespace LaurentAlgebra

/-! ### The generators and the universal property -/

/-- `l * l⁻¹ = 1`. -/
theorem l_mul_lInv (θ : ℂ) : l θ * lInv θ = 1 :=
  (lUnit θ).mul_inv

/-- `l⁻¹ * l = 1`. -/
theorem lInv_mul_l (θ : ℂ) : lInv θ * l θ = 1 :=
  (lUnit θ).inv_mul

/-- `m * m⁻¹ = 1`. -/
theorem m_mul_mInv (θ : ℂ) : m θ * mInv θ = 1 :=
  (mUnit θ).mul_inv

/-- `m⁻¹ * m = 1`. -/
theorem mInv_mul_m (θ : ℂ) : mInv θ * m θ = 1 :=
  (mUnit θ).inv_mul

/-- The relation of the generators, with the square of the parameter:
`l * m = t ^ 2 • (m * l)`. -/
theorem l_mul_m_eq_sq_smul (θ : ℂ) : l θ * m θ = parameter θ ^ 2 • (m θ * l θ) :=
  l_mul_m θ

/-- The unit `lUnit` is the generator `l`. -/
theorem coe_lUnit (θ : ℂ) : (lUnit θ : LaurentAlgebra θ) = l θ :=
  rfl

/-- The unit `mUnit` is the generator `m`. -/
theorem coe_mUnit (θ : ℂ) : (mUnit θ : LaurentAlgebra θ) = m θ :=
  rfl

/-- The inverse of the unit `lUnit` is the generator `lInv`. -/
theorem coe_lUnit_inv (θ : ℂ) : (((lUnit θ)⁻¹ : (LaurentAlgebra θ)ˣ) : LaurentAlgebra θ) = lInv θ :=
  rfl

/-- The inverse of the unit `mUnit` is the generator `mInv`. -/
theorem coe_mUnit_inv (θ : ℂ) : (((mUnit θ)⁻¹ : (LaurentAlgebra θ)ˣ) : LaurentAlgebra θ) = mInv θ :=
  rfl

section Lift

variable {θ : ℂ} {B : Type*} [Ring B] [Algebra ℂ B]

/-- The value of `lift` on the class of an element `g` of the free group: the image of `g`
under the group map that sends the two letters to `L` and `M`. -/
theorem lift_unitOf (L M : Bˣ) (h : (L : B) * M = commFactor θ • ((M : B) * L))
    (g : FreeGroup (Fin 2)) : lift θ L M h (unitOf θ g) = FreeGroup.lift ![L, M] g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (by simp)

/-- `lift θ L M` sends `l` to `L`. -/
@[simp]
theorem lift_l (L M : Bˣ) (h : (L : B) * M = commFactor θ • ((M : B) * L)) :
    lift θ L M h (l θ) = L := by
  rw [l, lUnit, lift_unitOf]
  simp

/-- `lift θ L M` sends `l⁻¹` to `L⁻¹`. -/
@[simp]
theorem lift_lInv (L M : Bˣ) (h : (L : B) * M = commFactor θ • ((M : B) * L)) :
    lift θ L M h (lInv θ) = ↑L⁻¹ := by
  rw [lInv, lUnit, ← map_inv, lift_unitOf]
  simp

/-- `lift θ L M` sends `m` to `M`. -/
@[simp]
theorem lift_m (L M : Bˣ) (h : (L : B) * M = commFactor θ • ((M : B) * L)) :
    lift θ L M h (m θ) = M := by
  rw [m, mUnit, lift_unitOf]
  simp

/-- `lift θ L M` sends `m⁻¹` to `M⁻¹`. -/
@[simp]
theorem lift_mInv (L M : Bˣ) (h : (L : B) * M = commFactor θ • ((M : B) * L)) :
    lift θ L M h (mInv θ) = ↑M⁻¹ := by
  rw [mInv, mUnit, ← map_inv, lift_unitOf]
  simp

/-- Algebra maps out of the Laurent algebra are determined by their values on `l` and `m`. -/
theorem algHom_ext {f g : LaurentAlgebra θ →ₐ[ℂ] B} (hl : f (l θ) = g (l θ))
    (hm : f (m θ) = g (m θ)) : f = g := by
  refine RingQuot.ringQuot_ext' ℂ f g
    (MonoidAlgebra.algHom_ext' (FreeGroup.ext_hom _ _ fun i => ?_) (Subsingleton.elim _ _))
  fin_cases i
  · exact hl
  · exact hm

/-- The universal property of the Laurent algebra: for units `L`, `M` of a complex algebra with
`L * M = t ^ 2 • (M * L)` there is exactly one algebra map sending `l` to `L` and `m` to `M`. -/
theorem existsUnique_lift (L M : Bˣ) (h : (L : B) * M = commFactor θ • ((M : B) * L)) :
    ∃! φ : LaurentAlgebra θ →ₐ[ℂ] B, φ (l θ) = L ∧ φ (m θ) = M :=
  ⟨lift θ L M h, ⟨lift_l L M h, lift_m L M h⟩, fun _ hφ =>
    algHom_ext (hφ.1.trans (lift_l L M h).symm) (hφ.2.trans (lift_m L M h).symm)⟩

end Lift

/-! ### Comparison with the twisted group algebra of `ℤ × ℤ` -/

open Skein in
/-- In the twisted group algebra of `ℤ × ℤ` with the determinant form, the basis vectors of
`(1, 0)` and `(0, 1)` satisfy the relation of `l` and `m`. -/
theorem eUnit_mul_eUnit (θ : ℂ) :
    (QuantumTorus.eUnit (parameterUnit θ) detForm (1, 0) :
          QuantumTorus ℂ (parameterUnit θ) detForm) *
        QuantumTorus.eUnit (parameterUnit θ) detForm (0, 1) =
      commFactor θ •
        ((QuantumTorus.eUnit (parameterUnit θ) detForm (0, 1) :
            QuantumTorus ℂ (parameterUnit θ) detForm) *
          QuantumTorus.eUnit (parameterUnit θ) detForm (1, 0)) := by
  have h := QuantumTorus.l_mul_m (A := parameterUnit θ)
  rw [coe_parameterUnit_zpow] at h
  rw [commFactor_eq_sq]
  exact_mod_cast h

/-- The algebra map from the Laurent algebra to the twisted group algebra of `ℤ × ℤ` with the
determinant form, sending `l` and `m` to the basis vectors of `(1, 0)` and `(0, 1)`. -/
noncomputable def toQuantumTorus (θ : ℂ) :
    LaurentAlgebra θ →ₐ[ℂ] Skein.QuantumTorus ℂ (parameterUnit θ) Skein.detForm :=
  lift θ (Skein.QuantumTorus.eUnit (parameterUnit θ) Skein.detForm (1, 0))
    (Skein.QuantumTorus.eUnit (parameterUnit θ) Skein.detForm (0, 1)) (eUnit_mul_eUnit θ)

/-- The relation of `l` and `m`, with the parameter as a unit. -/
theorem lUnit_mul_mUnit (θ : ℂ) :
    (lUnit θ : LaurentAlgebra θ) * mUnit θ =
      ((parameterUnit θ ^ (2 : ℤ) : ℂˣ) : ℂ) • ((mUnit θ : LaurentAlgebra θ) * lUnit θ) := by
  have h := l_mul_m θ
  rw [commFactor_eq_sq] at h
  rw [coe_parameterUnit_zpow]
  exact_mod_cast h

/-- The algebra map from the twisted group algebra of `ℤ × ℤ` with the determinant form to the
Laurent algebra, sending the basis vector of `(p, q)` to `e p q`. -/
noncomputable def ofQuantumTorus (θ : ℂ) :
    Skein.QuantumTorus ℂ (parameterUnit θ) Skein.detForm →ₐ[ℂ] LaurentAlgebra θ :=
  Skein.QuantumTorus.liftLM (lUnit θ) (mUnit θ) (lUnit_mul_mUnit θ)

/-- `ofQuantumTorus` sends the basis vector of `(p, q)` to `e p q`. -/
theorem ofQuantumTorus_e (θ : ℂ) (p q : ℤ) :
    ofQuantumTorus θ (Skein.QuantumTorus.e (parameterUnit θ) Skein.detForm (p, q)) = e θ p q := by
  rw [ofQuantumTorus, Skein.QuantumTorus.liftLM_e, coe_parameterUnit_zpow, e, Units.val_mul]

/-- The Laurent algebra is the twisted group algebra of `ℤ × ℤ` with the determinant form: the
isomorphism sends `l`, `m` to the basis vectors of `(1, 0)`, `(0, 1)`. -/
noncomputable def equivQuantumTorus (θ : ℂ) :
    LaurentAlgebra θ ≃ₐ[ℂ] Skein.QuantumTorus ℂ (parameterUnit θ) Skein.detForm :=
  AlgEquiv.ofAlgHom (toQuantumTorus θ) (ofQuantumTorus θ)
    (Skein.QuantumTorus.algHom_ext_lm
      (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, ofQuantumTorus, Skein.QuantumTorus.liftLM_l,
          coe_lUnit, toQuantumTorus, lift_l, Skein.QuantumTorus.coe_eUnit])
      (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, ofQuantumTorus, Skein.QuantumTorus.liftLM_m,
          coe_mUnit, toQuantumTorus, lift_m, Skein.QuantumTorus.coe_eUnit]))
    (algHom_ext
      (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, toQuantumTorus, lift_l,
          Skein.QuantumTorus.coe_eUnit, ofQuantumTorus, Skein.QuantumTorus.liftLM_l, coe_lUnit])
      (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, toQuantumTorus, lift_m,
          Skein.QuantumTorus.coe_eUnit, ofQuantumTorus, Skein.QuantumTorus.liftLM_m, coe_mUnit]))

/-- The isomorphism with the twisted group algebra sends `l` to the basis vector of `(1, 0)`. -/
@[simp]
theorem equivQuantumTorus_l (θ : ℂ) :
    equivQuantumTorus θ (l θ) = Skein.QuantumTorus.e (parameterUnit θ) Skein.detForm (1, 0) :=
  lift_l _ _ _

/-- The isomorphism with the twisted group algebra sends `m` to the basis vector of `(0, 1)`. -/
@[simp]
theorem equivQuantumTorus_m (θ : ℂ) :
    equivQuantumTorus θ (m θ) = Skein.QuantumTorus.e (parameterUnit θ) Skein.detForm (0, 1) :=
  lift_m _ _ _

/-- The inverse of the isomorphism with the twisted group algebra sends the basis vector of
`(p, q)` to `e p q`. -/
@[simp]
theorem equivQuantumTorus_symm_e (θ : ℂ) (p q : ℤ) :
    (equivQuantumTorus θ).symm (Skein.QuantumTorus.e (parameterUnit θ) Skein.detForm (p, q)) =
      e θ p q :=
  ofQuantumTorus_e θ p q

/-- The isomorphism with the twisted group algebra sends `e p q` to the basis vector of
`(p, q)`. -/
@[simp]
theorem equivQuantumTorus_e (θ : ℂ) (p q : ℤ) :
    equivQuantumTorus θ (e θ p q) =
      Skein.QuantumTorus.e (parameterUnit θ) Skein.detForm (p, q) := by
  rw [← equivQuantumTorus_symm_e, AlgEquiv.apply_symm_apply]

/-! ### The vectors `e p q` -/

/-- Rieffel's multiplication rule: `e p q * e r s = t ^ (p * s - q * r) • e (p + r) (q + s)`. -/
theorem e_mul_e (θ : ℂ) (p q r s : ℤ) :
    e θ p q * e θ r s = parameter θ ^ (p * s - q * r) • e θ (p + r) (q + s) := by
  apply (equivQuantumTorus θ).injective
  rw [map_mul, map_smul, equivQuantumTorus_e, equivQuantumTorus_e, equivQuantumTorus_e,
    Skein.QuantumTorus.e_mul_e, coe_parameterUnit_zpow]
  rfl

/-- The vectors `e p q` are linearly independent. -/
theorem linearIndependent_e (θ : ℂ) :
    LinearIndependent ℂ fun a : ℤ × ℤ => e θ a.1 a.2 := by
  have h := (Skein.QuantumTorus.linearIndependent_e (R := ℂ) (q := parameterUnit θ)
    (ω := Skein.detForm)).map' (equivQuantumTorus θ).symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr (equivQuantumTorus θ).symm.injective)
  have hfun : (fun a : ℤ × ℤ => e θ a.1 a.2) = (equivQuantumTorus θ).symm.toLinearMap ∘
      Skein.QuantumTorus.e (parameterUnit θ) Skein.detForm :=
    funext fun a => (equivQuantumTorus_symm_e θ a.1 a.2).symm
  rw [hfun]
  exact h

/-- The vectors `e p q` span the Laurent algebra. -/
theorem span_e (θ : ℂ) : Submodule.span ℂ (Set.range fun a : ℤ × ℤ => e θ a.1 a.2) = ⊤ := by
  have hfun : (fun a : ℤ × ℤ => e θ a.1 a.2) = (equivQuantumTorus θ).symm.toLinearMap ∘
      Skein.QuantumTorus.e (parameterUnit θ) Skein.detForm :=
    funext fun a => (equivQuantumTorus_symm_e θ a.1 a.2).symm
  rw [hfun, Set.range_comp, Submodule.span_image, Skein.QuantumTorus.span_e, Submodule.map_top,
    LinearMap.range_eq_top]
  exact (equivQuantumTorus θ).symm.surjective

/-- The basis `e p q`, `(p, q) ∈ ℤ × ℤ`, of the Laurent algebra. -/
noncomputable def basis (θ : ℂ) : Module.Basis (ℤ × ℤ) ℂ (LaurentAlgebra θ) :=
  Module.Basis.mk (v := fun a : ℤ × ℤ => e θ a.1 a.2) (linearIndependent_e θ) (span_e θ).ge

/-- The basis vector of `(p, q)` is `e p q`. -/
@[simp]
theorem basis_apply (θ : ℂ) (a : ℤ × ℤ) : basis θ a = e θ a.1 a.2 := by
  rw [basis, Module.Basis.mk_apply]

/-- The vectors `e p q` are pairwise different. -/
theorem e_injective (θ : ℂ) : Function.Injective fun a : ℤ × ℤ => e θ a.1 a.2 :=
  (linearIndependent_e θ).injective

/-- The Laurent algebra is not the zero ring. -/
theorem nontrivial (θ : ℂ) : Nontrivial (LaurentAlgebra θ) :=
  ⟨⟨e θ 0 0, e θ 1 0, fun h => absurd (e_injective θ (a₁ := (0, 0)) (a₂ := (1, 0)) h) (by decide)⟩⟩

/-- `e 0 0 = 1`. -/
@[simp]
theorem e_zero_zero (θ : ℂ) : e θ 0 0 = 1 := by
  simp [e]

/-- `e 1 0 = l`. -/
@[simp]
theorem e_one_zero (θ : ℂ) : e θ 1 0 = l θ := by
  simp [e, coe_lUnit]

/-- `e 0 1 = m`. -/
@[simp]
theorem e_zero_one (θ : ℂ) : e θ 0 1 = m θ := by
  simp [e, coe_mUnit]

/-- `e (-1) 0 = l⁻¹`. -/
@[simp]
theorem e_neg_one_zero (θ : ℂ) : e θ (-1) 0 = lInv θ := by
  simp [e, coe_lUnit_inv]

/-- `e 0 (-1) = m⁻¹`. -/
@[simp]
theorem e_zero_neg_one (θ : ℂ) : e θ 0 (-1) = mInv θ := by
  simp [e, coe_mUnit_inv]

/-- `e 1 1 = t⁻¹ • (l * m)`. -/
theorem e_one_one (θ : ℂ) : e θ 1 1 = (parameter θ)⁻¹ • (l θ * m θ) := by
  simp [e, coe_lUnit, coe_mUnit]

/-- `l * m = t • e 1 1`. -/
theorem l_mul_m_eq (θ : ℂ) : l θ * m θ = parameter θ • e θ 1 1 := by
  rw [e_one_one, smul_smul, mul_inv_cancel₀ (parameter_ne_zero θ), one_smul]

/-- `m * l = t⁻¹ • e 1 1`. -/
theorem m_mul_l_eq (θ : ℂ) : m θ * l θ = (parameter θ)⁻¹ • e θ 1 1 := by
  have h := e_mul_e θ 0 1 1 0
  simpa using h

/-- The generators `l` and `m` do not commute unless `t ^ 2 = 1`. -/
theorem l_mul_m_ne {θ : ℂ} (h : parameter θ ^ 2 ≠ 1) : l θ * m θ ≠ m θ * l θ := by
  intro hc
  rw [l_mul_m_eq, m_mul_l_eq] at hc
  have h1 : (parameter θ - (parameter θ)⁻¹) • e θ 1 1 = 0 := by
    rw [sub_smul, hc, sub_self]
  have h2 : e θ 1 1 ≠ 0 := (linearIndependent_e θ).ne_zero (1, 1)
  have h3 : parameter θ - (parameter θ)⁻¹ = 0 := by
    rcases smul_eq_zero.mp h1 with h3 | h3
    · exact h3
    · exact absurd h3 h2
  apply h
  have h4 : parameter θ = (parameter θ)⁻¹ := sub_eq_zero.mp h3
  rw [pow_two]
  nth_rewrite 2 [h4]
  exact mul_inv_cancel₀ (parameter_ne_zero θ)

/-- The Laurent algebra is commutative when `t ^ 2 = 1`. -/
theorem mul_comm_of_sq_eq_one {θ : ℂ} (h : parameter θ ^ 2 = 1) (x y : LaurentAlgebra θ) :
    x * y = y * x := by
  have hu : parameterUnit θ ^ (2 : ℤ) = 1 := by
    apply Units.ext
    rw [coe_parameterUnit_zpow]
    exact_mod_cast h
  have hsymm : ∀ a b : ℤ × ℤ, parameterUnit θ ^ Skein.detForm a b =
      parameterUnit θ ^ Skein.detForm b a := by
    intro a b
    rw [Skein.detForm_swap a b, zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add, ← two_mul, zpow_mul,
      hu, one_zpow]
  apply (equivQuantumTorus θ).injective
  rw [map_mul, map_mul]
  exact Skein.QuantumTorus.mul_comm_of_symm hsymm _ _

/-! ### The endomorphism `Θ` and its invariant subalgebra -/

/-- `Θ l = l⁻¹`. -/
@[simp]
theorem theta_l (θ : ℂ) : theta θ (l θ) = lInv θ :=
  lift_l _ _ _

/-- `Θ m = m⁻¹`. -/
@[simp]
theorem theta_m (θ : ℂ) : theta θ (m θ) = mInv θ :=
  lift_m _ _ _

/-- `Θ l⁻¹ = l`. -/
@[simp]
theorem theta_lInv (θ : ℂ) : theta θ (lInv θ) = l θ :=
  (lift_lInv _ _ _).trans (by rw [inv_inv, coe_lUnit])

/-- `Θ m⁻¹ = m`. -/
@[simp]
theorem theta_mInv (θ : ℂ) : theta θ (mInv θ) = m θ :=
  (lift_mInv _ _ _).trans (by rw [inv_inv, coe_mUnit])

/-- Under the isomorphism with the twisted group algebra of `ℤ × ℤ`, the endomorphism `Θ` is the
involution `e a ↦ e (-a)`. -/
theorem equivQuantumTorus_theta (θ : ℂ) (x : LaurentAlgebra θ) :
    equivQuantumTorus θ (theta θ x) =
      Skein.QuantumTorus.sigma (parameterUnit θ) Skein.detForm (equivQuantumTorus θ x) := by
  have h : (equivQuantumTorus θ).toAlgHom.comp (theta θ) =
      (Skein.QuantumTorus.sigma (parameterUnit θ) Skein.detForm).toAlgHom.comp
        (equivQuantumTorus θ).toAlgHom := by
    apply algHom_ext
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
        AlgEquiv.toAlgHom_apply, theta_l, equivQuantumTorus_l, Skein.QuantumTorus.sigma_e,
        ← e_neg_one_zero, equivQuantumTorus_e]
      rfl
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
        AlgEquiv.toAlgHom_apply, theta_m, equivQuantumTorus_m, Skein.QuantumTorus.sigma_e,
        ← e_zero_neg_one, equivQuantumTorus_e]
      rfl
  exact congrArg (fun f => f x) h

/-- `Θ (e p q) = e (-p) (-q)`. -/
@[simp]
theorem theta_e (θ : ℂ) (p q : ℤ) : theta θ (e θ p q) = e θ (-p) (-q) := by
  apply (equivQuantumTorus θ).injective
  rw [equivQuantumTorus_theta, equivQuantumTorus_e, equivQuantumTorus_e,
    Skein.QuantumTorus.sigma_e]
  rfl

/-- `Θ` is an involution. -/
@[simp]
theorem theta_theta (θ : ℂ) (x : LaurentAlgebra θ) : theta θ (theta θ x) = x := by
  have h : (theta θ).comp (theta θ) = AlgHom.id ℂ (LaurentAlgebra θ) :=
    algHom_ext (by simp) (by simp)
  exact congrArg (fun f => f x) h

/-- `Θ` is bijective: it is an automorphism of the Laurent algebra. -/
theorem theta_bijective (θ : ℂ) : Function.Bijective (theta θ) :=
  Function.Involutive.bijective (theta_theta θ)

/-- An element lies in the `Θ`-invariant subalgebra exactly when `Θ` fixes it. -/
theorem mem_invariantSubalgebra {θ : ℂ} {x : LaurentAlgebra θ} :
    x ∈ invariantSubalgebra θ ↔ theta θ x = x :=
  Iff.rfl

/-- The noncommutative cosines are `Θ`-invariant. -/
theorem cosine_mem_invariantSubalgebra (θ : ℂ) (p q : ℤ) :
    cosine θ p q ∈ invariantSubalgebra θ := by
  rw [mem_invariantSubalgebra, cosine, map_add, theta_e, theta_e, neg_neg, neg_neg, add_comm]

/-- The isomorphism with the twisted group algebra of `ℤ × ℤ` sends the noncommutative cosine of
`(p, q)` to the symmetric element `e (p, q) + e (-p, -q)`. -/
theorem equivQuantumTorus_cosine (θ : ℂ) (p q : ℤ) :
    equivQuantumTorus θ (cosine θ p q) =
      (Skein.QuantumTorus.threaded (parameterUnit θ) Skein.detForm (p, q) :
        Skein.QuantumTorus ℂ (parameterUnit θ) Skein.detForm) := by
  rw [cosine, map_add, equivQuantumTorus_e, equivQuantumTorus_e, Skein.QuantumTorus.coe_threaded]
  rfl

/-- The isomorphism with the twisted group algebra of `ℤ × ℤ` carries the `Θ`-invariant
subalgebra onto the symmetric part. -/
theorem map_invariantSubalgebra (θ : ℂ) :
    (invariantSubalgebra θ).map (equivQuantumTorus θ).toAlgHom =
      Skein.QuantumTorus.symmetricSubalgebra (parameterUnit θ) Skein.detForm := by
  ext y
  rw [Subalgebra.mem_map, Skein.QuantumTorus.mem_symmetricSubalgebra]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [AlgEquiv.toAlgHom_apply, ← equivQuantumTorus_theta, mem_invariantSubalgebra.mp hx]
  · intro hy
    refine ⟨(equivQuantumTorus θ).symm y, ?_, by simp⟩
    rw [mem_invariantSubalgebra]
    apply (equivQuantumTorus θ).injective
    rw [equivQuantumTorus_theta, AlgEquiv.apply_symm_apply, hy]

/-- The `Θ`-invariant subalgebra is the linear span of the noncommutative cosines. -/
theorem invariantSubalgebra_toSubmodule (θ : ℂ) :
    Subalgebra.toSubmodule (invariantSubalgebra θ) =
      Submodule.span ℂ (Set.range fun a : ℤ × ℤ => cosine θ a.1 a.2) := by
  have h2 : ∀ a : ℤ × ℤ, a + a = 0 → a = 0 := by
    intro a ha
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  have hs := Skein.QuantumTorus.symmetricSubalgebra_toSubmodule_of_invertible
    (R := ℂ) (q := parameterUnit θ) (ω := Skein.detForm) h2
  have h1 : (Subalgebra.toSubmodule (invariantSubalgebra θ)).map
      (equivQuantumTorus θ).toLinearMap = Subalgebra.toSubmodule
        (Skein.QuantumTorus.symmetricSubalgebra (parameterUnit θ) Skein.detForm) := by
    rw [← map_invariantSubalgebra]
    rfl
  have hfun : (fun a : ℤ × ℤ => (Skein.QuantumTorus.threaded (parameterUnit θ) Skein.detForm a :
      Skein.QuantumTorus ℂ (parameterUnit θ) Skein.detForm)) =
      (equivQuantumTorus θ).toLinearMap ∘ fun a : ℤ × ℤ => cosine θ a.1 a.2 :=
    funext fun a => (equivQuantumTorus_cosine θ a.1 a.2).symm
  apply Submodule.map_injective_of_injective (f := (equivQuantumTorus θ).toLinearMap)
    (equivQuantumTorus θ).injective
  rw [h1, hs, Submodule.map_span, ← Set.range_comp, hfun]

/-- The product of two noncommutative cosines:
`cos (p, q) * cos (r, s) = t ^ (p * s - q * r) • cos (p + r, q + s) +
t ^ (-(p * s - q * r)) • cos (p - r, q - s)`. -/
theorem cosine_mul_cosine (θ : ℂ) (p q r s : ℤ) :
    cosine θ p q * cosine θ r s =
      parameter θ ^ (p * s - q * r) • cosine θ (p + r) (q + s) +
        parameter θ ^ (-(p * s - q * r)) • cosine θ (p - r) (q - s) := by
  simp only [cosine, mul_add, add_mul, e_mul_e, smul_add]
  have h1 : -p * s - -q * r = -(p * s - q * r) := by ring
  have h2 : p * -s - q * -r = -(p * s - q * r) := by ring
  have h3 : -p * -s - -q * -r = p * s - q * r := by ring
  have h4 : -p + r = -(p - r) := by ring
  have h5 : -q + s = -(q - s) := by ring
  have h6 : -p + -r = -(p + r) := by ring
  have h7 : -q + -s = -(q + s) := by ring
  rw [h1, h2, h3, h4, h5, h6, h7, ← sub_eq_add_neg, ← sub_eq_add_neg]
  abel

/-- The generator `l` is not `Θ`-invariant. -/
theorem l_notMem_invariantSubalgebra (θ : ℂ) : l θ ∉ invariantSubalgebra θ := by
  rw [mem_invariantSubalgebra, theta_l, ← e_one_zero, ← e_neg_one_zero]
  intro h
  exact absurd (e_injective θ (a₁ := (-1, 0)) (a₂ := (1, 0)) h) (by decide)

/-- The `Θ`-invariant subalgebra is a proper subalgebra. -/
theorem invariantSubalgebra_ne_top (θ : ℂ) : invariantSubalgebra θ ≠ ⊤ := fun h =>
  l_notMem_invariantSubalgebra θ (h ▸ Algebra.mem_top)

/-! ### More on the vectors `e p q` -/

/-- `e p q * e (-p) (-q) = 1`. -/
theorem e_mul_e_neg (θ : ℂ) (p q : ℤ) : e θ p q * e θ (-p) (-q) = 1 := by
  rw [e_mul_e, show p * -q - q * -p = 0 by ring, zpow_zero, one_smul, add_neg_cancel,
    add_neg_cancel, e_zero_zero]

/-- Every vector `e p q` is invertible. -/
theorem isUnit_e (θ : ℂ) (p q : ℤ) : IsUnit (e θ p q) :=
  ⟨⟨e θ p q, e θ (-p) (-q), e_mul_e_neg θ p q, by
    have h := e_mul_e_neg θ (-p) (-q)
    rwa [neg_neg, neg_neg] at h⟩, rfl⟩

/-- The vectors `e p q` commute up to a power of `t ^ 2`:
`e p q * e r s = t ^ (2 * (p * s - q * r)) • (e r s * e p q)`. -/
theorem e_mul_e_comm (θ : ℂ) (p q r s : ℤ) :
    e θ p q * e θ r s = parameter θ ^ (2 * (p * s - q * r)) • (e θ r s * e θ p q) := by
  rw [e_mul_e, e_mul_e, smul_smul, ← zpow_add₀ (parameter_ne_zero θ), add_comm r p, add_comm s q]
  congr 2
  ring

/-- The four generators generate the Laurent algebra. -/
theorem adjoin_generators (θ : ℂ) :
    Algebra.adjoin ℂ {l θ, lInv θ, m θ, mInv θ} = ⊤ := by
  have hl : l θ ∈ Algebra.adjoin ℂ {l θ, lInv θ, m θ, mInv θ} :=
    Algebra.subset_adjoin (Or.inl rfl)
  have hl' : lInv θ ∈ Algebra.adjoin ℂ {l θ, lInv θ, m θ, mInv θ} :=
    Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hm : m θ ∈ Algebra.adjoin ℂ {l θ, lInv θ, m θ, mInv θ} :=
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl)))
  have hm' : mInv θ ∈ Algebra.adjoin ℂ {l θ, lInv θ, m θ, mInv θ} :=
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl)))
  suffices h : ∀ x : LaurentAlgebra θ, x ∈ Algebra.adjoin ℂ {l θ, lInv θ, m θ, mInv θ} from
    eq_top_iff.mpr fun x _ => h x
  intro x
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel θ) x
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction g using FreeGroup.induction_on with
    | C1 =>
      rw [map_one, map_one]
      exact Subalgebra.one_mem _
    | of i =>
      fin_cases i
      · exact hl
      · exact hm
    | inv_of i _ =>
      fin_cases i
      · exact hl'
      · exact hm'
    | mul x y hx hy =>
      rw [map_mul, map_mul]
      exact Subalgebra.mul_mem _ hx hy
  | add x y hx hy =>
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy
  | smul r x hx =>
    rw [map_smul]
    exact Subalgebra.smul_mem _ hx r

/-! ### The representation by a shift and a multiplication operator -/

/-- The operator `f ↦ (n ↦ t ^ (q * (2 * n + p)) * f (n + p))` on complex functions on the
integers, attached to a pair `(p, q)` of integers. -/
noncomputable def shiftOp (θ : ℂ) (a : ℤ × ℤ) : Module.End ℂ (ℤ → ℂ) where
  toFun f n := parameter θ ^ (a.2 * (2 * n + a.1)) * f (n + a.1)
  map_add' f g := by
    funext n
    simp [mul_add]
  map_smul' c f := by
    funext n
    simp [mul_left_comm]

/-- The value of `shiftOp`. -/
theorem shiftOp_apply (θ : ℂ) (a : ℤ × ℤ) (f : ℤ → ℂ) (n : ℤ) :
    shiftOp θ a f n = parameter θ ^ (a.2 * (2 * n + a.1)) * f (n + a.1) :=
  rfl

/-- The operators `shiftOp` multiply by Rieffel's rule. -/
theorem shiftOp_mul (θ : ℂ) (a b : ℤ × ℤ) :
    shiftOp θ a * shiftOp θ b =
      ((parameterUnit θ ^ Skein.detForm a b : ℂˣ) : ℂ) • shiftOp θ (a + b) := by
  refine LinearMap.ext fun f => funext fun n => ?_
  rw [coe_parameterUnit_zpow, Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply,
    shiftOp_apply, shiftOp_apply, shiftOp_apply, smul_eq_mul, Skein.detForm_apply,
    Prod.fst_add, Prod.snd_add, ← mul_assoc, ← mul_assoc, ← zpow_add₀ (parameter_ne_zero θ),
    ← zpow_add₀ (parameter_ne_zero θ), add_assoc]
  congr 2
  ring

/-- The operator `shiftOp` of `(0, 0)` is the identity. -/
theorem shiftOp_zero (θ : ℂ) : shiftOp θ 0 = 1 := by
  refine LinearMap.ext fun f => funext fun n => ?_
  simp [shiftOp_apply]

/-- The representation of the Laurent algebra on complex functions on the integers in which `l`
is the shift `f ↦ f (· + 1)` and `m` multiplies `f n` by `t ^ (2 * n)`. -/
noncomputable def shiftRep (θ : ℂ) : LaurentAlgebra θ →ₐ[ℂ] Module.End ℂ (ℤ → ℂ) :=
  (Skein.QuantumTorus.lift (shiftOp θ) (shiftOp_mul θ) (shiftOp_zero θ)).comp
    (equivQuantumTorus θ).toAlgHom

/-- In the shift representation `e p q` acts by
`f ↦ (n ↦ t ^ (q * (2 * n + p)) * f (n + p))`. -/
theorem shiftRep_e (θ : ℂ) (p q : ℤ) (f : ℤ → ℂ) (n : ℤ) :
    shiftRep θ (e θ p q) f n = parameter θ ^ (q * (2 * n + p)) * f (n + p) := by
  rw [shiftRep, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, equivQuantumTorus_e,
    Skein.QuantumTorus.lift_e, shiftOp_apply]

/-- In the shift representation `l` acts as the shift. -/
theorem shiftRep_l (θ : ℂ) (f : ℤ → ℂ) (n : ℤ) : shiftRep θ (l θ) f n = f (n + 1) := by
  rw [← e_one_zero, shiftRep_e]
  simp

/-- In the shift representation `m` multiplies the value at `n` by `t ^ (2 * n)`. -/
theorem shiftRep_m (θ : ℂ) (f : ℤ → ℂ) (n : ℤ) :
    shiftRep θ (m θ) f n = parameter θ ^ (2 * n) * f n := by
  rw [← e_zero_one, shiftRep_e]
  simp

/-! ### The commutative case -/

/-- The monomial of a pair of integers, as a unit of the algebra of Laurent polynomials in two
variables. -/
noncomputable def monomialUnit (a : ℤ × ℤ) : (AddMonoidAlgebra ℂ (ℤ × ℤ))ˣ :=
  MonoidHom.toHomUnits (AddMonoidAlgebra.of ℂ (ℤ × ℤ)) (Multiplicative.ofAdd a)

/-- The monomial of a pair of integers as a unit is the monomial. -/
theorem coe_monomialUnit (a : ℤ × ℤ) :
    (monomialUnit a : AddMonoidAlgebra ℂ (ℤ × ℤ)) = AddMonoidAlgebra.single a 1 :=
  rfl

/-- The monomial of a sum is the product of the monomials. -/
theorem monomialUnit_add (a b : ℤ × ℤ) :
    monomialUnit (a + b) = monomialUnit a * monomialUnit b :=
  map_mul (MonoidHom.toHomUnits (AddMonoidAlgebra.of ℂ (ℤ × ℤ))) _ _

/-- The monomial of an integer multiple is the power of the monomial. -/
theorem monomialUnit_zsmul (n : ℤ) (a : ℤ × ℤ) : monomialUnit (n • a) = monomialUnit a ^ n :=
  map_zpow (MonoidHom.toHomUnits (AddMonoidAlgebra.of ℂ (ℤ × ℤ))) _ n

/-- At `θ = 0` the Laurent algebra maps to the algebra of Laurent polynomials in two variables,
with `l` and `m` going to the two variables. -/
noncomputable def toLaurentPolynomial : LaurentAlgebra 0 →ₐ[ℂ] AddMonoidAlgebra ℂ (ℤ × ℤ) :=
  lift 0 (monomialUnit (1, 0)) (monomialUnit (0, 1))
    (by
      rw [commFactor_eq_sq, parameter_zero, one_pow, one_smul, ← Units.val_mul, ← Units.val_mul,
        ← monomialUnit_add, ← monomialUnit_add, add_comm])

/-- At `θ = 0` the vector `e p q` goes to the monomial of `(p, q)`. -/
theorem toLaurentPolynomial_e (p q : ℤ) :
    toLaurentPolynomial (e 0 p q) = AddMonoidAlgebra.single (p, q) 1 := by
  have hl : Units.map (toLaurentPolynomial : LaurentAlgebra 0 →* AddMonoidAlgebra ℂ (ℤ × ℤ))
      (lUnit 0) = monomialUnit (1, 0) := Units.ext (lift_l _ _ _)
  have hm : Units.map (toLaurentPolynomial : LaurentAlgebra 0 →* AddMonoidAlgebra ℂ (ℤ × ℤ))
      (mUnit 0) = monomialUnit (0, 1) := Units.ext (lift_m _ _ _)
  have h1 : toLaurentPolynomial ((lUnit 0 ^ p * mUnit 0 ^ q : (LaurentAlgebra 0)ˣ) :
      LaurentAlgebra 0) = ((Units.map (toLaurentPolynomial : LaurentAlgebra 0 →*
        AddMonoidAlgebra ℂ (ℤ × ℤ)) (lUnit 0 ^ p * mUnit 0 ^ q) :
          (AddMonoidAlgebra ℂ (ℤ × ℤ))ˣ) : AddMonoidAlgebra ℂ (ℤ × ℤ)) := rfl
  have h2 : p • ((1, 0) : ℤ × ℤ) + q • ((0, 1) : ℤ × ℤ) = (p, q) := by
    simp
  rw [e, map_smul, h1, map_mul, map_zpow, map_zpow, hl, hm, ← monomialUnit_zsmul,
    ← monomialUnit_zsmul, ← monomialUnit_add, h2, coe_monomialUnit, parameter_zero, one_zpow,
    one_smul]

/-- At `θ = 0` the Laurent algebra is the algebra of Laurent polynomials in two variables. -/
noncomputable def equivLaurentPolynomial : LaurentAlgebra 0 ≃ₐ[ℂ] AddMonoidAlgebra ℂ (ℤ × ℤ) :=
  AlgEquiv.ofAlgHom toLaurentPolynomial
    (AddMonoidAlgebra.lift ℂ (LaurentAlgebra 0) (ℤ × ℤ)
      { toFun := fun a => e 0 a.toAdd.1 a.toAdd.2
        map_one' := e_zero_zero 0
        map_mul' := fun a b => by
          rw [e_mul_e, parameter_zero, one_zpow, one_smul]
          rfl })
    (AddMonoidAlgebra.algHom_ext (fun a => by simp [toLaurentPolynomial_e])
      (Subsingleton.elim _ _))
    (algHom_ext (by simp [← e_one_zero, toLaurentPolynomial_e])
      (by simp [← e_zero_one, toLaurentPolynomial_e]))

/-! ### The symmetric and the antisymmetric part -/

/-- Every element of the Laurent algebra is in exactly one way the sum of a `Θ`-invariant
element and an element that `Θ` sends to its negative. -/
theorem existsUnique_add_of_theta (θ : ℂ) (x : LaurentAlgebra θ) :
    ∃! ab : LaurentAlgebra θ × LaurentAlgebra θ,
      ab.1 ∈ invariantSubalgebra θ ∧ theta θ ab.2 = -ab.2 ∧ x = ab.1 + ab.2 := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨((2 : ℂ)⁻¹ • (x + theta θ x), (2 : ℂ)⁻¹ • (x - theta θ x)), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_invariantSubalgebra, map_smul, map_add, theta_theta, add_comm]
  · rw [map_smul, map_sub, theta_theta, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul, inv_mul_cancel₀ h2, one_smul]
  · rintro ⟨a, b⟩ ⟨ha, hb, hx⟩
    have ha' : theta θ a = a := mem_invariantSubalgebra.mp ha
    have hθ : theta θ x = a - b := by
      rw [hx, map_add, ha', hb, sub_eq_add_neg]
    have h1 : x + theta θ x = (2 : ℂ) • a := by
      rw [hθ, hx, two_smul]
      abel
    have h3 : x - theta θ x = (2 : ℂ) • b := by
      rw [hθ, hx, two_smul]
      abel
    rw [h1, h3, smul_smul, smul_smul, inv_mul_cancel₀ h2, one_smul, one_smul]

end LaurentAlgebra

end NoncommutativeTorus
