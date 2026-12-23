/-
The bar involution of `V(λ)` and the generators of the quantum group; the sesquilinear
contravariant form.
-/
import Canon.Lemmas.QuantumGroup.IntegrableRootFormBar
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.Crystal.Loop.Polarization

/-!
# The bar involution and the generators on `V(λ)`

Let `V(λ) = QuantumGroup.IntegrableModule.RootForm C n` be an integrable highest weight module of the
quantum group of a Cartan datum, with its bar involution.

* The bar involution commutes with `E_i` and `F_i` and exchanges `K_i` with `K_i⁻¹`
  (`bar_opE`, `bar_opF`, `bar_opK`, `bar_opKInv`).
* The bar involution commutes, up to the bar involution of `ℚ(q)`, with the coefficient of
  `v_λ` (`counit_bar`); and `E_i F_i v_λ = [n i]_{q_i} v_λ` (`opE_opF_vector`).
* `barSemilinear C n` is the bar involution as a map semilinear over `q ↦ q⁻¹`, and
  `barPolarization C n` is the sesquilinear form `(x, y) ↦ (bar x, y)` built from the
  polarization `( , )` of `V(λ)`.  It is antilinear in the first variable, takes the value `1` on
  the highest weight vector, and the generators have the adjoints
  `F_i ↦ q_i⁻¹ K_i E_i`, `E_i ↦ q_i⁻¹ K_i⁻¹ F_i`, `K_i ↦ K_i⁻¹`
  (`barPolarization_vector`, `barPolarization_opF`, `barPolarization_opE`,
  `barPolarization_opK`); it is the only sesquilinear form with these properties
  (`eq_barPolarization`).
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The operator `E_i` of the Verma module commutes with the bar involution of `f`. -/
theorem bar_vermaRaise (i : I) (x : LusztigAlgebraB C) :
    bar C (vermaRaise C n i x) = vermaRaise C n i (bar C x) := by
  have hbar : ratFuncBar
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹) =
      -((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ := by
    rw [map_inv₀, map_sub, map_inv₀, map_pow, ratFuncBar_X, inv_pow, inv_inv, ← neg_sub, neg_inv]
  rw [vermaRaise_apply, vermaRaise_apply, bar_smul, map_sub, bar_smul, bar_smul, bar_bar, bar_bar,
    hbar, map_inv₀, map_pow, ratFuncBar_X, inv_pow, inv_inv, neg_smul, ← smul_neg, neg_sub]

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The bar involution of `V(λ)` commutes with `F_i`. -/
theorem bar_opF (i : I) (x : IntegrableModule.RootForm C n) :
    bar C n (opF C n i x) = opF C n i (bar C n x) := by
  rw [opF_apply, opF_apply, bar_theta_smul]

/-- The bar involution of `V(λ)` commutes with `E_i`. -/
theorem bar_opE (i : I) (x : IntegrableModule.RootForm C n) :
    bar C n (opE C n i x) = opE C n i (bar C n x) := by
  obtain ⟨P, rfl⟩ := exists_smul_vector C n x
  rw [opE_smul_vector, bar_smul_vector, bar_smul_vector, opE_smul_vector,
    LusztigAlgebraB.bar_vermaRaise]

/-- The bar involution of `V(λ)` fixes the vectors `θ_{w₁} ⋯ θ_{wᵣ} v_λ`. -/
theorem bar_wordVector (w : List I) : bar C n (wordVector C n w) = wordVector C n w := by
  rw [wordVector, bar_smul_vector, LusztigAlgebraB.bar_mk, LusztigFree.bar_word]

/-- The bar involution of `V(λ)` exchanges `K_i` and `K_i⁻¹`: `bar (K_i x) = K_i⁻¹ (bar x)`. -/
theorem bar_opK (i : I) (x : IntegrableModule.RootForm C n) :
    bar C n (opK C n i x) = opKInv C n i (bar C n x) := by
  induction x using induction_word_smul_vector C n with
  | hw w =>
    change bar C n (opK C n i (wordVector C n w)) = opKInv C n i (bar C n (wordVector C n w))
    rw [opK_of_mem_weightSpace C n i (wordVector_mem_weightSpace C n w), bar_smul, bar_wordVector,
      opKInv_of_mem_weightSpace C n i (wordVector_mem_weightSpace C n w), ratFuncBar_X_zpow,
      zpow_neg]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hsmul a x hx => rw [map_smul, bar_smul, hx, bar_smul, map_smul]

/-- The bar involution of `V(λ)` exchanges `K_i⁻¹` and `K_i`: `bar (K_i⁻¹ x) = K_i (bar x)`. -/
theorem bar_opKInv (i : I) (x : IntegrableModule.RootForm C n) :
    bar C n (opKInv C n i x) = opK C n i (bar C n x) := by
  have h := bar_opK C n i (opKInv C n i x)
  rw [opK_opKInv] at h
  rw [h, opK_opKInv]

/-- The coefficient of `v_λ` in `bar x` is the bar of the coefficient of `v_λ` in `x`. -/
theorem counit_bar (x : IntegrableModule.RootForm C n) :
    counit C n (bar C n x) = ratFuncBar (counit C n x) := by
  induction x using induction_word_smul_vector C n with
  | hw w =>
    change counit C n (bar C n (wordVector C n w)) = ratFuncBar (counit C n (wordVector C n w))
    rw [bar_wordVector]
    cases w with
    | nil => rw [wordVector_nil, counit_vector, map_one]
    | cons i w => rw [wordVector_cons, opF_apply, counit_theta_smul, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hsmul a x hx => rw [bar_smul, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul, map_mul]

/-- `E_i F_i v_λ = (q_i ^ (n i) - q_i ^ (-(n i))) / (q_i - q_i⁻¹) • v_λ`. -/
theorem opE_opF_vector (i : I) :
    opE C n i (opF C n i (vector C n)) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹)) • vector C n := by
  have h := opE_opF_sub_eq C n i (vector C n)
  have hK : opKInv C n i (vector C n) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹ • vector C n := by
    have h1 := opKInv_opK C n i (vector C n)
    rw [opK_vector, map_smul] at h1
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ RatFunc.X_ne_zero)]
    exact h1
  rw [opE_vector, map_zero, sub_zero, opK_vector, hK, ← sub_smul, smul_smul] at h
  exact h

/-- The bar involution of `V(λ)` as a map semilinear over the involution `q ↦ q⁻¹` of `ℚ(q)`. -/
noncomputable def barSemilinear : IntegrableModule.RootForm C n →ₛₗ[ratFuncBar] IntegrableModule.RootForm C n where
  toFun := bar C n
  map_add' := map_add _
  map_smul' := bar_smul C n

/-- The value of the semilinear bar involution. -/
theorem barSemilinear_apply (x : IntegrableModule.RootForm C n) : barSemilinear C n x = bar C n x :=
  rfl

/-- The sesquilinear form `(x, y) ↦ (bar x, y)` on `V(λ)`, with `( , )` the polarization:
antilinear in `x` and linear in `y`. -/
noncomputable def barPolarization :
    IntegrableModule.RootForm C n →ₛₗ[ratFuncBar] IntegrableModule.RootForm C n →ₗ[RatFunc ℚ] RatFunc ℚ :=
  LinearMap.comp (σ₁₂ := ratFuncBar) (σ₂₃ := RingHom.id (RatFunc ℚ)) (polarization C n)
    (barSemilinear C n)

/-- The value of the form `(x, y) ↦ (bar x, y)`. -/
theorem barPolarization_apply (x y : IntegrableModule.RootForm C n) :
    barPolarization C n x y = polarization C n (bar C n x) y :=
  rfl

/-- The form `(x, y) ↦ (bar x, y)` takes the value `1` on the highest weight vector. -/
theorem barPolarization_vector : barPolarization C n (vector C n) (vector C n) = 1 := by
  rw [barPolarization_apply, bar_vector, polarization_vector]

/-- For the form `(x, y) ↦ (bar x, y)`, the adjoint of `F_i` is `q_i⁻¹ K_i E_i`. -/
theorem barPolarization_opF (i : I) (x y : IntegrableModule.RootForm C n) :
    barPolarization C n (opF C n i x) y =
      barPolarization C n x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opK C n i (opE C n i y)) := by
  rw [barPolarization_apply, barPolarization_apply, bar_opF, polarization_opF, opG_apply]

/-- For the form `(x, y) ↦ (bar x, y)`, the adjoint of `E_i` is `q_i⁻¹ K_i⁻¹ F_i`. -/
theorem barPolarization_opE (i : I) (x y : IntegrableModule.RootForm C n) :
    barPolarization C n (opE C n i x) y =
      barPolarization C n x
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opKInv C n i (opF C n i y)) := by
  rw [barPolarization_apply, barPolarization_apply, bar_opE, polarization_opE]

/-- For the form `(x, y) ↦ (bar x, y)`, the adjoint of `K_i` is `K_i⁻¹`. -/
theorem barPolarization_opK (i : I) (x y : IntegrableModule.RootForm C n) :
    barPolarization C n (opK C n i x) y = barPolarization C n x (opKInv C n i y) := by
  rw [barPolarization_apply, barPolarization_apply, bar_opK, polarization_opKInv]

/-- The form `(x, y) ↦ (bar x, y)` is the only sesquilinear form on `V(λ)`, antilinear in the
first variable, with the value `1` on the highest weight vector and for which the generators
`F_i`, `E_i`, `K_i` have the adjoints `q_i⁻¹ K_i E_i`, `q_i⁻¹ K_i⁻¹ F_i`, `K_i⁻¹`. -/
theorem eq_barPolarization
    (B : IntegrableModule.RootForm C n →ₛₗ[ratFuncBar] IntegrableModule.RootForm C n →ₗ[RatFunc ℚ] RatFunc ℚ)
    (hv : B (vector C n) (vector C n) = 1)
    (hF : ∀ i x y, B (opF C n i x) y =
      B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opK C n i (opE C n i y)))
    (hE : ∀ i x y, B (opE C n i x) y =
      B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opKInv C n i (opF C n i y))) :
    B = barPolarization C n := by
  have hB : LinearMap.mk₂ (RatFunc ℚ) (fun x y => B (bar C n x) y)
      (fun x x' y => by rw [map_add, map_add, LinearMap.add_apply])
      (fun a x y => by
        rw [bar_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, ratFuncBar_ratFuncBar])
      (fun x y y' => map_add _ y y') (fun a x y => map_smul _ a y) = polarization C n := by
    refine eq_polarization_of_counit C n _ (fun y => ?_) (fun i x y => ?_)
    · rw [LinearMap.mk₂_apply, bar_vector]
      induction y using induction_word_smul_vector C n with
      | hw w =>
        change B (vector C n) (wordVector C n w) = counit C n (wordVector C n w)
        cases w with
        | nil => rw [wordVector_nil, hv, counit_vector]
        | cons i w =>
          have h := hE i (vector C n) (opK C n i (wordVector C n w))
          have key : opF C n i (opK C n i (wordVector C n w)) =
              ((RatFunc.X : RatFunc ℚ) ^ (2 * C.d i)) •
                opK C n i (opF C n i (wordVector C n w)) := by
            rw [opK_opF, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), one_smul]
          rw [opE_vector, map_zero, LinearMap.zero_apply, key, map_smul (opKInv C n i),
            opKInv_opK, smul_smul, map_smul, smul_eq_mul] at h
          have hne : ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ *
              (RatFunc.X : RatFunc ℚ) ^ (2 * C.d i) ≠ 0 :=
            mul_ne_zero (inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero))
              (pow_ne_zero _ RatFunc.X_ne_zero)
          rw [wordVector_cons, (mul_eq_zero.mp h.symm).resolve_left hne, opF_apply,
            counit_theta_smul]
      | hadd y y' hy hy' => rw [map_add, map_add, hy, hy']
      | hsmul a y hy => rw [map_smul, map_smul, hy]
    · rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, bar_opF, hF, opG_apply]
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have h := LinearMap.congr_fun (LinearMap.congr_fun hB (bar C n x)) y
  rw [LinearMap.mk₂_apply, bar_bar] at h
  rw [h, barPolarization_apply]

end IntegrableModule.RootForm

end QuantumGroup
