/-
Properties of the q-Shapovalov form on Lusztig's integral form of an integrable module.
-/
import Canon.QuantumGroup.LatticeShapovalov
import Canon.Lemmas.QuantumGroup.IntegrableLattice
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.ShapovalovIntegral
import Canon.Lemmas.QuantumGroup.ShapovalovNondegenerate
import Canon.Lemmas.QuantumGroup.TorusRep

/-!
# The q-Shapovalov form on `V_λ^ℤ`

Let `W` be a weight lattice, `λ` a dominant weight and `V_λ^ℤ` the lattice
`QuantumGroup.IntegrableModule.lusztigLattice W λ _` of `V(λ)`.  The restriction
`QuantumGroup.IntegrableModule.latticeShapovalov W λ _` of the q-Shapovalov form to the lattice
is additive in each variable, antilinear in the first variable and linear in the second over
`ℤ[q, q⁻¹]`, it takes values in `ℤ[q, q⁻¹]`, and it is nondegenerate on the lattice.

## Main results

* `QuantumGroup.IntegrableModule.latticeShapovalov_smul_left`, `latticeShapovalov_smul_right`:
  the form is antilinear in the first variable and linear in the second.
* `QuantumGroup.IntegrableModule.latticeShapovalov_mem_laurentSubalgebra`: its values are
  Laurent polynomials with integer coefficients.
* `QuantumGroup.IntegrableModule.eq_zero_of_latticeShapovalov_left_eq_zero`,
  `eq_zero_of_latticeShapovalov_right_eq_zero`: it is nondegenerate on the lattice.
-/

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- The q-Shapovalov form on `V_λ^ℤ` is the q-Shapovalov form of `V(λ)` on the vectors of the
lattice. -/
theorem latticeShapovalov_apply (x y : lusztigLattice W lam hlam) :
    latticeShapovalov W lam hlam x y =
      shapovalov W lam hlam (x : IntegrableModule W lam hlam) (y : IntegrableModule W lam hlam) :=
  rfl

/-- The q-Shapovalov form of `V(λ)` is antilinear in the first variable and linear in the second:
`⟨a x, b y⟩ = bar a * b * ⟨x, y⟩`, with `bar` the involution `q ↦ q⁻¹` of `ℚ(q)`. -/
theorem shapovalov_smul_smul (a b : RatFunc ℚ) (x y : IntegrableModule W lam hlam) :
    shapovalov W lam hlam (a • x) (b • y) = ratFuncBar a * b * shapovalov W lam hlam x y := by
  rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The q-Shapovalov form on `V_λ^ℤ` is additive in the first variable. -/
theorem latticeShapovalov_add_left (x x' y : lusztigLattice W lam hlam) :
    latticeShapovalov W lam hlam (x + x') y =
      latticeShapovalov W lam hlam x y + latticeShapovalov W lam hlam x' y := by
  rw [latticeShapovalov_apply, Submodule.coe_add, map_add, LinearMap.add_apply]
  rfl

/-- The q-Shapovalov form on `V_λ^ℤ` is additive in the second variable. -/
theorem latticeShapovalov_add_right (x y y' : lusztigLattice W lam hlam) :
    latticeShapovalov W lam hlam x (y + y') =
      latticeShapovalov W lam hlam x y + latticeShapovalov W lam hlam x y' := by
  rw [latticeShapovalov_apply, Submodule.coe_add, map_add]
  rfl

/-- The q-Shapovalov form on `V_λ^ℤ` is antilinear in the first variable, for the involution
`q ↦ q⁻¹` of `ℤ[q, q⁻¹]`. -/
theorem latticeShapovalov_smul_left (a : laurentSubalgebra ℤ ℚ)
    (x y : lusztigLattice W lam hlam) :
    latticeShapovalov W lam hlam (a • x) y =
      ratFuncBar (a : RatFunc ℚ) * latticeShapovalov W lam hlam x y := by
  have h : ((a • x : lusztigLattice W lam hlam) : IntegrableModule W lam hlam) =
      (a : RatFunc ℚ) • (x : IntegrableModule W lam hlam) := rfl
  rw [latticeShapovalov_apply, h, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- The q-Shapovalov form on `V_λ^ℤ` is linear in the second variable. -/
theorem latticeShapovalov_smul_right (a : laurentSubalgebra ℤ ℚ)
    (x y : lusztigLattice W lam hlam) :
    latticeShapovalov W lam hlam x (a • y) =
      (a : RatFunc ℚ) * latticeShapovalov W lam hlam x y := by
  have h : ((a • y : lusztigLattice W lam hlam) : IntegrableModule W lam hlam) =
      (a : RatFunc ℚ) • (y : IntegrableModule W lam hlam) := rfl
  rw [latticeShapovalov_apply, h, map_smul, smul_eq_mul]
  rfl

/-- **The q-Shapovalov form on `V_λ^ℤ` takes values in `ℤ[q, q⁻¹]`.** -/
theorem latticeShapovalov_mem_laurentSubalgebra (x y : lusztigLattice W lam hlam) :
    latticeShapovalov W lam hlam x y ∈ laurentSubalgebra ℤ ℚ := by
  have hx : (x : IntegrableModule W lam hlam) ∈ integralForm W lam hlam :=
    lusztigLattice_eq_integralForm W lam hlam ▸ x.2
  have hy : (y : IntegrableModule W lam hlam) ∈ integralForm W lam hlam :=
    lusztigLattice_eq_integralForm W lam hlam ▸ y.2
  exact RootForm.shapovalov_mem_laurentSubalgebra C (labels W lam) hx hy

/-- The lattice `V_λ^ℤ` spans `V(λ)` over `ℚ(q)`. -/
theorem span_lusztigLattice :
    Submodule.span (RatFunc ℚ)
      (lusztigLattice W lam hlam : Set (IntegrableModule W lam hlam)) = ⊤ := by
  rw [lusztigLattice_eq_integralForm]
  exact RootForm.span_dividedPowerSpan C (labels W lam) _

/-- The q-Shapovalov form of `V(λ)` is nondegenerate. -/
theorem shapovalov_nondegenerate : (shapovalov W lam hlam).Nondegenerate :=
  RootForm.shapovalov_nondegenerate C (labels W lam)

/-- The q-Shapovalov form on `V_λ^ℤ` is nondegenerate on the left: a vector `x` of the lattice
with `⟨x, y⟩ = 0` for all `y` in the lattice is zero. -/
theorem eq_zero_of_latticeShapovalov_left_eq_zero {x : lusztigLattice W lam hlam}
    (h : ∀ y, latticeShapovalov W lam hlam x y = 0) : x = 0 := by
  have key : ∀ y : IntegrableModule W lam hlam,
      shapovalov W lam hlam (x : IntegrableModule W lam hlam) y = 0 := by
    intro y
    have hy : y ∈ Submodule.span (RatFunc ℚ)
        (lusztigLattice W lam hlam : Set (IntegrableModule W lam hlam)) := by
      rw [span_lusztigLattice]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact h ⟨y, hy⟩
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul a y _ hy => rw [map_smul, hy, smul_zero]
  exact Subtype.ext ((shapovalov_nondegenerate W lam hlam).1 _ key)

/-- The q-Shapovalov form on `V_λ^ℤ` is nondegenerate on the right: a vector `y` of the lattice
with `⟨x, y⟩ = 0` for all `x` in the lattice is zero. -/
theorem eq_zero_of_latticeShapovalov_right_eq_zero {y : lusztigLattice W lam hlam}
    (h : ∀ x, latticeShapovalov W lam hlam x y = 0) : y = 0 := by
  have key : ∀ x : IntegrableModule W lam hlam,
      shapovalov W lam hlam x (y : IntegrableModule W lam hlam) = 0 := by
    intro x
    have hx : x ∈ Submodule.span (RatFunc ℚ)
        (lusztigLattice W lam hlam : Set (IntegrableModule W lam hlam)) := by
      rw [span_lusztigLattice]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact h ⟨x, hx⟩
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add x z _ _ hx hz => rw [map_add, LinearMap.add_apply, hx, hz, add_zero]
    | smul a x _ hx => rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hx, smul_zero]
  exact Subtype.ext ((shapovalov_nondegenerate W lam hlam).2 _ key)

/-! ### The adjoints of the generators -/

/-- `⟨F_i x, y⟩ = ⟨x, τ(F_i) y⟩` on `V(λ)`, with `τ(F_i) = q_i⁻¹ K_i E_i` and
`K_i = q ^ (d_i h_i)`. -/
theorem shapovalov_uq_F_smul (i : I) (x y : IntegrableModule W lam hlam) :
    shapovalov W lam hlam (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i • x) y =
      shapovalov W lam hlam x ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (W.torusDatum.root i) *
          Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i)) • y) := by
  rw [uq_F_smul_eq_opF, uq_tau_F_smul_eq]
  exact RootForm.shapovalov_opF C (labels W lam) i x y

/-- `⟨E_i x, y⟩ = ⟨x, τ(E_i) y⟩` on `V(λ)`, with `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`. -/
theorem shapovalov_uq_E_smul (i : I) (x y : IntegrableModule W lam hlam) :
    shapovalov W lam hlam (Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i • x) y =
      shapovalov W lam hlam x ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-W.torusDatum.root i) *
          Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i)) • y) := by
  rw [uq_E_smul_eq_opE, uq_tau_E_smul_eq]
  exact RootForm.shapovalov_opE C (labels W lam) i x y

/-- `⟨q ^ h x, y⟩ = ⟨x, q ^ (-h) y⟩` on `V(λ)`, for every `h` in `P*`. -/
theorem shapovalov_uq_K_smul (h : P →+ ℤ) (x y : IntegrableModule W lam hlam) :
    shapovalov W lam hlam (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h • x) y =
      shapovalov W lam hlam x (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-h) • y) := by
  rw [uq_K_smul_eq_opTorus, uq_K_smul_eq_opTorus]
  exact RootForm.shapovalov_opTorus C (labels W lam) W.torusDatum (AddMonoidHom.eval lam) h x y

/-- The inverse of `q_i = q ^ d_i` is a Laurent polynomial with integer coefficients. -/
theorem inv_X_pow_mem_laurentSubalgebra (d : ℕ) :
    ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹ ∈ laurentSubalgebra ℤ ℚ := by
  have h := RootForm.X_zpow_mem_laurentSubalgebra (-(d : ℤ))
  rwa [zpow_neg, zpow_natCast] at h

/-- The lattice `V_λ^ℤ` is stable under `τ(F_i) = q_i⁻¹ K_i E_i`. -/
theorem tau_F_smul_mem_lusztigLattice (i : I) {y : IntegrableModule W lam hlam}
    (hy : y ∈ lusztigLattice W lam hlam) :
    (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (W.torusDatum.root i) *
        Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i)) • y ∈
      lusztigLattice W lam hlam := by
  rw [smul_assoc, mul_smul]
  exact Submodule.smul_mem _ (⟨_, inv_X_pow_mem_laurentSubalgebra (C.d i)⟩ : laurentSubalgebra ℤ ℚ)
    (K_smul_mem_lusztigLattice W lam hlam _
      (smul_mem_lusztigLattice W lam hlam (E_mem_dividedPowerForm W i) hy))

/-- The lattice `V_λ^ℤ` is stable under `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`. -/
theorem tau_E_smul_mem_lusztigLattice (i : I) {y : IntegrableModule W lam hlam}
    (hy : y ∈ lusztigLattice W lam hlam) :
    (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-W.torusDatum.root i) *
        Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i)) • y ∈
      lusztigLattice W lam hlam := by
  rw [smul_assoc, mul_smul]
  exact Submodule.smul_mem _ (⟨_, inv_X_pow_mem_laurentSubalgebra (C.d i)⟩ : laurentSubalgebra ℤ ℚ)
    (K_smul_mem_lusztigLattice W lam hlam _
      (smul_mem_lusztigLattice W lam hlam (F_mem_dividedPowerForm W i) hy))

end IntegrableModule

end QuantumGroup
