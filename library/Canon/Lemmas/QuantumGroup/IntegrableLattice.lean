/-
The lattice of the divided powers in an integrable highest weight module is Lusztig's form.
-/
import Canon.QuantumGroup.IntegrableLattice
import Canon.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.IntegrableFormStable
import Canon.Lemmas.QuantumGroup.IntegralFormOperator
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice

/-!
# The lattice `U_q^ℤ(𝔤) v_λ` and the form `U_A⁻ v_λ`

Let `W` be a weight lattice and `λ` a dominant weight.  The lattice
`QuantumGroup.IntegrableModule.lusztigLattice W λ _` of `V(λ)` is generated from the highest
weight vector by all the divided powers `E_i^(n)` and `F_i^(n)` of the quantum group, and the
form `QuantumGroup.IntegrableModule.integralForm W λ _` by the divided powers `θ_i^(n)` of the
negative part alone.  They are the same submodule over `ℤ[q, q⁻¹]`, because `F_i^(n)` acts as
`θ_i^(n)` and the form `U_A⁻ v_λ` is stable under the divided powers of the `E_i`.

## Main results

* `QuantumGroup.IntegrableModule.dividedPower_E_smul`, `dividedPower_F_smul`: the operators of
  the divided powers of the generators.
* `QuantumGroup.IntegrableModule.smul_mem_lusztigLattice`: the lattice is stable under
  `U_q^ℤ(𝔤)`.
* `QuantumGroup.IntegrableModule.mem_lusztigLattice_iff`: the lattice is the set of the vectors
  `u v_λ`, `u` in `U_q^ℤ(𝔤)`.
* `QuantumGroup.IntegrableModule.lusztigLattice_eq_integralForm`: the two submodules agree.
* `QuantumGroup.IntegrableModule.lusztigForm_smul_mem_lusztigLattice`: the lattice is stable
  under the torus, hence under Lusztig's form of the quantum group with the torus.
-/

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- The divided power `E_i^(s)` of the quantum group acts on `V(λ)` as the divided power of the
operator `E_i` of the space. -/
theorem dividedPower_E_smul (i : I) (s : ℕ) (x : IntegrableModule W lam hlam) :
    dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) s • x =
      dividedPowerB (genericParameter ℚ ^ C.d i) (opE C (labels W lam) i) s x := by
  have h : Carrier.torusRep W lam hlam (dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) s) x =
      dividedPowerB (genericParameter ℚ ^ C.d i) (opE C (labels W lam) i) s x := by
    rw [map_dividedPower, Carrier.torusRep, rep_E]
  exact h

/-- The divided power `F_i^(s)` of the quantum group acts on `V(λ)` as the divided power
`θ_i^(s)` of the negative part. -/
theorem dividedPower_F_smul (i : I) (s : ℕ) (x : IntegrableModule W lam hlam) :
    dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) s • x =
      dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i) s • x := by
  have h (y : Carrier C (labels W lam)) :
      Carrier.torusRep W lam hlam (dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) s) y =
      dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i) s • y := by
    rw [map_dividedPower, Carrier.torusRep, rep_F, dividedPowerB, dividedPowerB,
      LinearMap.smul_apply, opF_pow_apply, smul_assoc]
  exact h x

/-- A Laurent polynomial with integer coefficients, seen in the quantum group, acts on `V(λ)`
as the scalar. -/
theorem algebraMap_laurent_smul (a : laurentSubalgebra ℤ ℚ) (x : IntegrableModule W lam hlam) :
    algebraMap (laurentSubalgebra ℤ ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum) a • x = a • x :=
  algebraMap_smul (Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum) (a : RatFunc ℚ) x

/-- The form `U_A⁻ v_λ` of `V(λ)` is stable under the divided-power integral form `U_q^ℤ(𝔤)` of
the quantum group. -/
theorem smul_mem_integralForm_of_mem_dividedPowerForm
    {u : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum} (hu : u ∈ dividedPowerForm W)
    {x : IntegrableModule W lam hlam} (hx : x ∈ integralForm W lam hlam) :
    u • x ∈ integralForm W lam hlam := by
  induction hu using Algebra.adjoin_induction generalizing x with
  | mem u hu =>
    rcases hu with ⟨i, s, rfl⟩ | ⟨i, s, rfl⟩
    · rw [dividedPower_E_smul]
      exact RootForm.dividedPower_opE_mem_integralForm C (labels W lam) i s hx
    · rw [dividedPower_F_smul]
      exact RootForm.smul_mem_dividedPowerSpan C (labels W lam) _
        (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i s) hx
  | algebraMap a =>
    rw [algebraMap_laurent_smul]
    exact Submodule.smul_mem _ a hx
  | add u u' _ _ hu hu' =>
    rw [add_smul]
    exact add_mem (hu hx) (hu' hx)
  | mul u u' _ _ hu hu' =>
    rw [mul_smul]
    exact hu (hu' hx)

/-- The divided powers `E_i^(n)` lie in `U_q^ℤ(𝔤)`. -/
theorem dividedPower_E_mem_dividedPowerForm (i : I) (n : ℕ) :
    dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) n ∈ dividedPowerForm W :=
  Algebra.subset_adjoin (Or.inl ⟨i, n, rfl⟩)

/-- The divided powers `F_i^(n)` lie in `U_q^ℤ(𝔤)`. -/
theorem dividedPower_F_mem_dividedPowerForm (i : I) (n : ℕ) :
    dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) n ∈ dividedPowerForm W :=
  Algebra.subset_adjoin (Or.inr ⟨i, n, rfl⟩)

/-- The generators `E_i` lie in `U_q^ℤ(𝔤)`. -/
theorem E_mem_dividedPowerForm (i : I) :
    Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i ∈ dividedPowerForm W := by
  have h := dividedPower_E_mem_dividedPowerForm W i 1
  rwa [dividedPower_one] at h

/-- The generators `F_i` lie in `U_q^ℤ(𝔤)`. -/
theorem F_mem_dividedPowerForm (i : I) :
    Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i ∈ dividedPowerForm W := by
  have h := dividedPower_F_mem_dividedPowerForm W i 1
  rwa [dividedPower_one] at h

/-- The highest weight vector lies in the lattice `U_q^ℤ(𝔤) v_λ`. -/
theorem vector_mem_lusztigLattice : vector W lam hlam ∈ lusztigLattice W lam hlam :=
  Submodule.subset_span ⟨1, one_mem _, (one_smul _ _).symm⟩

/-- The lattice `U_q^ℤ(𝔤) v_λ` is stable under `U_q^ℤ(𝔤)`. -/
theorem smul_mem_lusztigLattice {u : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum}
    (hu : u ∈ dividedPowerForm W) {x : IntegrableModule W lam hlam}
    (hx : x ∈ lusztigLattice W lam hlam) : u • x ∈ lusztigLattice W lam hlam := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u', hu', rfl⟩ := hx
    rw [← mul_smul]
    exact Submodule.subset_span ⟨u * u', mul_mem hu hu', rfl⟩
  | zero =>
    rw [smul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    have h : u • a • x = a • u • x := smul_algebra_smul_comm (a : RatFunc ℚ) u x
    rw [h]
    exact Submodule.smul_mem _ a hx

/-- The lattice `U_q^ℤ(𝔤) v_λ` is stable under the integral form `U_A⁻` of the negative part. -/
theorem smul_mem_lusztigLattice_of_mem_integralForm {Q : LusztigAlgebraB C}
    (hQ : Q ∈ LusztigAlgebraB.integralForm C) {x : IntegrableModule W lam hlam}
    (hx : x ∈ lusztigLattice W lam hlam) : Q • x ∈ lusztigLattice W lam hlam := by
  induction hQ using Algebra.adjoin_induction generalizing x with
  | mem Q hQ =>
    obtain ⟨i, s, rfl⟩ := hQ
    have h := smul_mem_lusztigLattice W lam hlam
      (Algebra.subset_adjoin (Or.inr ⟨i, s, rfl⟩) :
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) s ∈ dividedPowerForm W) hx
    rwa [dividedPower_F_smul] at h
  | algebraMap a =>
    have h : algebraMap (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB C) a • x = a • x :=
      algebraMap_smul (LusztigAlgebraB C) (a : RatFunc ℚ) x
    rw [h]
    exact Submodule.smul_mem _ a hx
  | add Q Q' _ _ hQ hQ' =>
    rw [add_smul]
    exact add_mem (hQ hx) (hQ' hx)
  | mul Q Q' _ _ hQ hQ' =>
    rw [mul_smul]
    exact hQ (hQ' hx)

/-- **The lattice generated by all the divided powers is Lusztig's form**: the submodule
`U_q^ℤ(𝔤) v_λ` of `V(λ)` is the form `U_A⁻ v_λ` cut out by the divided powers of the negative
part. -/
theorem lusztigLattice_eq_integralForm :
    lusztigLattice W lam hlam = integralForm W lam hlam := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro x ⟨u, hu, rfl⟩
    exact smul_mem_integralForm_of_mem_dividedPowerForm W lam hlam hu
      (RootForm.vector_mem_dividedPowerSpan C (labels W lam) _)
  · rintro x ⟨Q, hQ, rfl⟩
    exact smul_mem_lusztigLattice_of_mem_integralForm W lam hlam hQ
      (vector_mem_lusztigLattice W lam hlam)

/-- The lattice `U_q^ℤ(𝔤) v_λ` is the set of the vectors `u v_λ` with `u` in `U_q^ℤ(𝔤)`: no
linear combinations are needed. -/
theorem mem_lusztigLattice_iff (x : IntegrableModule W lam hlam) :
    x ∈ lusztigLattice W lam hlam ↔ ∃ u ∈ dividedPowerForm W, u • vector W lam hlam = x := by
  refine ⟨fun hx => ?_, fun ⟨u, hu, h⟩ => h ▸ Submodule.subset_span ⟨u, hu, rfl⟩⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨u, hu, rfl⟩
  | zero => exact ⟨0, zero_mem _, zero_smul _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨u', hu', rfl⟩ := hy
    exact ⟨u + u', add_mem hu hu', add_smul _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    refine ⟨algebraMap (laurentSubalgebra ℤ ℚ) _ a * u, mul_mem (Subalgebra.algebraMap_mem _ a) hu,
      ?_⟩
    rw [mul_smul, algebraMap_laurent_smul]

/-- The lattice `U_q^ℤ(𝔤) v_λ` is spanned over `ℤ[q, q⁻¹]` by its weight vectors: it is the sum
of its intersections with the parts `V(λ)_ν` of weight `λ - ν` of `V(λ)`. -/
theorem lusztigLattice_eq_span_weightSpace :
    lusztigLattice W lam hlam = Submodule.span (laurentSubalgebra ℤ ℚ)
      {x : IntegrableModule W lam hlam | x ∈ lusztigLattice W lam hlam ∧
        ∃ ν, x ∈ Carrier.weightSpace C (labels W lam) ν} := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun x hx => hx.1)
  rw [lusztigLattice_eq_integralForm]
  exact RootForm.integralForm_le_integralWeightSpan C (labels W lam)

/-- The lattice `U_q^ℤ(𝔤) v_λ` is stable under the torus: `q ^ h x` lies in it for `x` in it and
`h` in `P*`. -/
theorem K_smul_mem_lusztigLattice (h : P →+ ℤ) {x : IntegrableModule W lam hlam}
    (hx : x ∈ lusztigLattice W lam hlam) :
    Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h • x ∈ lusztigLattice W lam hlam := by
  rw [lusztigLattice_eq_integralForm] at hx ⊢
  have hx' := RootForm.integralForm_le_integralWeightSpan C (labels W lam) hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hy1, ν, hy2⟩ := hy
    have h1 := K_smul_of_mem W lam hlam h (x := y) hy2
    have h2 : (RatFunc.X : RatFunc ℚ) ^ h (lam - ν.sum fun j k => k • W.root j) • y ∈
        integralForm W lam hlam :=
      (integralForm W lam hlam).smul_mem
        (⟨_, RootForm.X_zpow_mem_laurentSubalgebra _⟩ : laurentSubalgebra ℤ ℚ) hy1
    exact h1 ▸ h2
  | zero =>
    rw [smul_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [smul_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    have h3 : Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h • a • y =
        a • Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h • y :=
      smul_algebra_smul_comm (a : RatFunc ℚ) _ y
    exact h3 ▸ Submodule.smul_mem _ a hy

/-- The lattice `U_q^ℤ(𝔤) v_λ` is stable under Lusztig's form of the quantum group, the
subalgebra over `ℤ[q, q⁻¹]` generated by the divided powers together with the elements `q ^ h`
of the torus. -/
theorem lusztigForm_smul_mem_lusztigLattice
    {u : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum}
    (hu : u ∈ Uq.lusztigForm ℤ ℚ W.torusDatum) {x : IntegrableModule W lam hlam}
    (hx : x ∈ lusztigLattice W lam hlam) : u • x ∈ lusztigLattice W lam hlam := by
  induction hu using Algebra.adjoin_induction generalizing x with
  | mem u hu =>
    rcases hu with (⟨i, s, rfl⟩ | ⟨i, s, rfl⟩) | ⟨h, rfl⟩
    · exact smul_mem_lusztigLattice W lam hlam (Algebra.subset_adjoin (Or.inl ⟨i, s, rfl⟩)) hx
    · exact smul_mem_lusztigLattice W lam hlam (Algebra.subset_adjoin (Or.inr ⟨i, s, rfl⟩)) hx
    · exact K_smul_mem_lusztigLattice W lam hlam h hx
  | algebraMap a =>
    exact (algebraMap_laurent_smul W lam hlam a x) ▸ Submodule.smul_mem _ a hx
  | add u u' _ _ hu hu' =>
    rw [add_smul]
    exact add_mem (hu hx) (hu' hx)
  | mul u u' _ _ hu hu' =>
    rw [mul_smul]
    exact hu (hu' hx)

end IntegrableModule

end QuantumGroup
