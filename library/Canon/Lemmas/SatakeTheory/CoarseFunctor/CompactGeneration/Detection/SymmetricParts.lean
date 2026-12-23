import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.SymmetricConnection

/-!
# The parts of a symmetric algebra and tensor powers

In characteristic zero the homogeneous parts of the symmetric algebra of a finite sum of copies of
a flat connection `E` are retracts of finite sums of tensor powers of `E`, by horizontal maps.

## Main results

* `SymmetricAlgebra.sum_derivative`: Euler's formula.
* `SatakeTheory.CoarseFunctor.Detection.exists_parts`: the retraction.
-/

universe u v w w'

open ClassicalLanglands
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule
  SymmetricAlgebra.lieRingModule

namespace SymmetricAlgebra

variable {A : Type u} [CommRing A] {P : Type v} [AddCommGroup P] [Module A P]

open Polynomial

variable {E : Type w'} [AddCommGroup E] [Module A E]

/-- The derivative of an element of a symmetric algebra along a quotient of the module. -/
theorem exists_derivative (π : P →ₗ[A] E) :
    ∃ D : SymmetricAlgebra A P →ₗ[A] SymmetricAlgebra A P ⊗[A] E,
      (∀ f g, D (f * g) = f • D g + g • D f) ∧ ∀ p, D (ι A P p) = 1 ⊗ₜ[A] π p := by
  obtain ⟨D, hD, hD₀, hD₁⟩ := exists_derivation (A := A) (P := P)
    (M := SymmetricAlgebra A P ⊗[A] E) 0 (by simp)
    (AddMonoidHom.mk' (fun p ↦ 1 ⊗ₜ[A] π p) fun p q ↦ by rw [map_add, TensorProduct.tmul_add])
    fun a p ↦ by simp [TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]
  refine ⟨{ D with map_smul' := fun a f ↦ ?_ }, hD, hD₁⟩
  show D (a • f) = a • D f
  rw [Algebra.smul_def, hD, hD₀, AddMonoidHom.zero_apply, smul_zero, add_zero, algebraMap_smul]

section Lie

variable {L : Type w} [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRingModule L P] [IsFlatConnection A L P] [LieRingModule L E] [IsFlatConnection A L E]

/-- The Leibniz rule in tensor products with a symmetric algebra. -/
theorem lie_smul_tensor (x : L) (f : SymmetricAlgebra A P) (z : SymmetricAlgebra A P ⊗[A] E) :
    ⁅x, f • z⁆ = f • ⁅x, z⁆ + ⁅x, f⁆ • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul g e =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, SatakeTheory.CoarseFunctor.Point.lie_tmul,
      lie_mul, smul_add, TensorProduct.add_tmul, mul_comm g]
    abel
  | add z z' hz hz' =>
    simp only [smul_add, lie_add, hz, hz']
    abel

/-- The derivative along a horizontal quotient is horizontal. -/
theorem derivative_lie {π : P →ₗ[A] E} (hπ : ∀ (x : L) p, π ⁅x, p⁆ = ⁅x, π p⁆)
    {D : SymmetricAlgebra A P →ₗ[A] SymmetricAlgebra A P ⊗[A] E}
    (hD : ∀ f g, D (f * g) = f • D g + g • D f) (hι : ∀ p, D (ι A P p) = 1 ⊗ₜ[A] π p) (x : L)
    (f : SymmetricAlgebra A P) : D ⁅x, f⁆ = ⁅x, D f⁆ := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  have hA : ∀ a, D (algebraMap A _ a) = 0 := fun a ↦ by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have hlie : ⁅x, (1 : SymmetricAlgebra A P)⁆ = 0 := by
    have := lie_mul x (1 : SymmetricAlgebra A P) 1
    simpa using this
  induction f using SymmetricAlgebra.induction with
  | algebraMap a => rw [lie_algebraMap, hA, hA, lie_zero]
  | ι p => simp [hι, hπ, hlie]
  | mul f g hf hg =>
    rw [lie_mul, map_add, hD, hD, hD, lie_add, lie_smul_tensor, lie_smul_tensor, hf, hg]
    abel
  | add f g hf hg => rw [lie_add, map_add, map_add, hf, hg, lie_add]

end Lie

/-- **Euler's formula**: derivatives along the summands of a module, multiplied by the variables,
multiply the homogeneous parts by their degrees. -/
theorem sum_derivative {κ : Type*} [Fintype κ] {inc : κ → E →ₗ[A] P} {proj : κ → P →ₗ[A] E}
    (h : ∀ p, ∑ a, inc a (proj a p) = p)
    {D : κ → SymmetricAlgebra A P →ₗ[A] SymmetricAlgebra A P ⊗[A] E}
    (hD : ∀ a f g, D a (f * g) = f • D a g + g • D a f)
    (hι : ∀ a p, D a (ι A P p) = 1 ⊗ₜ[A] proj a p) {j : ℕ}
    {μ : κ → SymmetricAlgebra A P ⊗[A] E →ₗ[A] SymmetricAlgebra A P}
    (hμ : ∀ a f e, μ a (f ⊗ₜ e) = part A P j f * ι A P (inc a e)) (f : SymmetricAlgebra A P) :
    ∑ a, μ a (D a f) = (j + 1) • part A P (j + 1) f := by
  let ν (a : κ) : SymmetricAlgebra A P ⊗[A] E →ₗ[A] (SymmetricAlgebra A P)[X] :=
    TensorProduct.lift ((LinearMap.mul A (SymmetricAlgebra A P)[X]).compl₁₂ (parts A P).toLinearMap
      ((IsScalarTower.toAlgHom A (SymmetricAlgebra A P) (SymmetricAlgebra A P)[X]).toLinearMap ∘ₗ
        ι A P ∘ₗ inc a))
  have hν : ∀ a f e, ν a (f ⊗ₜ e) = parts A P f * C (ι A P (inc a e)) := fun a f e ↦ rfl
  have hνs : ∀ a f z, ν a (f • z) = parts A P f * ν a z := fun a f z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul g e => rw [TensorProduct.smul_tmul', hν, hν, smul_eq_mul, map_mul, mul_assoc]
    | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', mul_add]
  have hμν : ∀ a z, μ a z = (ν a z).coeff j := fun a z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul g e => rw [hμ, hν, coeff_mul_C]; rfl
    | add z z' hz hz' => rw [map_add, map_add, coeff_add, hz, hz']
  have key : ∀ f, ∑ a, ν a (D a f) = derivative (parts A P f) := fun f ↦ by
    have h1 : ∀ a, D a 1 = 0 := fun a ↦ by simpa using hD a 1 1
    induction f using SymmetricAlgebra.induction with
    | algebraMap b =>
      rw [AlgHom.commutes, show algebraMap A (SymmetricAlgebra A P)[X] b = C (algebraMap A _ b) from
        rfl, derivative_C]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, map_zero]
    | ι p =>
      simp only [hι, hν, map_one, one_mul, parts_ι, derivative_mul, derivative_X, derivative_C,
        mul_zero, add_zero, ← map_sum, h]
    | mul f g hf hg =>
      simp only [hD, map_add, hνs, Finset.sum_add_distrib, ← Finset.mul_sum, hf, hg, map_mul,
        derivative_mul]
      ring
    | add f g hf hg => simp only [map_add, Finset.sum_add_distrib, hf, hg]
  simp only [hμν, ← finsetSum_coeff, key, coeff_derivative, part_apply, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_comm]

end SymmetricAlgebra

namespace SatakeTheory.CoarseFunctor.Detection

open SymmetricAlgebra Polynomial

variable {A : Type u} [CommRing A] [Algebra ℚ A] {L : Type v} [LieRing L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L] {E : Type u} [AddCommGroup E] [Module A E]
  [LieRingModule L E] [IsFlatConnection A L E] {P : Type u} [AddCommGroup P] [Module A P]
  [LieRingModule L P] [IsFlatConnection A L P]

omit [Module A L] [LieRingModule L A] [LieRinehartRing A L] in
/-- Rational multiples commute with the action of a Lie ring. -/
theorem lie_ratCast_smul {M : Type*} [AddCommGroup M] [Module A M] [LieRingModule L M] (x : L)
    (q : ℚ) (m : M) : ⁅x, algebraMap ℚ A q • m⁆ = algebraMap ℚ A q • ⁅x, m⁆ := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ A)
  exact map_rat_smul (AddMonoidHom.mk' (fun m : M ↦ ⁅x, m⁆) (lie_add x)) q m

omit [Algebra ℚ A] in
/-- The augmentation of a symmetric algebra is horizontal. -/
theorem algebraMapInv_lie (x : L) (f : SymmetricAlgebra A P) :
    algebraMapInv ⁅x, f⁆ = ⁅x, (algebraMapInv f : A)⁆ := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap a => rw [lie_algebraMap, algebraMap_leftInverse, algebraMap_leftInverse]
  | ι p => rw [lie_ι, algebraMapInv_ι, algebraMapInv_ι, lie_zero]
  | mul f g hf hg =>
    rw [lie_mul, map_add, map_mul, map_mul, map_mul, hf, hg, LieRinehartRing.leibniz_mul_right,
      smul_eq_mul, mul_comm (algebraMapInv g)]
  | add f g hf hg => rw [lie_add, map_add, map_add, hf, hg, lie_add]

omit [Algebra ℚ A] [LieRingModule L P] [IsFlatConnection A L P] in
/-- The part of degree zero. -/
theorem algebraMap_algebraMapInv (f : SymmetricAlgebra A P) :
    algebraMap A _ (algebraMapInv f) = part A P 0 f := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap a => rw [algebraMap_leftInverse, part_algebraMap, if_pos rfl]
  | ι p => rw [algebraMapInv_ι, map_zero, part_ι, if_neg zero_ne_one]
  | mul f g hf hg => rw [map_mul, map_mul, hf, hg, part_mul]; simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]

/-- **The homogeneous parts of a symmetric algebra are retracts of tensor powers.** -/
theorem exists_parts {κ : Type} [Fintype κ] {inc : κ → E →ₗ[A] P} {proj : κ → P →ₗ[A] E}
    (hinc : ∀ a (x : L) e, inc a ⁅x, e⁆ = ⁅x, inc a e⁆)
    (hproj : ∀ a (x : L) p, proj a ⁅x, p⁆ = ⁅x, proj a p⁆) (h : ∀ p, ∑ a, inc a (proj a p) = p)
    (j : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (i : W → TensorPower A L E j →ₗ[A] SymmetricAlgebra A P)
      (p : W → SymmetricAlgebra A P →ₗ[A] TensorPower A L E j),
      (∀ w (x : L) t, i w ⁅x, t⁆ = ⁅x, i w t⁆) ∧ (∀ w (x : L) f, p w ⁅x, f⁆ = ⁅x, p w f⁆) ∧
        (∀ w t, parts A P (i w t) = monomial j (i w t)) ∧
          ∀ f, ∑ w, i w (p w f) = part A P j f := by
  induction j with
  | zero =>
    refine ⟨Unit, inferInstance,
      fun _ ↦ Algebra.linearMap A _ ∘ₗ (tensorPowerZero A L E).symm.toLinearMap,
      fun _ ↦ (tensorPowerZero A L E).toLinearMap ∘ₗ algebraMapInv.toLinearMap,
      fun _ x t ↦ ?_, fun _ x f ↦ ?_, fun _ t ↦ ?_, fun f ↦ ?_⟩
    · exact (lie_algebraMap x ((tensorPowerZero A L E).symm t)).symm
    · exact congrArg (tensorPowerZero A L E) (algebraMapInv_lie x f)
    · exact (parts A P).commutes _
    · exact (Fintype.sum_unique _).trans (algebraMap_algebraMapInv f)
  | succ j ih =>
    obtain ⟨W, _, i, p, hi, hp, hdeg, hsum⟩ := ih
    choose D hD hι using fun a ↦ exists_derivative (proj a)
    let c : A := algebraMap ℚ A ((j + 1 : ℚ)⁻¹)
    let i' (w : κ × W) : E ⊗[A] TensorPower A L E j →ₗ[A] SymmetricAlgebra A P :=
      TensorProduct.lift ((LinearMap.mul A (SymmetricAlgebra A P)).compl₁₂ (ι A P ∘ₗ inc w.1)
        (i w.2))
    let φ (w : W) : SymmetricAlgebra A P ⊗[A] E →ₗ[A] E ⊗[A] TensorPower A L E j :=
      (TensorProduct.comm A _ E).toLinearMap ∘ₗ (p w).rTensor E
    have hi' : ∀ w e t, i' w (e ⊗ₜ t) = ι A P (inc w.1 e) * i w.2 t := fun _ _ _ ↦ rfl
    have hφ : ∀ w f e, φ w (f ⊗ₜ e) = e ⊗ₜ p w f := fun _ _ _ ↦ rfl
    refine ⟨κ × W, inferInstance, fun w ↦ i' w ∘ₗ (tensorPowerSucc A L E j).symm.toLinearMap,
      fun w ↦ c • (tensorPowerSucc A L E j).toLinearMap ∘ₗ φ w.2 ∘ₗ D w.1,
      fun w x t ↦ ?_, fun w x f ↦ ?_, fun w t ↦ ?_, fun f ↦ ?_⟩
    · change i' w ⁅x, (tensorPowerSucc A L E j).symm t⁆ =
        ⁅x, i' w ((tensorPowerSucc A L E j).symm t)⁆
      induction (tensorPowerSucc A L E j).symm t using TensorProduct.induction_on with
      | zero => simp
      | tmul e t =>
        rw [Point.lie_tmul, map_add, hi', hi', hi', lie_mul, lie_ι, hinc, hi, mul_comm (i w.2 t)]
        abel
      | add t t' ht ht' => rw [lie_add, map_add, map_add, ht, ht', lie_add]
    · have hφx : ∀ z, φ w.2 ⁅x, z⁆ = ⁅x, φ w.2 z⁆ := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul f e =>
          rw [Point.lie_tmul, map_add, hφ, hφ, hφ, Point.lie_tmul, hp]
          abel
        | add z z' hz hz' => rw [lie_add, map_add, map_add, hz, hz', lie_add]
      change c • tensorPowerSucc A L E j (φ w.2 (D w.1 ⁅x, f⁆)) =
        ⁅x, c • tensorPowerSucc A L E j (φ w.2 (D w.1 f))⁆
      rw [lie_ratCast_smul, derivative_lie (hproj w.1) (hD w.1) (hι w.1), hφx, tensorPowerSucc_lie]
    · change parts A P (i' w ((tensorPowerSucc A L E j).symm t)) =
        monomial (j + 1) (i' w ((tensorPowerSucc A L E j).symm t))
      induction (tensorPowerSucc A L E j).symm t using TensorProduct.induction_on with
      | zero => simp
      | tmul e t => rw [hi', map_mul, parts_ι, hdeg, mul_assoc, C_mul_monomial, X_mul_monomial]
      | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add]
    · have h := sum_derivative h hD hι (j := j)
        (μ := fun a ↦ ∑ w, i' (a, w) ∘ₗ φ w) (fun a f e ↦ by
          simp only [LinearMap.sum_apply, LinearMap.comp_apply, hφ, hi', ← Finset.mul_sum, hsum,
            mul_comm]) f
      simp only [LinearMap.sum_apply, LinearMap.comp_apply] at h
      rw [Fintype.sum_prod_type]
      change ∑ a, ∑ w, i' (a, w) (c • φ w (D a f)) = _
      simp only [map_smul, ← Finset.smul_sum, h]
      rw [← Nat.cast_smul_eq_nsmul A, smul_smul]
      convert one_smul A _
      rw [← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_succ, inv_mul_cancel₀ (by positivity),
        map_one]

end SatakeTheory.CoarseFunctor.Detection
