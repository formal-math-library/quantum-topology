/-
The lattice `V_A'(n) ⊗ V_A'(m)` of a tensor product of two integrable modules: stability under
Lusztig's form, generation from the highest weight vector of the first factor, and the bar map.
-/
import Canon.Lemmas.Crystal.Global.IntegrableStable
import Canon.Lemmas.QuantumGroup.IntegralFormOperator
import Canon.Lemmas.QuantumGroup.QBinomialTheorem
import Canon.QuantumGroup.IntegralForm
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.Tilting.Ribbon.IsTensorBar

/-!
# The rational form of `V(n) ⊗ V(m)`

Let `V(n)`, `V(m)` be integrable highest weight modules of the generic quantum group of a Cartan
datum, with their rational forms `V_A'(n)`, `V_A'(m)` over `A' = ℚ[q, q⁻¹]`, and let the quantum
group act on `V(n) ⊗ V(m)` through Kashiwara's coproduct `Δ₋ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`,
`Δ₋ F_i = F_i ⊗ 1 + K_i ⊗ F_i`.

## Main definitions

* `Tilting.tensorRationalForm C n m`: the lattice `V_A'(n) ⊗ V_A'(m)` of `V(n) ⊗ V(m)`.

## Main results

* `Tilting.smul_mem_tensorRationalForm`: the lattice is stable under Lusztig's form `U_A'`.
* `Tilting.IsTensorBar.map_mem_tensorRationalForm`: a bar map of `V(n) ⊗ V(m)` preserves the
  lattice.
* `Tilting.IsTensorBar.involutive`: a bar map of `V(n) ⊗ V(m)` is an involution.

The results are proved for a module `T` of the quantum group identified with the tensor
product of vector spaces by a linear isomorphism `e` along which `E_i`, `F_i`, `K_μ` act by the
operators of Kashiwara's coproduct (`Tilting.smul_mem_rationalTensorMap`,
`Tilting.rationalTensorMap_le_lowerSpan`, `Tilting.map_mem_rationalTensorMap`,
`Tilting.apply_apply_eq_of_semilinear`), and specialised to `Tilting.TensorMinus C n m`.

## Proof

The divided powers of `Δ₋ F_i` are `∑ q_i^(s (k - s)) F_i^(k-s) K_i^s ⊗ F_i^(s)` on divided
powers (the `q`-binomial theorem), and `K_i` multiplies weight vectors by powers of `q`; this
gives the stability under `F_i^(k)`, likewise under `E_i^(k)`, and the `K_μ` are diagonal with
powers of `q`.  Solving the formula for the term `s = 0` gives `F_i^(k) x ⊗ y` from
`F_i^(k) • (x ⊗ y)` and terms with lower powers on the first factor, whence the generation by
induction.  A bar map commutes with the `F_i^(k)` and sends `v_n ⊗ y` to `v_n ⊗ bar y`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- An additive map of `V(λ)` that multiplies every weight vector by an integer power of `q`
preserves the rational form. -/
theorem map_mem_rationalForm_of_weight (f : IntegrableModule.RootForm C n →ₗ[RatFunc ℚ]
    IntegrableModule.RootForm C n)
    (hf : ∀ (ν : I →₀ ℕ) (y : IntegrableModule.RootForm C n), y ∈ weightSpace C n ν →
      ∃ e : ℤ, f y = ((RatFunc.X : RatFunc ℚ) ^ e) • y)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ rationalForm C n) : f x ∈ rationalForm C n := by
  have hx' := rationalForm_le_span_inter_weightSpace C n hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hy1, ν, hy2⟩ := hy
    obtain ⟨e, he⟩ := hf ν y hy2
    rw [he]
    exact (rationalForm C n).smul_mem
      (⟨_, mem_laurentSubalgebra_rat_of_mem_int (X_zpow_mem_laurentSubalgebra e)⟩ :
        laurentSubalgebra ℚ ℚ) hy1
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    have h : f (a • y) = a • f y := map_smul f (a : RatFunc ℚ) y
    rw [h]
    exact Submodule.smul_mem _ a hy

/-- The rational form of `V(λ)` is stable under `K_i`. -/
theorem opK_mem_rationalForm (i : I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ rationalForm C n) : opK C n i x ∈ rationalForm C n :=
  map_mem_rationalForm_of_weight C n (opK C n i)
    (fun _ _ hy => ⟨_, opK_of_mem_weightSpace C n i hy⟩) hx

/-- The rational form of `V(λ)` is stable under `K_i⁻¹`. -/
theorem opKInv_mem_rationalForm (i : I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ rationalForm C n) : opKInv C n i x ∈ rationalForm C n :=
  map_mem_rationalForm_of_weight C n (opKInv C n i)
    (fun _ _ hy => ⟨_, by rw [opKInv_of_mem_weightSpace C n i hy, ← zpow_neg]⟩) hx

/-- The rational form of `V(λ)` is stable under the divided powers of `F_i`. -/
theorem dividedPower_opF_mem_rationalForm (i : I) (k : ℕ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ rationalForm C n) :
    dividedPowerB (genericParameter ℚ ^ C.d i) (opF C n i) k x ∈ rationalForm C n := by
  rw [dividedPower_opF_apply]
  exact smul_mem_dividedPowerSpan C n _
    (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i k) hx

/-- The rational form of `V(λ)` is stable under the elements `K_μ` of the quantum group. -/
theorem K_smul_mem_rationalForm (μ : I →₀ ℤ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ rationalForm C n) :
    Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • x ∈ rationalForm C n := by
  have h : Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • x =
      opTorus C n (RootDatum.rootLattice C) (rootWeight C n) μ x :=
    LinearMap.congr_fun (rep_K C n (RootDatum.rootLattice C) (rootWeight_root C n) μ) x
  rw [h]
  exact map_mem_rationalForm_of_weight C n _
    (fun _ _ hy => ⟨_, opTorus_of_mem C n (RootDatum.rootLattice C) (rootWeight C n) μ hy⟩) hx

/-! ### The lattice of the tensor product -/

/-- The lattice `V_A(λ) ⊗ V_A(μ)` of `V(λ) ⊗ V(μ)` over `A = ℚ[q, q⁻¹]`: the span of the tensors
of two vectors of the rational forms. -/
noncomputable def rationalTensor : Submodule (laurentSubalgebra ℚ ℚ)
    (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Submodule.span (laurentSubalgebra ℚ ℚ)
    (Set.image2 (fun x y => x ⊗ₜ[RatFunc ℚ] y) (rationalForm C n) (rationalForm C m))

variable {C n m}

/-- The tensor of two vectors of the rational forms lies in the lattice. -/
theorem tmul_mem_rationalTensor {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m} (hx : x ∈ rationalForm C n) (hy : y ∈ rationalForm C m) :
    x ⊗ₜ[RatFunc ℚ] y ∈ rationalTensor C n m :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- A linear map of the tensor product preserves the lattice as soon as it sends the tensors of
two vectors of the rational forms into the lattice. -/
theorem apply_mem_rationalTensor
    (f : Module.End (RatFunc ℚ)
      (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m))
    (hf : ∀ x ∈ rationalForm C n, ∀ y ∈ rationalForm C m,
      f (x ⊗ₜ[RatFunc ℚ] y) ∈ rationalTensor C n m)
    {t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (ht : t ∈ rationalTensor C n m) : f t ∈ rationalTensor C n m := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    exact hf x hx y hy
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add s t _ _ hs ht =>
    rw [map_add]
    exact add_mem hs ht
  | smul a t _ ht =>
    have h : f (a • t) = a • f t := map_smul f (a : RatFunc ℚ) t
    rw [h]
    exact Submodule.smul_mem _ a ht

/-- The powers of a map that preserves a rational form preserve it. -/
theorem pow_apply_mem_rationalForm {g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n)}
    (hg : ∀ y ∈ rationalForm C n, g y ∈ rationalForm C n) (s : ℕ)
    {y : IntegrableModule.RootForm C n} (hy : y ∈ rationalForm C n) :
    (g ^ s) y ∈ rationalForm C n := by
  induction s with
  | zero => rwa [pow_zero]
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hg _ ih

/-- The divided powers of a tensor product of two maps, with the factorial on the first
factor. -/
theorem dividedPower_map_left (v : (RatFunc ℚ)ˣ)
    (f : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C m)) (s : ℕ) :
    dividedPowerB v (TensorProduct.map f g) s =
      TensorProduct.map (dividedPowerB v f s) (g ^ s) := by
  rw [dividedPowerB, dividedPowerB, TensorProduct.map_pow, TensorProduct.map_smul_left]

/-- The divided powers of a tensor product of two maps, with the factorial on the second
factor. -/
theorem dividedPower_map_right (v : (RatFunc ℚ)ˣ)
    (f : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C m)) (s : ℕ) :
    dividedPowerB v (TensorProduct.map f g) s =
      TensorProduct.map (f ^ s) (dividedPowerB v g s) := by
  rw [dividedPowerB, dividedPowerB, TensorProduct.map_pow, TensorProduct.map_smul_right]

/-- The quantum binomial theorem on the lattice: if the divided powers of two `q_i`-commuting
maps preserve the lattice, so do the divided powers of their sum. -/
theorem dividedPower_add_apply_mem_rationalTensor (i : I)
    {P Q : Module.End (RatFunc ℚ)
      (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m)}
    (h : Q * P = (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) • (P * Q))
    (hP : ∀ s, ∀ t ∈ rationalTensor C n m,
      dividedPowerB (genericParameter ℚ ^ C.d i) P s t ∈ rationalTensor C n m)
    (hQ : ∀ s, ∀ t ∈ rationalTensor C n m,
      dividedPowerB (genericParameter ℚ ^ C.d i) Q s t ∈ rationalTensor C n m)
    (k : ℕ) {t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (ht : t ∈ rationalTensor C n m) :
    dividedPowerB (genericParameter ℚ ^ C.d i) (P + Q) k t ∈ rationalTensor C n m := by
  rw [dividedPower_eq_inv_smul,
    inv_qFactorial_smul_add_pow_of_qcomm _ h k (qFactorial_X_pow_ne_zero (C.d_pos i) k),
    LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [LinearMap.smul_apply, Module.End.mul_apply, ← dividedPower_eq_inv_smul,
    ← dividedPower_eq_inv_smul]
  exact (rationalTensor C n m).smul_mem
    (⟨_, pow_mem (qUnit_mem_laurentSubalgebra C i) _⟩ : laurentSubalgebra ℚ ℚ)
    (hP s _ (hQ (k - s) t ht))

variable (C n) in
/-- `q_i² K_i F_i = F_i K_i` as operators of `V(λ)`. -/
theorem sq_smul_opK_mul_opF (i : I) :
    (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) •
      (opK C n i * opF C n i) = opF C n i * opK C n i := by
  rw [opK_mul_opF, smul_smul, ← zpow_natCast, ← zpow_add₀ (Units.ne_zero _)]
  norm_num

variable (C n) in
/-- `q_i² K_i⁻¹ E_i = E_i K_i⁻¹` as operators of `V(λ)`. -/
theorem sq_smul_opKInv_mul_opE (i : I) :
    (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) •
      (opKInv C n i * opE C n i) = opE C n i * opKInv C n i := by
  have h := opK_mul_opE C n i
  have h1 : opKInv C n i * (opK C n i * opE C n i) * opKInv C n i =
      opKInv C n i * ((((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (2 : ℤ)) •
        (opE C n i * opK C n i)) * opKInv C n i := by rw [h]
  rw [← mul_assoc, opKInv_mul_opK, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
    opK_mul_opKInv, mul_one, zpow_ofNat] at h1
  exact h1.symm

/-- The divided powers of `E_i`, acting on `V(λ) ⊗ V(μ)` by `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, preserve the
lattice `V_A(λ) ⊗ V_A(μ)`. -/
theorem dividedPower_tensorE_mem_rationalTensor (i : I) (k : ℕ)
    {t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (ht : t ∈ rationalTensor C n m) :
    dividedPowerB (genericParameter ℚ ^ C.d i) (tensorE C n m i) k t ∈ rationalTensor C n m := by
  have h : TensorProduct.map (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n))
        (opE C m i) * TensorProduct.map (opE C n i) (opKInv C m i) =
      (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) •
        (TensorProduct.map (opE C n i) (opKInv C m i) *
          TensorProduct.map (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n))
            (opE C m i)) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, ← TensorProduct.map_smul_right,
      sq_smul_opKInv_mul_opE, one_mul, mul_one]
  refine dividedPower_add_apply_mem_rationalTensor i h (fun s t ht => ?_) (fun s t ht => ?_) k ht
  · rw [dividedPower_map_left]
    refine apply_mem_rationalTensor _ (fun x hx y hy => ?_) ht
    rw [TensorProduct.map_tmul]
    exact tmul_mem_rationalTensor (dividedPower_opE_mem_rationalForm C n i s hx)
      (pow_apply_mem_rationalForm (fun y hy => opKInv_mem_rationalForm C m i hy) s hy)
  · rw [dividedPower_map_right]
    refine apply_mem_rationalTensor _ (fun x hx y hy => ?_) ht
    rw [TensorProduct.map_tmul, one_pow]
    exact tmul_mem_rationalTensor hx (dividedPower_opE_mem_rationalForm C m i s hy)

/-- The divided powers of `F_i`, acting on `V(λ) ⊗ V(μ)` by `F_i ⊗ 1 + K_i ⊗ F_i`, preserve the
lattice `V_A(λ) ⊗ V_A(μ)`. -/
theorem dividedPower_tensorF_mem_rationalTensor (i : I) (k : ℕ)
    {t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (ht : t ∈ rationalTensor C n m) :
    dividedPowerB (genericParameter ℚ ^ C.d i) (tensorF C n m i) k t ∈ rationalTensor C n m := by
  have h : TensorProduct.map (opF C n i)
        (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C m)) *
        TensorProduct.map (opK C n i) (opF C m i) =
      (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) •
        (TensorProduct.map (opK C n i) (opF C m i) * TensorProduct.map (opF C n i)
          (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C m))) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, ← TensorProduct.map_smul_left,
      sq_smul_opK_mul_opF, one_mul, mul_one]
  have hF : tensorF C n m i = TensorProduct.map (opK C n i) (opF C m i) +
      TensorProduct.map (opF C n i)
        (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C m)) := add_comm _ _
  rw [hF]
  refine dividedPower_add_apply_mem_rationalTensor i h (fun s t ht => ?_) (fun s t ht => ?_) k ht
  · rw [dividedPower_map_right]
    refine apply_mem_rationalTensor _ (fun x hx y hy => ?_) ht
    rw [TensorProduct.map_tmul]
    exact tmul_mem_rationalTensor
      (pow_apply_mem_rationalForm (fun y hy => opK_mem_rationalForm C n i hy) s hx)
      (dividedPower_opF_mem_rationalForm C m i s hy)
  · rw [dividedPower_map_left]
    refine apply_mem_rationalTensor _ (fun x hx y hy => ?_) ht
    rw [TensorProduct.map_tmul, one_pow]
    exact tmul_mem_rationalTensor (dividedPower_opF_mem_rationalForm C n i s hx) hy

/-- The closed formula for the divided powers of `F_i` on a tensor:
`F_i^(k) (x ⊗ y) = ∑ s, q_i ^ (s (k - s)) K_i^s F_i^(k - s) x ⊗ F_i^(s) y`. -/
theorem dividedPower_tensorF_tmul (i : I) (k : ℕ) (x : IntegrableModule.RootForm C n)
    (y : IntegrableModule.RootForm C m) :
    dividedPowerB (genericParameter ℚ ^ C.d i) (tensorF C n m i) k (x ⊗ₜ[RatFunc ℚ] y) =
      ∑ s ∈ Finset.range (k + 1),
        (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (s * (k - s))) •
          ((opK C n i ^ s) (dividedPowerB (genericParameter ℚ ^ C.d i) (opF C n i) (k - s) x)
            ⊗ₜ[RatFunc ℚ] dividedPowerB (genericParameter ℚ ^ C.d i) (opF C m i) s y) := by
  have h : TensorProduct.map (opF C n i)
        (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C m)) *
        TensorProduct.map (opK C n i) (opF C m i) =
      (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) •
        (TensorProduct.map (opK C n i) (opF C m i) * TensorProduct.map (opF C n i)
          (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C m))) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, ← TensorProduct.map_smul_left,
      sq_smul_opK_mul_opF, one_mul, mul_one]
  have hF : tensorF C n m i = TensorProduct.map (opK C n i) (opF C m i) +
      TensorProduct.map (opF C n i)
        (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C m)) := add_comm _ _
  rw [hF, dividedPower_eq_inv_smul,
    inv_qFactorial_smul_add_pow_of_qcomm _ h k (qFactorial_X_pow_ne_zero (C.d_pos i) k),
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LinearMap.smul_apply, Module.End.mul_apply, ← dividedPower_eq_inv_smul,
    ← dividedPower_eq_inv_smul, dividedPower_map_left _ (opF C n i), TensorProduct.map_tmul,
    dividedPower_map_right _ (opK C n i), TensorProduct.map_tmul, one_pow, Module.End.one_apply]

/-- The powers of `K_i` multiply a weight vector of `V(λ)` by a Laurent polynomial. -/
theorem exists_pow_opK_apply_eq (i : I) {ν : I →₀ ℕ} {z : IntegrableModule.RootForm C n}
    (hz : z ∈ weightSpace C n ν) (s : ℕ) :
    ∃ a ∈ laurentSubalgebra ℚ ℚ, (opK C n i ^ s) z = a • z := by
  induction s with
  | zero => exact ⟨1, one_mem _, by rw [pow_zero, Module.End.one_apply, one_smul]⟩
  | succ s ih =>
    obtain ⟨a, ha, h⟩ := ih
    refine ⟨a * (RatFunc.X : RatFunc ℚ) ^
      ((C.d i : ℤ) * n i - ν.sum fun j k => (k : ℤ) * C.pairing i j),
      mul_mem ha (mem_laurentSubalgebra_rat_of_mem_int (X_zpow_mem_laurentSubalgebra _)), ?_⟩
    rw [pow_succ, Module.End.mul_apply, opK_of_mem_weightSpace C n i hz, map_smul, h, smul_smul,
      mul_comm]

end IntegrableModule.RootForm

/-- A scalar of a coefficient ring `A`, seen in the quantum group, acts on a module as its image
in the ground field. -/
theorem Uq.algebraMap_smul_eq {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
    (A : Type*) [CommRing A] {k : Type*} [Field k] [Algebra A k] (q : kˣ) (R : LatticeDatum C Λ)
    {T : Type*} [AddCommGroup T] [Module k T] [Module (Uq k q R) T]
    [IsScalarTower k (Uq k q R) T] (a : A) (t : T) :
    algebraMap A (Uq k q R) a • t = algebraMap A k a • t := by
  have := Uq.isScalarTower A q R
  rw [IsScalarTower.algebraMap_apply A k (Uq k q R), algebraMap_smul]

end QuantumGroup

namespace Tilting

open QuantumGroup IntegrableModule IntegrableModule.RootForm
open scoped TensorProduct

variable {I : Type*} {C : CartanDatum I} {n m : I → ℕ}
variable {T : Type*} [AddCommGroup T] [Module (RatFunc ℚ) T]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) T]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) T]
  (e : (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) ≃ₗ[RatFunc ℚ]
    T)

/-- The lattice `V_A(λ) ⊗ V_A(μ)`, `A = ℚ[q, q⁻¹]`, in a module `T` identified with
`V(λ) ⊗ V(μ)` by a linear isomorphism `e`: the span of the vectors `e (x ⊗ y)` with `x` and `y`
in the rational forms. -/
noncomputable def rationalTensorMap : Submodule (laurentSubalgebra ℚ ℚ) T :=
  Submodule.span (laurentSubalgebra ℚ ℚ)
    (Set.image2 (fun x y => e (x ⊗ₜ[RatFunc ℚ] y)) (rationalForm C n) (rationalForm C m))

omit [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) T]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) T] in
/-- The lattice of `T` is the image of the lattice of `V(λ) ⊗ V(μ)`. -/
theorem mem_rationalTensorMap_iff (t : T) :
    t ∈ rationalTensorMap e ↔ ∃ s ∈ rationalTensor C n m, e s = t := by
  have h : rationalTensorMap e = (rationalTensor C n m).map
      (e.toLinearMap.restrictScalars (laurentSubalgebra ℚ ℚ)) := by
    rw [rationalTensorMap, rationalTensor, Submodule.map_span, Set.image_image2]
    rfl
  rw [h, Submodule.mem_map]
  rfl

/-- If an element `X` of the quantum group acts on `T` through the operator `f` of
`V(λ) ⊗ V(μ)`, its divided powers act through the divided powers of `f`. -/
theorem dividedPower_smul_apply (v : (RatFunc ℚ)ˣ)
    {X : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    {f : Module.End (RatFunc ℚ)
      (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m)}
    (h : ∀ t, X • e t = e (f t)) (k : ℕ)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    dividedPowerB v X k • e t = e (dividedPowerB v f k t) := by
  have hp : ∀ (k : ℕ) (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ]
      IntegrableModule.RootForm C m), X ^ k • e t = e ((f ^ k) t) := by
    intro k
    induction k with
    | zero =>
      intro t
      rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ k ih =>
      intro t
      rw [pow_succ, pow_succ, mul_smul, h, ih, Module.End.mul_apply]
  rw [dividedPowerB, dividedPowerB, smul_assoc, hp, LinearMap.smul_apply, map_smul]

variable
  (hE : ∀ i t, Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • e t =
    e (tensorE C n m i t))
  (hF : ∀ i t, Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • e t =
    e (tensorF C n m i t))
  (hK : ∀ (μ : I →₀ ℤ) (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C m),
    Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • e (x ⊗ₜ[RatFunc ℚ] y) =
      e ((Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • x) ⊗ₜ[RatFunc ℚ]
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • y)))

include hE hF hK in
/-- **The lattice `V_A(λ) ⊗ V_A(μ)` is stable under Lusztig's form**, when the generators of the
quantum group act on `T` by Kashiwara's coproduct `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`,
`F_i ⊗ 1 + K_i ⊗ F_i`, `K_μ ⊗ K_μ`. -/
theorem smul_mem_rationalTensorMap
    {u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {t : T}
    (ht : t ∈ rationalTensorMap e) : u • t ∈ rationalTensorMap e := by
  induction hu using Algebra.adjoin_induction generalizing t with
  | mem u hu =>
    rcases hu with (⟨i, k, rfl⟩ | ⟨i, k, rfl⟩) | ⟨μ, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := (mem_rationalTensorMap_iff e t).1 ht
      rw [dividedPower_smul_apply e _ (hE i)]
      exact (mem_rationalTensorMap_iff e _).2
        ⟨_, dividedPower_tensorE_mem_rationalTensor i k hs, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := (mem_rationalTensorMap_iff e t).1 ht
      rw [dividedPower_smul_apply e _ (hF i)]
      exact (mem_rationalTensorMap_iff e _).2
        ⟨_, dividedPower_tensorF_mem_rationalTensor i k hs, rfl⟩
    · induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨x, hx, y, hy, rfl⟩ := ht
        rw [hK]
        exact Submodule.subset_span
          ⟨_, K_smul_mem_rationalForm C n μ hx, _, K_smul_mem_rationalForm C m μ hy, rfl⟩
      | zero =>
        rw [smul_zero]
        exact zero_mem _
      | add s t _ _ hs ht =>
        rw [smul_add]
        exact add_mem hs ht
      | smul a t _ ht =>
        have h : Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • a • t =
            a • Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • t :=
          smul_algebra_smul_comm (a : RatFunc ℚ) _ t
        rw [h]
        exact Submodule.smul_mem _ a ht
  | algebraMap a =>
    rw [Uq.algebraMap_smul_eq]
    exact Submodule.smul_mem _ a ht
  | add u w _ _ hu hw =>
    rw [add_smul]
    exact add_mem (hu ht) (hw ht)
  | mul u w _ _ hu hw =>
    rw [mul_smul]
    exact hu (hw ht)

/-- The span over `ℚ[q, q⁻¹]` of the vectors `u • e (v_λ ⊗ y)` with `u` in the negative part of
Lusztig's form and `y` in the rational form of `V(μ)`. -/
noncomputable def lowerSpan : Submodule (laurentSubalgebra ℚ ℚ) T :=
  Submodule.span (laurentSubalgebra ℚ ℚ)
    {t | ∃ u ∈ Uq.lusztigFormNeg ℚ ℚ (RootDatum.rootLattice C), ∃ y ∈ rationalForm C m,
      t = u • e (vector C n ⊗ₜ[RatFunc ℚ] y)}

/-- The span of the vectors `u • e (v_λ ⊗ y)` is stable under the divided powers of `F_i`. -/
theorem dividedPower_F_smul_mem_lowerSpan (i : I) (k : ℕ) {t : T} (ht : t ∈ lowerSpan e) :
    dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) k • t ∈
        lowerSpan e := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨u, hu, y, hy, rfl⟩ := ht
    rw [← mul_smul]
    exact Submodule.subset_span
      ⟨_, mul_mem (Algebra.subset_adjoin ⟨i, k, rfl⟩) hu, y, hy, rfl⟩
  | zero =>
    rw [smul_zero]
    exact zero_mem _
  | add s t _ _ hs ht =>
    rw [smul_add]
    exact add_mem hs ht
  | smul a t _ ht =>
    have h : dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) k • a • t =
        a • dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) k • t :=
      smul_algebra_smul_comm (a : RatFunc ℚ) _ t
    rw [h]
    exact Submodule.smul_mem _ a ht

include hF in
/-- The step of the induction on the first factor: if `P` is homogeneous and the vectors
`e (P v_λ ⊗ y)` lie in the span of the `u • e (v_λ ⊗ y)`, the same holds for `θ_i^(k) P`. -/
theorem tmul_mem_lowerSpan_of_dividedPower_mul (i : I) {P : LusztigAlgebraB C} {ν : I →₀ ℕ}
    (hPν : P ∈ LusztigAlgebraB.weightSpace C ν)
    (hP : ∀ y ∈ rationalForm C m, e ((P • vector C n) ⊗ₜ[RatFunc ℚ] y) ∈ lowerSpan e) (k : ℕ) :
    ∀ y ∈ rationalForm C m,
      e (((dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i) k * P) •
        vector C n) ⊗ₜ[RatFunc ℚ] y) ∈ lowerSpan e := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y hy
    have hx : ∀ j : ℕ, (dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i) j *
        P) • vector C n =
        dividedPowerB (genericParameter ℚ ^ C.d i) (opF C n i) j (P • vector C n) := by
      intro j
      rw [mul_smul, dividedPower_opF_apply]
    have key := dividedPower_smul_apply e (genericParameter ℚ ^ C.d i) (hF i) k
      ((P • vector C n) ⊗ₜ[RatFunc ℚ] y)
    rw [dividedPower_tensorF_tmul, Finset.sum_range_succ', map_add, map_sum, Nat.zero_mul,
      pow_zero, one_smul, pow_zero, Module.End.one_apply, Nat.sub_zero, dividedPower_zero,
      Module.End.one_apply, ← hx k] at key
    rw [← sub_eq_iff_eq_add'] at key
    rw [← key]
    refine sub_mem (dividedPower_F_smul_mem_lowerSpan e i k (hP y hy))
      (Submodule.sum_mem _ fun s hs => ?_)
    rw [Finset.mem_range] at hs
    have hz : (dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i)
        (k - (s + 1)) * P) • vector C n ∈ weightSpace C n (Finsupp.single i (k - (s + 1)) + ν) :=
      smul_vector_mem_weightSpace C n
        (LusztigAlgebraB.mul_mem_weightSpace C
          (LusztigAlgebraB.dividedPower_theta_mem_weightSpace C _ i _) hPν)
    obtain ⟨a, ha, hKz⟩ := exists_pow_opK_apply_eq i hz (s + 1)
    rw [← hx (k - (s + 1)), hKz, ← TensorProduct.smul_tmul', smul_smul, map_smul]
    exact (lowerSpan e).smul_mem
      (⟨_, mul_mem (pow_mem (qUnit_mem_laurentSubalgebra C i) _) ha⟩ : laurentSubalgebra ℚ ℚ)
      (ih (k - (s + 1)) (by omega) _ (dividedPower_opF_mem_rationalForm C m i (s + 1) hy))

include hF in
/-- **The lattice `V_A(λ) ⊗ V_A(μ)` is generated over the negative part of Lusztig's form by
the vectors `v_λ ⊗ y`**, `y` in the rational form of `V(μ)`. -/
theorem rationalTensorMap_le_lowerSpan : rationalTensorMap e ≤ lowerSpan e := by
  have good : ∀ P ∈ Submonoid.closure {x : LusztigAlgebraB C | ∃ (i : I) (k : ℕ), x =
      dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i) k},
      (∃ ν, P ∈ LusztigAlgebraB.weightSpace C ν) ∧
        ∀ y ∈ rationalForm C m, e ((P • vector C n) ⊗ₜ[RatFunc ℚ] y) ∈ lowerSpan e := by
    intro P hP
    induction hP using Submonoid.closure_induction_left with
    | one =>
      refine ⟨⟨0, LusztigAlgebraB.one_mem_weightSpace C⟩, fun y hy => ?_⟩
      rw [one_smul]
      exact Submodule.subset_span ⟨1, one_mem _, y, hy, (one_smul _ _).symm⟩
    | mul_left x hx P _ ih =>
      obtain ⟨i, k, rfl⟩ := hx
      obtain ⟨⟨ν, hν⟩, hP⟩ := ih
      exact ⟨⟨_, LusztigAlgebraB.mul_mem_weightSpace C
        (LusztigAlgebraB.dividedPower_theta_mem_weightSpace C _ i k) hν⟩,
        tmul_mem_lowerSpan_of_dividedPower_mul e hF i hν hP k⟩
  have all : ∀ P ∈ (LusztigAlgebraB.rationalForm C).toSubmodule, ∀ y ∈ rationalForm C m,
      e ((P • vector C n) ⊗ₜ[RatFunc ℚ] y) ∈ lowerSpan e := by
    have hspan : (LusztigAlgebraB.rationalForm C).toSubmodule =
        Submodule.span (laurentSubalgebra ℚ ℚ)
          (Submonoid.closure {x : LusztigAlgebraB C | ∃ (i : I) (k : ℕ), x =
            dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i) k} :
              Set (LusztigAlgebraB C)) :=
      Algebra.adjoin_eq_span _ _
    intro P hP
    rw [hspan] at hP
    induction hP using Submodule.span_induction with
    | mem P hP => exact (good P hP).2
    | zero =>
      intro y _
      rw [zero_smul, TensorProduct.zero_tmul, map_zero]
      exact zero_mem _
    | add P Q _ _ hP hQ =>
      intro y hy
      rw [add_smul, TensorProduct.add_tmul, map_add]
      exact add_mem (hP y hy) (hQ y hy)
    | smul a P _ hP =>
      intro y hy
      have h : e (((a • P) • vector C n) ⊗ₜ[RatFunc ℚ] y) =
          a • e ((P • vector C n) ⊗ₜ[RatFunc ℚ] y) := by
        show e ((((a : RatFunc ℚ) • P) • vector C n) ⊗ₜ[RatFunc ℚ] y) =
          (a : RatFunc ℚ) • e ((P • vector C n) ⊗ₜ[RatFunc ℚ] y)
        rw [smul_assoc, ← TensorProduct.smul_tmul', map_smul]
      rw [h]
      exact Submodule.smul_mem _ a (hP y hy)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n _ hx
  exact all P hP y hy

variable {Ψ : T →+ T}
  (hΨs : ∀ (a : RatFunc ℚ) (t : T), Ψ (a • t) = ratFuncBar a • Ψ t)
  (hΨF : ∀ i t, Ψ (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • t) =
    Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • Ψ t)
  (hΨv : ∀ y : IntegrableModule.RootForm C m, Ψ (e (vector C n ⊗ₜ[RatFunc ℚ] y)) =
    e (vector C n ⊗ₜ[RatFunc ℚ] IntegrableModule.RootForm.bar C m y))

include hΨs hΨF in
/-- An additive map of `T` that is semilinear for the bar involution of `ℚ(q)` and commutes with
the `F_i` commutes with their divided powers. -/
theorem map_dividedPower_F_smul (i : I) (k : ℕ) (t : T) :
    Ψ (dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) k • t) =
      dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) k • Ψ t := by
  have hp : ∀ (k : ℕ) (t : T),
      Ψ (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ k • t) =
        Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ k • Ψ t := by
    intro k
    induction k with
    | zero =>
      intro t
      rw [pow_zero, one_smul, one_smul]
    | succ k ih =>
      intro t
      rw [pow_succ, mul_smul, ih, hΨF, ← mul_smul]
  rw [dividedPower_eq_inv_smul, smul_assoc, hΨs, hp, map_inv₀,
    LusztigAlgebraB.ratFuncBar_qFactorial, smul_assoc]

include hE hF hK hΨs hΨF hΨv in
/-- **The bar map preserves the lattice** `V_A(λ) ⊗ V_A(μ)`: an additive map of `T` that is
semilinear for the bar involution of `ℚ(q)`, commutes with the `F_i` and sends `v_λ ⊗ y` to
`v_λ ⊗ bar y`. -/
theorem map_mem_rationalTensorMap {t : T} (ht : t ∈ rationalTensorMap e) :
    Ψ t ∈ rationalTensorMap e := by
  have key : ∀ u ∈ Uq.lusztigFormNeg ℚ ℚ (RootDatum.rootLattice C), ∀ t : T,
      Ψ t ∈ rationalTensorMap e → Ψ (u • t) ∈ rationalTensorMap e := by
    intro u hu
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨i, k, rfl⟩ := hu
      intro t ht
      rw [map_dividedPower_F_smul hΨs hΨF]
      exact smul_mem_rationalTensorMap e hE hF hK (Uq.dividedPower_F_mem_lusztigForm i k) ht
    | algebraMap a =>
      intro t ht
      rw [Uq.algebraMap_smul_eq, hΨs]
      exact Submodule.smul_mem _
        (⟨_, ratFuncBar_mem_laurentSubalgebra_rat a.2⟩ : laurentSubalgebra ℚ ℚ) ht
    | add u w _ _ hu hw =>
      intro t ht
      rw [add_smul, map_add]
      exact add_mem (hu t ht) (hw t ht)
    | mul u w _ _ hu hw =>
      intro t ht
      rw [mul_smul]
      exact hu _ (hw t ht)
  have ht' := rationalTensorMap_le_lowerSpan e hF ht
  clear ht
  induction ht' using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨u, hu, y, hy, rfl⟩ := ht
    refine key u hu _ ?_
    rw [hΨv]
    exact Submodule.subset_span
      ⟨_, vector_mem_dividedPowerSpan C n _, _, bar_mem_rationalForm C m hy, rfl⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add s t _ _ hs ht =>
    rw [map_add]
    exact add_mem hs ht
  | smul a t _ ht =>
    have h : Ψ (a • t) = ratFuncBar a • Ψ t := hΨs a t
    rw [h]
    exact Submodule.smul_mem _
      (⟨_, ratFuncBar_mem_laurentSubalgebra_rat a.2⟩ : laurentSubalgebra ℚ ℚ) ht

include hF hΨs hΨF hΨv in
/-- **The bar map is an involution**: an additive map of `T` that is semilinear for the bar
involution of `ℚ(q)`, commutes with the `F_i` and sends `v_λ ⊗ y` to `v_λ ⊗ bar y` is its own
inverse, because its square is linear, commutes with the `F_i` and fixes the vectors `v_λ ⊗ y`,
which generate. -/
theorem apply_apply_eq_of_semilinear (t : T) : Ψ (Ψ t) = t := by
  let Fix : Submodule (RatFunc ℚ) T :=
    { carrier := {t | Ψ (Ψ t) = t}
      add_mem' := fun {s t} hs ht => by
        rw [Set.mem_ofPred_eq] at hs ht ⊢
        rw [map_add, map_add, hs, ht]
      zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, map_zero]
      smul_mem' := fun a t ht => by
        rw [Set.mem_ofPred_eq] at ht ⊢
        rw [hΨs, hΨs, ratFuncBar_ratFuncBar, ht] }
  have key : ∀ u ∈ Uq.lusztigFormNeg ℚ ℚ (RootDatum.rootLattice C), ∀ t : T,
      Ψ (Ψ (u • t)) = u • Ψ (Ψ t) := by
    intro u hu
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨i, k, rfl⟩ := hu
      intro t
      rw [map_dividedPower_F_smul hΨs hΨF, map_dividedPower_F_smul hΨs hΨF]
    | algebraMap a =>
      intro t
      rw [Uq.algebraMap_smul_eq, hΨs, hΨs, ratFuncBar_ratFuncBar, Uq.algebraMap_smul_eq]
    | add u w _ _ hu hw =>
      intro t
      rw [add_smul, map_add, map_add, hu, hw, add_smul]
    | mul u w _ _ hu hw =>
      intro t
      rw [mul_smul, hu, hw, mul_smul]
  have hW : ∀ t ∈ lowerSpan e, t ∈ Fix := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨u, hu, y, hy, rfl⟩ := ht
      show Ψ (Ψ (u • e (vector C n ⊗ₜ[RatFunc ℚ] y))) = u • e (vector C n ⊗ₜ[RatFunc ℚ] y)
      rw [key u hu, hΨv, hΨv, bar_bar]
    | zero => exact zero_mem _
    | add s t _ _ hs ht => exact add_mem hs ht
    | smul a t _ ht => exact Fix.smul_mem (a : RatFunc ℚ) ht
  have h1 : ∀ x ∈ rationalForm C n, ∀ y : IntegrableModule.RootForm C m,
      e (x ⊗ₜ[RatFunc ℚ] y) ∈ Fix := by
    intro x hx y
    have hy : y ∈ Submodule.span (RatFunc ℚ)
        (dividedPowerSpan C m (laurentSubalgebra ℚ ℚ) : Set (IntegrableModule.RootForm C m)) := by
      rw [span_dividedPowerSpan]
      trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      exact hW _ (rationalTensorMap_le_lowerSpan e hF
        (Submodule.subset_span ⟨x, hx, y, hy, rfl⟩))
    | zero =>
      rw [TensorProduct.tmul_zero, map_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [TensorProduct.tmul_add, map_add]
      exact add_mem hy hz
    | smul c y _ hy =>
      rw [TensorProduct.tmul_smul, map_smul]
      exact Fix.smul_mem c hy
  have h2 : ∀ (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C m),
      e (x ⊗ₜ[RatFunc ℚ] y) ∈ Fix := by
    intro x y
    have hx : x ∈ Submodule.span (RatFunc ℚ)
        (dividedPowerSpan C n (laurentSubalgebra ℚ ℚ) : Set (IntegrableModule.RootForm C n)) := by
      rw [span_dividedPowerSpan]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact h1 x hx y
    | zero =>
      rw [TensorProduct.zero_tmul, map_zero]
      exact zero_mem _
    | add x z _ _ hx hz =>
      rw [TensorProduct.add_tmul, map_add]
      exact add_mem hx hz
    | smul c x _ hx =>
      rw [← TensorProduct.smul_tmul', map_smul]
      exact Fix.smul_mem c hx
  have h3 : ∀ s : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m,
      e s ∈ Fix := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | tmul x y => exact h2 x y
    | add s t hs ht =>
      rw [map_add]
      exact add_mem hs ht
  have h4 := h3 (e.symm t)
  rwa [e.apply_symm_apply] at h4

end Tilting

namespace Tilting

open QuantumGroup IntegrableModule IntegrableModule.RootForm
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- The lattice `V_A'(n) ⊗ V_A'(m)` of `V(n) ⊗ V(m)` over `A' = ℚ[q, q⁻¹]`. -/
noncomputable def tensorRationalForm : Submodule (laurentSubalgebra ℚ ℚ) (TensorMinus C n m) :=
  Submodule.span (laurentSubalgebra ℚ ℚ)
    (Set.image2 (fun x y => TensorMinus.mk C n m (x ⊗ₜ[RatFunc ℚ] y))
      (IntegrableModule.RootForm.rationalForm C n) (IntegrableModule.RootForm.rationalForm C m))

/-- The lattice of `V(n) ⊗ V(m)` is the lattice of the identification
`Tilting.TensorMinus.mk`. -/
theorem tensorRationalForm_eq_rationalTensorMap :
    tensorRationalForm C n m = rationalTensorMap (TensorMinus.mk C n m) :=
  rfl

variable {C n m}

/-- **The lattice `V_A'(n) ⊗ V_A'(m)` is stable under Lusztig's form.** -/
theorem smul_mem_tensorRationalForm {u : Uq (RatFunc ℚ) (genericParameter ℚ)
    (RootDatum.rootLattice C)} (hu : u ∈ Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
    {t : TensorMinus C n m} (ht : t ∈ tensorRationalForm C n m) :
    u • t ∈ tensorRationalForm C n m :=
  smul_mem_rationalTensorMap (TensorMinus.mk C n m) (TensorMinus.E_smul_mk C n m)
    (TensorMinus.F_smul_mk C n m) (TensorMinus.K_smul_mk_tmul C n m) hu ht

/-- **The bar map of `V(n) ⊗ V(m)` preserves the lattice `V_A'(n) ⊗ V_A'(m)`.** -/
theorem IsTensorBar.map_mem_tensorRationalForm {Ψ : TensorMinus C n m →+ TensorMinus C n m}
    (hΨ : IsTensorBar C n m Ψ) {t : TensorMinus C n m} (ht : t ∈ tensorRationalForm C n m) :
    Ψ t ∈ tensorRationalForm C n m :=
  map_mem_rationalTensorMap (TensorMinus.mk C n m) (TensorMinus.E_smul_mk C n m)
    (TensorMinus.F_smul_mk C n m) (TensorMinus.K_smul_mk_tmul C n m) hΨ.map_smul hΨ.map_F
    hΨ.map_vector_tmul ht

/-- **The bar map of `V(n) ⊗ V(m)` is an involution**: its square is linear, commutes with the
`F_i` and fixes the generators `v_n ⊗ y`. -/
theorem IsTensorBar.involutive {Ψ : TensorMinus C n m →+ TensorMinus C n m}
    (hΨ : IsTensorBar C n m Ψ) (t : TensorMinus C n m) : Ψ (Ψ t) = t :=
  apply_apply_eq_of_semilinear (TensorMinus.mk C n m) (TensorMinus.F_smul_mk C n m)
    hΨ.map_smul hΨ.map_F hΨ.map_vector_tmul t

end Tilting
