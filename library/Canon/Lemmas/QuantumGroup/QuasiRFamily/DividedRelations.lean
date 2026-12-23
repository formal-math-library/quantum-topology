/-
The relations of the quasi-R-matrix with all divided powers, at any unit of a commutative ring.
-/
import Canon.Lemmas.Hopf.SubalgebraTriple
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorRep
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Relations

/-!
# The quasi-R-matrix and the divided powers

The relation `(a + b Tᵅ) Θ = Θ (a' + b' Tᵅ)`, `Tᵅ` the shift of the degree by `α`, of a family
`Θ` implies the one of the `n`-th divided powers of both sides, which the quantum binomial theorem
expands.  Over `ℚ(X)` this gives the relations of the quasi-R-matrix with `E_i^(n)` and
`F_i^(n)`; their coefficients are integral, so they hold at every unit, where the divided powers
are generators of their own.

## Main results

* `QuantumGroup.sum_dividedPower_mul_shift`: the expansion.
* `QuantumGroup.RestrictedUq.IsQuasiRMatrix.sum_dividedE_mul`,
  `QuantumGroup.RestrictedUq.IsQuasiRMatrix.sum_dividedF_mul`: the relations on representations.
-/

open scoped TensorProduct

namespace QuantumGroup

section shift

variable {k U G : Type*} [Field k] [Ring U] [Algebra k U] [AddCommGroup G]

/-- `f ↦ (ν ↦ a f (ν - α))`. -/
private def shiftLeft (a : U) (α : G) : Module.End k (G → U) where
  toFun f ν := a * f (ν - α)
  map_add' f g := funext fun ν => by simp [mul_add]
  map_smul' c f := funext fun ν => by simp

/-- `f ↦ (ν ↦ f (ν - α) a)`. -/
private def shiftRight (a : U) (α : G) : Module.End k (G → U) where
  toFun f ν := f (ν - α) * a
  map_add' f g := funext fun ν => by simp [add_mul]
  map_smul' c f := funext fun ν => by simp

private theorem shiftLeft_pow (a : U) (α : G) (m : ℕ) (f : G → U) (ν : G) :
    (shiftLeft (k := k) a α ^ m) f ν = a ^ m * f (ν - m • α) := by
  induction m generalizing f ν with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [shiftLeft, pow_succ, mul_assoc, succ_nsmul, sub_sub]

private theorem shiftRight_pow (a : U) (α : G) (m : ℕ) (f : G → U) (ν : G) :
    (shiftRight (k := k) a α ^ m) f ν = f (ν - m • α) * a ^ m := by
  induction m generalizing f ν with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [shiftRight, pow_succ', mul_assoc, succ_nsmul, sub_sub]

/-- **Divided powers of a relation with a shift.**  If `b a = v² a b`, `b' a' = v⁻² a' b'` and
`a Θ ν + b Θ (ν - α) = Θ ν a' + Θ (ν - α) b'` in every degree, the `n`-th divided powers of
both sides agree on `Θ`. -/
theorem sum_dividedPower_mul_shift (v : kˣ) {a b a' b' : U} {α : G} {Θ : G → U}
    (hba : b * a = ((v : k) ^ 2) • (a * b))
    (hba' : b' * a' = (((v⁻¹ : kˣ) : k) ^ 2) • (a' * b'))
    (hrel : ∀ ν, a * Θ ν + b * Θ (ν - α) = Θ ν * a' + Θ (ν - α) * b') {n : ℕ}
    (hn : qFactorial v n ≠ 0) (ν : G) :
    ∑ s ∈ Finset.range (n + 1), ((v : k) ^ (s * (n - s))) •
        (dividedPowerB v a s * dividedPowerB v b (n - s) * Θ (ν - (n - s) • α)) =
      ∑ s ∈ Finset.range (n + 1), (((v⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        (Θ (ν - s • α) * (dividedPowerB v a' (n - s) * dividedPowerB v b' s)) := by
  have hL := inv_qFactorial_smul_add_pow_of_qcomm v (x := shiftLeft (k := k) a (0 : G))
    (y := shiftLeft (k := k) b α)
    (LinearMap.ext fun f => funext fun μ => by simp [shiftLeft, ← mul_assoc, hba]) n hn
  have hR := inv_qFactorial_smul_add_pow_of_qcomm v⁻¹ (x := shiftRight (k := k) b' α)
    (y := shiftRight (k := k) a' (0 : G))
    (LinearMap.ext fun f => funext fun μ => by simp [shiftRight, mul_assoc, hba']) n
    (by rwa [qFactorial_inv])
  simp only [qFactorial_inv] at hR
  have hc : Commute (shiftLeft (k := k) a (0 : G) + shiftLeft (k := k) b α)
      (shiftRight (k := k) b' α + shiftRight (k := k) a' (0 : G)) :=
    LinearMap.ext fun f => funext fun μ => by
      simp [shiftLeft, shiftRight, mul_add, add_mul, mul_assoc]
      abel
  have h1 : (shiftLeft (k := k) a (0 : G) + shiftLeft (k := k) b α) Θ =
      (shiftRight (k := k) b' α + shiftRight (k := k) a' (0 : G)) Θ := funext fun μ => by
    simp [shiftLeft, shiftRight, hrel μ, add_comm]
  have h2 : ∀ m, ((shiftLeft (k := k) a (0 : G) + shiftLeft (k := k) b α) ^ m) Θ =
      ((shiftRight (k := k) b' α + shiftRight (k := k) a' (0 : G)) ^ m) Θ := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      exact (LinearMap.congr_fun (hc.pow_right m).eq Θ).trans (congrArg _ h1)
  have h3 := congrFun (congrArg (fun x => (qFactorial v n)⁻¹ • x) (h2 n)) ν
  simp only [← LinearMap.smul_apply, hL, hR] at h3
  simpa [LinearMap.sum_apply, shiftLeft_pow, shiftRight_pow, dividedPower_eq_inv_smul,
    mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm] using h3

end shift

variable {I : Type*} [Fintype I] {C : CartanDatum I}

namespace RestrictedUq

open Hopf

variable {k : Type*} [CommRing k] {q : kˣ} {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [DecidableEq I]
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice C) k q}
  (ρ : RestrictedUq (RootDatum.rootLattice C) k q →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k q →ₐ[k] Module.End k W)


omit [Fintype I] [DecidableEq I] in
private theorem dividedPower_tmul_one (d : ℕ) (x : Uq (RatFunc ℚ) (genericParameter ℚ)
    (RootDatum.rootLattice C))
    (n : ℕ) :
    dividedPowerB (genericParameter ℚ ^ d) (x ⊗ₜ[RatFunc ℚ] (1 : Uq _ (genericParameter ℚ)
        (RootDatum.rootLattice C))) n =
      dividedPowerB (genericParameter ℚ ^ d) x n ⊗ₜ[RatFunc ℚ] 1 := by
  rw [dividedPowerB, dividedPowerB, Algebra.TensorProduct.tmul_pow, one_pow,
    TensorProduct.smul_tmul']

omit [Fintype I] [DecidableEq I] in
private theorem dividedPower_tmul (d : ℕ) (x y : Uq (RatFunc ℚ) (genericParameter ℚ)
    (RootDatum.rootLattice C)) (n : ℕ) :
    dividedPowerB (genericParameter ℚ ^ d) (x ⊗ₜ[RatFunc ℚ] y) n =
      (x ^ n) ⊗ₜ[RatFunc ℚ] dividedPowerB (genericParameter ℚ ^ d) y n := by
  rw [dividedPowerB, dividedPowerB, Algebra.TensorProduct.tmul_pow, TensorProduct.tmul_smul]

omit [Fintype I] [DecidableEq I] in
private theorem dividedPower_tmul' (d : ℕ) (x y : Uq (RatFunc ℚ) (genericParameter ℚ)
    (RootDatum.rootLattice C)) (n : ℕ) :
    dividedPowerB (genericParameter ℚ ^ d) (x ⊗ₜ[RatFunc ℚ] y) n =
      dividedPowerB (genericParameter ℚ ^ d) x n ⊗ₜ[RatFunc ℚ] (y ^ n) := by
  rw [dividedPowerB, dividedPowerB, Algebra.TensorProduct.tmul_pow, TensorProduct.smul_tmul']

omit [DecidableEq I] in
/-- An expanded relation over `ℚ(X)` with integral coefficients holds in the tensor square of the
integral form. -/
private theorem integral_shift
    (θ : (I →₀ ℤ) → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) ⊗[laurentSubalgebra ℤ ℚ]
        Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
  (Θ₀ : (I →₀ ℤ) → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (hC : C.IsFiniteType) (d n : ℕ) (ν α : I →₀ ℤ)
    (u u' w w' : ℕ → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (hθ : haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      ∀ μ, (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)).tensorVal (K := RatFunc ℚ) (θ μ) = Θ₀ μ)
    (hrel : ∑ s ∈ Finset.range (n + 1), (((genericParameter ℚ ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
          (s * (n - s))) • ((u s).1 ⊗ₜ[RatFunc ℚ] (u' s).1 * Θ₀ (ν - (n - s) • α)) =
        ∑ s ∈ Finset.range (n + 1), ((((genericParameter ℚ ^ d)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
          (s * (n - s))) • (Θ₀ (ν - s • α) * ((w s).1 ⊗ₜ[RatFunc ℚ] (w' s).1))) :
    ∑ s ∈ Finset.range (n + 1),
        (((parameterUnit ^ d : (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ) ^
          (s * (n - s))) • ((u s ⊗ₜ[laurentSubalgebra ℤ ℚ] u' s) * θ (ν - (n - s) • α)) =
      ∑ s ∈ Finset.range (n + 1),
        ((((parameterUnit ^ d)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ) ^
          (s * (n - s))) • (θ (ν - s • α) * (w s ⊗ₜ[laurentSubalgebra ℤ ℚ] w' s)) := by
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  have := Uq.free_lusztigForm hC (RootDatum.rootLattice C)
  refine (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)).tensorVal_injective (K := RatFunc ℚ) ?_
  have key : ∀ (a : laurentSubalgebra ℤ ℚ) (z : Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)), (a : RatFunc ℚ) • z = a • z :=
    fun a z => algebraMap_smul (RatFunc ℚ) a z
  rw [map_sum, map_sum]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans (hrel.trans
    (Finset.sum_congr rfl fun s _ => ?_))
  · rw [map_smul, map_mul, Subalgebra.tensorVal_tmul, hθ, ← coe_parameterUnit_pow, key]
  · rw [map_smul, map_mul, Subalgebra.tensorVal_tmul, hθ, ← coe_parameterUnit_inv_pow, key]

omit [DecidableEq I] in
/-- An expanded relation over `ℚ(X)` with integral coefficients holds on representations. -/
theorem IsQuasiRMatrix.specialize_shift (hC : C.IsFiniteType) (h : IsQuasiRMatrix C k q Θ)
    (d n : ℕ) (ν α : I →₀ ℤ) (u u' w w' : ℕ → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (hrel : ∀ Θ₀, Uq.IsQuasiRMatrix (RatFunc ℚ) (genericParameter ℚ) C Θ₀ →
      ∑ s ∈ Finset.range (n + 1), (((genericParameter ℚ ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
          (s * (n - s))) • ((u s).1 ⊗ₜ[RatFunc ℚ] (u' s).1 * Θ₀ (ν - (n - s) • α)) =
        ∑ s ∈ Finset.range (n + 1), ((((genericParameter ℚ ^ d)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
          (s * (n - s))) • (Θ₀ (ν - s • α) * ((w s).1 ⊗ₜ[RatFunc ℚ] (w' s).1))) :
    ∑ s ∈ Finset.range (n + 1), (((q ^ d : kˣ) : k) ^ (s * (n - s))) •
        (TensorProduct.map (ρ (ofLusztigForm _ k q (u s))) (σ (ofLusztigForm _ k q (u' s))) *
          extTensorRep ρ σ (Θ (ν - (n - s) • α))) =
      ∑ s ∈ Finset.range (n + 1), ((((q ^ d)⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        (extTensorRep ρ σ (Θ (ν - s • α)) *
          TensorProduct.map (ρ (ofLusztigForm _ k q (w s))) (σ (ofLusztigForm _ k q (w' s)))) := by
  let _ := specializationAlgebra k q
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  obtain ⟨Θ₀, h₀, hν⟩ := h.exists_isSpecialization hC
  choose N x y _ hΘ₀ hΘ using hν
  let S := Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)
  let θ : (I →₀ ℤ) → S ⊗[laurentSubalgebra ℤ ℚ] S := fun μ => ∑ t, x μ t ⊗ₜ y μ t
  have hS := integral_shift θ Θ₀ hC d n ν α u u' w w' (fun μ => by
    rw [hΘ₀ μ, map_sum]
    rfl) (hrel Θ₀ h₀)
  let ρ' : k ⊗[laurentSubalgebra ℤ ℚ] S →ₐ[k] Module.End k V := ρ
  let σ' : k ⊗[laurentSubalgebra ℤ ℚ] S →ₐ[k] Module.End k W := σ
  have hp : ∀ μ, S.pairRep ρ' σ' (θ μ) = extTensorRep ρ σ (Θ μ) := fun μ => by
    refine (map_sum (S.pairRep ρ' σ') _ _).trans ?_
    exact ((congrArg (extTensorRep ρ' σ') (hΘ μ)).trans (map_sum (extTensorRep ρ' σ') _ _)).symm
  have key := congrArg (S.pairRep ρ' σ') hS
  rw [map_sum, map_sum] at key
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (key.trans
    (Finset.sum_congr rfl fun s _ => ?_))
  · rw [S.pairRep_smul, map_mul, hp, S.pairRep_tmul,
      ← specializationHom_parameterUnit_pow (B := k) (ζ := q)]
    rfl
  · rw [S.pairRep_smul, map_mul, hp, S.pairRep_tmul,
      ← specializationHom_parameterUnit_inv_pow (B := k) (ζ := q)]
    rfl

omit [DecidableEq I] in
/-- **The relation of the quasi-R-matrix with `E_i^(n)`** on representations. -/
theorem IsQuasiRMatrix.sum_dividedE_mul (hC : C.IsFiniteType) (h : IsQuasiRMatrix C k q Θ)
    (ν : I →₀ ℤ) (i : I) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (((q ^ C.d i : kˣ) : k) ^ (s * (n - s))) •
        (TensorProduct.map (ρ (E (RootDatum.rootLattice C) k q i s * K (RootDatum.rootLattice C) k
            q (((RootDatum.rootLattice C)).root i) ^ (n - s)))
            (σ (E (RootDatum.rootLattice C) k q i (n - s))) *
          extTensorRep ρ σ (Θ (ν - (n - s) • ((RootDatum.rootLattice C)).root i))) =
      ∑ s ∈ Finset.range (n + 1), ((((q ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        (extTensorRep ρ σ (Θ (ν - s • ((RootDatum.rootLattice C)).root i)) *
          TensorProduct.map (ρ (E (RootDatum.rootLattice C) k q i (n - s) * K
              (RootDatum.rootLattice C) k q (-((RootDatum.rootLattice C)).root i) ^ s))
            (σ (E (RootDatum.rootLattice C) k q i s))) := by
  let e : ℕ → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := fun s => ⟨_,
      Uq.dividedPower_E_mem_lusztigForm i s⟩
  let κ : (I →₀ ℤ) → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := fun μ => ⟨_,
      Uq.K_mem_lusztigForm μ⟩
  have hv : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have key := h.specialize_shift ρ σ hC (C.d i) n ν (((RootDatum.rootLattice C)).root i)
    (fun s => e s * κ (((RootDatum.rootLattice C)).root i) ^ (n - s)) (fun s => e (n - s))
    (fun s => e (n - s) * κ (-((RootDatum.rootLattice C)).root i) ^ s) e fun Θ₀ h₀ => by
      refine Eq.trans ?_ ((sum_dividedPower_mul_shift (genericParameter ℚ ^ C.d i) ?_ ?_
        (fun μ => h₀.comul_E_mul μ i) hv ν).trans ?_)
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [dividedPower_tmul_one, dividedPower_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl
      · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, Uq.K_mul_E, ← TensorProduct.smul_tmul', Uq.pairing_root_self, ←
              Units.val_pow_eq_pow_val,
          ← pow_mul, ← zpow_natCast]
        congr 2
        push_cast
        ring_nf
      · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, Uq.K_mul_E, ← TensorProduct.smul_tmul', map_neg, Uq.pairing_root_self, zpow_neg,
          ← Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, ← zpow_natCast]
        congr 3
        push_cast
        ring_nf
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [dividedPower_tmul_one, dividedPower_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl
  simp only [map_mul, map_pow] at key ⊢
  exact key

omit [DecidableEq I] in
/-- **The relation of the quasi-R-matrix with `F_i^(n)`** on representations. -/
theorem IsQuasiRMatrix.sum_dividedF_mul (hC : C.IsFiniteType) (h : IsQuasiRMatrix C k q Θ)
    (ν : I →₀ ℤ) (i : I) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (((q ^ C.d i : kˣ) : k) ^ (s * (n - s))) •
        (TensorProduct.map (ρ (F (RootDatum.rootLattice C) k q i (n - s)))
            (σ (F (RootDatum.rootLattice C) k q i s * K (RootDatum.rootLattice C) k q
                (-((RootDatum.rootLattice C)).root i) ^ (n - s))) *
          extTensorRep ρ σ (Θ (ν - (n - s) • ((RootDatum.rootLattice C)).root i))) =
      ∑ s ∈ Finset.range (n + 1), ((((q ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        (extTensorRep ρ σ (Θ (ν - s • ((RootDatum.rootLattice C)).root i)) *
          TensorProduct.map (ρ (F (RootDatum.rootLattice C) k q i s))
            (σ (F (RootDatum.rootLattice C) k q i (n - s) * K (RootDatum.rootLattice C) k q
                (((RootDatum.rootLattice C)).root i) ^ s))) := by
  let f : ℕ → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := fun s => ⟨_,
      Uq.dividedPower_F_mem_lusztigForm i s⟩
  let κ : (I →₀ ℤ) → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) := fun μ => ⟨_,
      Uq.K_mem_lusztigForm μ⟩
  have hv : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have key := h.specialize_shift ρ σ hC (C.d i) n ν (((RootDatum.rootLattice C)).root i)
    (fun s => f (n - s)) (fun s => f s * κ (-((RootDatum.rootLattice C)).root i) ^ (n - s)) f
    (fun s => f (n - s) * κ (((RootDatum.rootLattice C)).root i) ^ s) fun Θ₀ h₀ => by
      refine Eq.trans ?_ ((sum_dividedPower_mul_shift (genericParameter ℚ ^ C.d i) ?_ ?_
        (fun μ => h₀.comul_F_mul μ i) hv ν).trans ?_)
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [dividedPower_tmul, dividedPower_tmul', Algebra.TensorProduct.tmul_mul_tmul, one_pow,
          one_mul]
        rfl
      · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, Uq.K_mul_F, TensorProduct.tmul_smul, map_neg, Uq.pairing_root_self, neg_neg,
          ← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast]
        congr 2
        push_cast
        ring_nf
      · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, Uq.K_mul_F, TensorProduct.tmul_smul, Uq.pairing_root_self, zpow_neg,
          ← Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, ← zpow_natCast]
        congr 3
        push_cast
        ring_nf
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [dividedPower_tmul, dividedPower_tmul', Algebra.TensorProduct.tmul_mul_tmul, one_pow,
          one_mul]
        rfl
  simp only [map_mul, map_pow] at key ⊢
  exact key

end RestrictedUq

end QuantumGroup
