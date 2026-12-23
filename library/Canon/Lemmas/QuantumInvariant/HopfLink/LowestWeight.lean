/-
The braiding of a quantum group at the lowest weight of a module.
-/
import Canon.Lemmas.QuantumInvariant.BraidingIntertwiner
import Canon.Lemmas.QuantumInvariant.DiagFactor
import Canon.Lemmas.QuantumInvariant.HighestWeightUnique
import Canon.Lemmas.QuantumInvariant.SingularFactor
import Canon.Lemmas.QuantumInvariant.TwistedTrace

/-!
# The braiding at a lowest weight

Let `z` be a vector of weight `κ` that every `F_i` kills, and `P` a projection onto the weight `κ`
that kills every `E_i` from the left.  The braiding moves a vector of weight `ν` across `z` by the
scalar `v ^ (κ, ν)`, and `P` reads the same scalar on the way back, so the square of the braiding
around `z` has a partial trace that is a sum over weights.

## Main definitions

* `QuantumGroup.weightScalar f`: the matrix that acts on the vectors of weight `ν` by `f ν`.

## Main results

* `QuantumGroup.kronecker_one_mul_braiding`: the braiding after a projection onto a lowest weight.
* `QuantumGroup.mul_twistedTrace_braiding_sq_mulVec`: the partial trace of its square.
-/

open scoped TensorProduct Kronecker

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- A matrix that kills the `E_i` from the left multiplies the elements of the positive part by
their counit. -/
theorem mul_map_of_mem_posPart {P : Matrix ι ι K}
    (hP : ∀ i, P * ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = 0)
    {x : Uq K (s ^ C.index) (RootDatum.rootLattice C)}
    (hx : x ∈ Uq.posPart K (s ^ C.index) (RootDatum.rootLattice C)) :
    P * ρ x = Uq.counit K (s ^ C.index) (RootDatum.rootLattice C) x • P := by
  change x ∈ Algebra.adjoin K (Set.range _) at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hP i, Uq.counit_E i, zero_smul]
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      mul_one]
    rfl
  | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, map_add, add_smul]
  | mul x y _ _ hx hy =>
    rw [map_mul, ← mul_assoc, hx, Matrix.smul_mul, hy, smul_smul, map_mul]

omit [Fintype I] [DecidableEq I] in
/-- A sum `∑_t c_t • A_t ⊗ B_t` with `c_0 = 1`, `A_0 = B_0 = 1` and `A_t = 0` for large `t`
is absorbed by `P ⊗ 1` when `P A_t = 0` for `t ≠ 0`. -/
theorem tmul_one_mul_finsum (c : ℕ → K) (A B : ℕ → Matrix ι ι K) (hc : c 0 = 1)
    (hA : A 0 = 1) (hB : B 0 = 1) {N : ℕ} (hN : ∀ t, N ≤ t → A t = 0) (P : Matrix ι ι K)
    (h : ∀ t, t ≠ 0 → P * A t = 0) :
    (P ⊗ₜ[K] (1 : Matrix ι ι K)) * ∑ᶠ t : ℕ, c t • (A t ⊗ₜ[K] B t) = P ⊗ₜ[K] 1 := by
  have hs : (Function.support fun t : ℕ => c t • (A t ⊗ₜ[K] B t)) ⊆
      ((Finset.range (N + 1) : Finset ℕ) : Set ℕ) := by
    intro t ht
    rw [Function.mem_support] at ht
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact ht (by rw [hN t (by omega), TensorProduct.zero_tmul, smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.mul_sum, Finset.sum_eq_single 0]
  · rw [hc, hA, hB, one_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
  · intro t _ ht
    rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, h t ht, TensorProduct.zero_tmul,
      smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0

/-- The second factor of the product formula along a reduced word is absorbed by `P ⊗ 1` when `P`
kills every `E_i` from the left. -/
theorem tmul_one_mul_expFactor (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsReducedWord w) {P : Matrix ι ι K}
    (hP : ∀ i, P * ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = 0) :
    (P ⊗ₜ[K] (1 : Matrix ι ι K)) * expFactor C s ρ w = P ⊗ₜ[K] 1 := by
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  have key : ∀ L : List (Matrix ι ι K ⊗[K] Matrix ι ι K),
      (∀ X ∈ L, (P ⊗ₜ[K] (1 : Matrix ι ι K)) * X = P ⊗ₜ[K] 1) →
        (P ⊗ₜ[K] (1 : Matrix ι ι K)) * L.prod = P ⊗ₜ[K] 1 := fun L hL => by
    induction L with
    | nil => rw [List.prod_nil, mul_one]
    | cons X L ih =>
      rw [List.prod_cons, ← mul_assoc, hL X List.mem_cons_self,
        ih fun Y hY => hL Y (List.mem_cons_of_mem X hY)]
  refine key _ fun X hX => ?_
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hX
  refine tmul_one_mul_finsum _ _ _ ?_ ?_ ?_ (N := N) ?_ P fun t ht => ?_
  · simp [qFactorial]
  · change braidConj _ _ _ _ _ (ρ (dividedPowerB _ _ 0)) = 1
    rw [braidConj_map_dividedPower hC hq hW, dividedPower_zero, map_one]
  · change braidConj _ _ _ _ _ (ρ (dividedPowerB _ _ 0)) = 1
    rw [braidConj_map_dividedPower hC hq hW, dividedPower_zero, map_one]
  · intro t ht
    have h1 : eDiv C s ρ (w.get r) t = 0 := (hN (w.get r) t ht).1
    rw [h1, braidConj_zero]
  · change P * braidConj _ _ _ _ _ (ρ (dividedPowerB _ _ t)) = 0
    rw [braidConj_map_dividedPower hC hq hW]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [dividedPowerB, map_smul, Matrix.mul_smul, pow_succ', map_mul, ← mul_assoc,
      mul_map_of_mem_posPart hP (Uq.braidWord_take_E_mem_posPart hC hq hw r).1,
      Uq.counit_eq_zero_of_mem_gradedPart (C.wordRoot_ne_zero w r)
        (Uq.braidWord_mem_gradedPart hC hq (w.take r)
          (Uq.E_mem_gradedPart K (s ^ C.index) (RootDatum.rootLattice C) (w.get r))),
      zero_smul, zero_mul, smul_zero]

/-- A matrix that acts on the vectors of each weight `ν` by the scalar `f ν`. -/
noncomputable def weightScalar (C : CartanDatum I) (s : Kˣ)
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (f : (I → ℤ) → K) :
    Matrix ι ι K :=
  ∑ᶠ ν, f ν • weightProj C s ρ ν

/-- The action on a weight vector. -/
theorem weightScalar_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (f : (I → ℤ) → K) {ν : I → ℤ} {y : ι → K}
    (hy : y ∈ weightVectors C s ρ ν) :
    (weightScalar C s ρ f).mulVec y = f ν • y := by
  classical
  have hs : (Function.support fun ν => f ν • weightProj C s ρ ν) ⊆
      ↑(finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW).toFinset := fun μ hμ => by
    rw [Set.Finite.coe_toFinset]
    exact fun h0 => hμ (by simp only [h0, smul_zero])
  rw [weightScalar, finsum_eq_sum_of_support_subset _ hs, Matrix.sum_mulVec]
  by_cases hν : ν ∈ (finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW).toFinset
  · rw [Finset.sum_eq_single_of_mem ν hν fun μ _ hμ => ?_, Matrix.smul_mulVec,
      weightProj_mulVec_of_mem hq hW hy]
    rw [Matrix.smul_mulVec, weightProj_mulVec_of_mem_of_ne hq hW hy hμ.symm, smul_zero]
  · have h0 : y = 0 := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hν
      rw [← weightProj_mulVec_of_mem hq hW hy, hν, Matrix.zero_mulVec]
    rw [h0, smul_zero]
    exact Finset.sum_eq_zero fun μ _ => Matrix.mulVec_zero _

/-- The diagonal factor on a matrix with values in one weight space. -/
theorem tmul_one_mul_diagFactor (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {P : Matrix ι ι K} {κ : I → ℤ}
    (hP : ∀ ν, P * weightProj C s ρ ν = if ν = κ then P else 0) :
    (P ⊗ₜ[K] (1 : Matrix ι ι K)) * diagFactor C s ρ =
      P ⊗ₜ[K] weightScalar C s ρ fun ν => ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) := by
  refine tmul_ext_of_mul_weightProj hq hW fun lam μ => ?_
  rw [mul_assoc, diagFactor_mul_weightProj_tmul_weightProj hq hW, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hP]
  have h : (weightScalar C s ρ fun ν => ((s ^ C.scaledWeightForm κ ν : Kˣ) : K)) *
      weightProj C s ρ μ = ((s ^ C.scaledWeightForm κ μ : Kˣ) : K) • weightProj C s ρ μ :=
    matrix_ext_of_mulVec fun x => by
      rw [← Matrix.mulVec_mulVec, weightScalar_mulVec hq hW _ (weightProj_mulVec_mem μ x),
        Matrix.smul_mulVec]
  split_ifs with hlam
  · rw [h, hlam, TensorProduct.tmul_smul]
  · rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, smul_zero]

/-- **The braiding below a lowest weight.**  If `P` kills every `E_i` from the left and reads one
weight `κ`, then `P ⊗ 1` after the braiding is `P` on the second factor and the scalars
`v ^ (κ, ν)` on the first. -/
theorem kronecker_one_mul_braiding (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w)
    {P : Matrix ι ι K} {κ : I → ℤ}
    (hP : ∀ ν, P * weightProj C s ρ ν = if ν = κ then P else 0)
    (hPE : ∀ i, P * ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = 0) :
    (P ⊗ₖ (1 : Matrix ι ι K)) * braiding C s ρ ρ w =
      (P ⊗ₖ weightScalar C s ρ fun ν => ((s ^ C.scaledWeightForm κ ν : Kˣ) : K)).submatrix id
        Prod.swap := by
  have hC := hw.isFiniteType
  set S := weightScalar C s ρ fun ν => ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) with hS
  have h : (P ⊗ₜ[K] (1 : Matrix ι ι K)) * (diagFactor C s ρ * expFactor C s ρ w) =
      P ⊗ₜ[K] S := by
    have h1 : P ⊗ₜ[K] S = ((1 : Matrix ι ι K) ⊗ₜ[K] S) * (P ⊗ₜ[K] (1 : Matrix ι ι K)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [← mul_assoc, tmul_one_mul_diagFactor hq hW hP, ← hS, h1, mul_assoc,
      tmul_one_mul_expFactor hq hW hC hw.1 hPE]
  have h2 := congrArg (Matrix.kroneckerAlgEquiv ι ι K) h
  have e : ∀ X Y : Matrix ι ι K, Matrix.kroneckerAlgEquiv ι ι K (X ⊗ₜ[K] Y) = X ⊗ₖ Y :=
    fun X Y => by simp [Matrix.kroneckerAlgEquiv_apply]
  rw [map_mul, e, e] at h2
  rw [braiding_eq_submatrix hw, ← h2]
  rfl

omit [DecidableEq ι] in
/-- The partial trace on a vector `z` such that `M (z ⊗ y) = z ⊗ Λ y` for all `y`. -/
theorem twistedTrace_mulVec_eq_trace_smul [DecidableEq ι] {G Λ : Matrix ι ι K}
    {M : Matrix (ι × ι) (ι × ι) K} {z : ι → K}
    (h : ∀ y : ι → K, M.mulVec (fun p => z p.1 * y p.2) = fun p => z p.1 * Λ.mulVec y p.2) :
    (twistedTrace G M).mulVec z = (G * Λ).trace • z := by
  have hentry : ∀ a x y, ∑ b, M (a, x) (b, y) * z b = Λ x y * z a := by
    intro a x y
    have h1 := congrFun (h (Pi.single y 1)) (a, x)
    rw [Matrix.mulVec_single_one] at h1
    rw [mul_comm, ← show z a * Λ.col y x = z a * Λ x y from rfl, ← h1, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single y (fun y' _ hy' => by
      rw [Pi.single_eq_of_ne hy', mul_zero, mul_zero]) (fun h => absurd (Finset.mem_univ y) h),
      Pi.single_eq_same, mul_one]
  funext a
  simp only [Matrix.mulVec, dotProduct, twistedTrace_apply, Finset.sum_mul, Pi.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  calc ∑ b, ∑ x, ∑ y, G y x * M (a, x) (b, y) * z b
      = ∑ x, ∑ b, ∑ y, G y x * M (a, x) (b, y) * z b := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ b, G y x * M (a, x) (b, y) * z b :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, G y x * (Λ x y * z a) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← hentry a x y, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ y, ∑ x, G y x * (Λ x y * z a) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- The braiding of a vector killed by every `F_i` with any other vector. -/
theorem braiding_mulVec_weightScalar (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w)
    {κ : I → ℤ} {z : ι → K} (hz0 : z ≠ 0) (hz : IsWeightVector C s ρ κ z)
    (hzF : ∀ i, (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec z = 0)
    (y : ι → K) :
    (braiding C s ρ ρ w).mulVec (fun p => z p.1 * y p.2) = fun p =>
      (weightScalar C s ρ fun ν => ((s ^ C.scaledWeightForm κ ν : Kˣ) : K)).mulVec y p.1 *
        z p.2 := by
  set f : (I → ℤ) → K := fun ν => ((s ^ C.scaledWeightForm κ ν : Kˣ) : K)
  obtain ⟨Λ, hΛ, hΛwt⟩ := exists_matrix_mulVec_tensor hW hz0 f fun ν y hy =>
    braiding_mulVec_of_forall_F_eq_zero_of_iSup_weightVectors hq hW hw hz hy hzF
  rw [hΛ, matrix_ext_of_weightVectors hW fun ν y hy => (hΛwt ν y hy).trans
    (weightScalar_mulVec hq hW f hy).symm]

/-- **The square of the braiding around a lowest weight vector.**  If `P` kills every `E_i` from
the left, reads the weight `κ` and fixes the vector `z` of weight `κ` that every `F_i` kills, then
`P` of the twisted partial trace of the square of the braiding multiplies `z` by the trace of the
twist times the scalars `v ^ (2 (κ, ν))`. -/
theorem mul_twistedTrace_braiding_sq_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w)
    {P : Matrix ι ι K} {κ : I → ℤ}
    (hP : ∀ ν, P * weightProj C s ρ ν = if ν = κ then P else 0)
    (hPE : ∀ i, P * ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = 0)
    {z : ι → K} (hz0 : z ≠ 0) (hz : IsWeightVector C s ρ κ z)
    (hzF : ∀ i, (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec z = 0)
    (hPz : P.mulVec z = z) (G : Matrix ι ι K) :
    (P * twistedTrace G (braiding C s ρ ρ w * braiding C s ρ ρ w)).mulVec z =
      (G * weightScalar C s ρ fun ν => ((s ^ (2 * C.scaledWeightForm κ ν) : Kˣ) : K)).trace •
        z := by
  set S := weightScalar C s ρ fun ν => ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) with hS
  have hSS : (weightScalar C s ρ fun ν => ((s ^ (2 * C.scaledWeightForm κ ν) : Kˣ) : K)) =
      S * S := matrix_ext_of_weightVectors hW fun ν y hy => by
    rw [weightScalar_mulVec hq hW _ hy, ← Matrix.mulVec_mulVec, hS, weightScalar_mulVec hq hW _ hy,
      Matrix.mulVec_smul, weightScalar_mulVec hq hW _ hy, smul_smul, two_mul, zpow_add,
      Units.val_mul]
  rw [hSS, ← twistedTrace_kronecker_one_mul, ← mul_assoc,
    kronecker_one_mul_braiding hq hW hw hP hPE]
  refine twistedTrace_mulVec_eq_trace_smul fun y => ?_
  rw [← Matrix.mulVec_mulVec, braiding_mulVec_weightScalar hq hW hw hz0 hz hzF, ← hS]
  have e : ((P ⊗ₖ S).submatrix id Prod.swap).mulVec (fun p : ι × ι => S.mulVec y p.1 * z p.2) =
      (P ⊗ₖ S).mulVec fun p : ι × ι => z p.1 * S.mulVec y p.2 := by
    funext p
    refine (Equiv.prodComm ι ι).sum_comp
      (fun q => (P ⊗ₖ S) p q * (z q.1 * S.mulVec y q.2)) |>.symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [mul_comm]
  rw [e, kronecker_mulVec_mul, hPz, Matrix.mulVec_mulVec]

end QuantumGroup
