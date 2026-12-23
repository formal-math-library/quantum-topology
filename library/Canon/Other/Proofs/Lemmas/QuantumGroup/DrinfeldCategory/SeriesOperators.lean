import Canon.Other.Proofs.Lemmas.FiniteType.Series.GroupLikeShift
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LieAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightPairScalar
import Canon.Other.Proofs.QuantumGroup.DrinfeldCategory
import Canon.Other.Proofs.QuantumGroup.FormalParameter

/-!
# The series of operators of a Drinfeld category

The terms of an associator and of the exponential at two operators, and their sums in a free
module over formal power series. An associator does not notice a shift of its arguments by
operators that commute with them and with each other; the exponential takes a commuting sum to
the product.

## Main results

* `Canon.WeightRepresentation.seriesTerm_add_of_commute`
* `Canon.WeightRepresentation.IsAdicSum.mul`
* `Canon.WeightRepresentation.isAdicSum_expTerm_pairWeightScalar`
-/

open scoped TensorProduct
open Finset (antidiagonal range)
open PowerSeries (C X)

noncomputable section

namespace Canon.WeightRepresentation

attribute [local instance] endAlgebra

universe u v w

variable {k : Type u} [Field k] [CharZero k]

section Module

variable {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M]

omit [CharZero k] in
/-- A term of a series at two operators is the value of the component of its degree. -/
theorem seriesTerm_eq_lift (Φ : FreeSeries k (Fin 2)) (a b : Module.End (PowerSeries k) M)
    (n : ℕ) :
    seriesTerm Φ a b n = FreeAlgebra.lift k ![a, b] (GradedCompletion.component n Φ) := by
  rw [FreeSeries.component_eq_sum, map_sum, seriesTerm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [map_smul, endAlgebra_smul, FreeSeries.wordProd, map_list_prod, List.map_map,
    Function.comp_def, FreeAlgebra.lift_ι_apply]

/-- An associator is unchanged by a shift of its arguments by operators that commute with them and
with each other. -/
theorem seriesTerm_add_of_commute {Φ : FreeSeries k (Fin 2)}
    (hΦ : FiniteType.IsDrinfeldSeries Φ) {a b a' b' : Module.End (PowerSeries k) M}
    (haa : Commute a a') (hab : Commute a b') (hba : Commute b a') (hbb : Commute b b')
    (h : Commute a' b') (n : ℕ) :
    seriesTerm Φ (a + a') (b + b') n = seriesTerm Φ a b n := by
  rw [seriesTerm_eq_lift, seriesTerm_eq_lift,
    show ![a + a', b + b'] = fun i => ![a, b] i + ![a', b'] i by
      ext i; fin_cases i <;> rfl]
  refine hΦ.isGroupLike.lift_component_add (fun x => ?_) (fun x y => ?_) (fun x y => ?_) n
  · have := FiniteType.IsDrinfeldSeries.linear_eq_zero hΦ
    fin_cases x
    exacts [this.1, this.2]
  · fin_cases x <;> fin_cases y
    exacts [haa, hab, hba, hbb]
  · fin_cases x <;> fin_cases y
    exacts [Commute.refl _, h, h.symm, Commute.refl _]

/-- The terms of the exponential of a sum of commuting operators. -/
theorem expTerm_add {a b : Module.End (PowerSeries k) M} (h : Commute a b) (n : ℕ) :
    expTerm (a + b) n = ∑ p ∈ antidiagonal n, expTerm a p.1 * expTerm b p.2 := by
  rw [expTerm, h.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [expTerm, expTerm, smul_mul_smul_comm, ← map_mul, ← map_mul, ← Nat.cast_smul_eq_nsmul
    (PowerSeries k), smul_smul, ← map_natCast (C (R := k)), ← map_mul,
    ← map_natCast (algebraMap ℚ k) (n.choose p.1), ← map_mul]
  congr 3
  subst hp
  have h1 : ((p.1.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((p.2.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_add_choose]
  field_simp

omit [CharZero k] in
/-- The product of two sums of series is the sum of the Cauchy product. -/
theorem IsAdicSum.mul {u v : ℕ → Module.End (PowerSeries k) M}
    {P Q : Module.End (PowerSeries k) M} (hP : IsAdicSum u P) (hQ : IsAdicSum v Q) :
    IsAdicSum (fun n => ∑ p ∈ antidiagonal n, u p.1 * v p.2) (P * Q) := by
  intro N m
  obtain ⟨r, hr⟩ := hQ N m
  obtain ⟨r', hr'⟩ := hP N (∑ n ∈ range N, (X : PowerSeries k) ^ n • v n m)
  have hQm : Q m = ∑ n ∈ range N, (X : PowerSeries k) ^ n • v n m + (X : PowerSeries k) ^ N • r :=
    sub_eq_iff_eq_add'.1 hr
  let f : ℕ × ℕ → M := fun p => (X : PowerSeries k) ^ (p.1 + p.2) • u p.1 (v p.2 m)
  have hlow : ∑ p ∈ range N ×ˢ range N with p.1 + p.2 < N, f p =
      ∑ n ∈ range N, (X : PowerSeries k) ^ n • (∑ p ∈ antidiagonal n, u p.1 * v p.2) m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range N)
      fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
      rw [Finset.mem_range] at hn
      omega
    · simp only [f, Finset.mem_antidiagonal] at hp ⊢
      rw [hp, Module.End.mul_apply]
  have hhigh : ∃ r₂, ∑ p ∈ range N ×ˢ range N with ¬p.1 + p.2 < N, f p =
      (X : PowerSeries k) ^ N • r₂ := by
    refine ⟨∑ p ∈ range N ×ˢ range N with ¬p.1 + p.2 < N,
      (X : PowerSeries k) ^ (p.1 + p.2 - N) • u p.1 (v p.2 m), ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (not_lt.1 (Finset.mem_filter.1 hp).2)]
  obtain ⟨r₂, hr₂⟩ := hhigh
  have hall : ∑ i ∈ range N, (X : PowerSeries k) ^ i •
      u i (∑ n ∈ range N, (X : PowerSeries k) ^ n • v n m) = ∑ p ∈ range N ×ˢ range N, f p := by
    rw [Finset.sum_product]
    simp [f, Finset.smul_sum, smul_smul, pow_add]
  refine ⟨r' + r₂ + P r, ?_⟩
  rw [hall, ← Finset.sum_filter_add_sum_filter_not (range N ×ˢ range N)
      (fun p : ℕ × ℕ => p.1 + p.2 < N),
    hlow, hr₂, sub_eq_iff_eq_add'] at hr'
  rw [Module.End.mul_apply, hQm, map_add, map_smul, hr', smul_add, smul_add]
  abel

omit [CharZero k] in
/-- In a free module a series has at most one sum. -/
theorem IsAdicSum.unique [Module.Free (PowerSeries k) M]
    {u : ℕ → Module.End (PowerSeries k) M} {P Q : Module.End (PowerSeries k) M}
    (hP : IsAdicSum u P) (hQ : IsAdicSum u Q) : P = Q := by
  refine LinearMap.ext fun m => ?_
  refine (Module.Free.chooseBasis (PowerSeries k) M).ext_elem fun i => PowerSeries.ext fun n => ?_
  obtain ⟨r, hr⟩ := hP (n + 1) m
  obtain ⟨r', hr'⟩ := hQ (n + 1) m
  have h : P m - Q m = (X : PowerSeries k) ^ (n + 1) • (r - r') := by
    rw [smul_sub, ← hr, ← hr']
    abel
  have h2 := congrArg (fun y => PowerSeries.coeff n
    ((Module.Free.chooseBasis (PowerSeries k) M).repr y i)) h
  simpa [PowerSeries.coeff_X_pow_mul', sub_eq_zero] using h2

/-- The exponential of a commuting sum is the product of the exponentials. -/
theorem isAdicSum_expTerm_add {a b P Q : Module.End (PowerSeries k) M} (h : Commute a b)
    (hP : IsAdicSum (expTerm a) P) (hQ : IsAdicSum (expTerm b) Q) :
    IsAdicSum (expTerm (a + b)) (P * Q) := by
  rw [funext (expTerm_add h)]
  exact hP.mul hQ

end Module

variable {I : Type w} {D : CartanDatum I} {X₀ : Type v} [AddCommGroup X₀] {R : RootDatum D X₀}
  (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- The terms of the exponential of an operator that is scalar on pairs of weights. -/
theorem expTerm_pairWeightScalar (g : X₀ → X₀ → k) (n : ℕ) :
    expTerm (pairWeightScalar V W fun μ ν => C (g μ ν)) n =
      pairWeightScalar V W fun μ ν => C (algebraMap ℚ k (1 / n.factorial) * g μ ν ^ n) := by
  have hpow : pairWeightScalar V W (fun μ ν => C (g μ ν)) ^ n =
      pairWeightScalar V W fun μ ν => C (g μ ν ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← pairWeightScalar_mul]
      simp [pow_succ]
  rw [expTerm, hpow, ← pairWeightScalar_smul]
  simp [map_mul]

/-- The exponential of a function of two weights times the parameter is the scalar operator of
the formal exponentials. -/
theorem isAdicSum_expTerm_pairWeightScalar (g : X₀ → X₀ → k) :
    IsAdicSum (expTerm (pairWeightScalar V W fun μ ν => C (g μ ν)))
      (pairWeightScalar V W fun μ ν => (QuantumGroup.formalExp (g μ ν) : PowerSeries k)) := by
  intro N m
  set r : X₀ → X₀ → PowerSeries k := fun μ ν =>
    PowerSeries.mk fun n => algebraMap ℚ k (1 / (n + N).factorial) * g μ ν ^ (n + N) with hr
  refine ⟨pairWeightScalar V W r m, ?_⟩
  have key : ∀ μ ν, (QuantumGroup.formalExp (g μ ν) : PowerSeries k) -
      ∑ n ∈ range N, (X : PowerSeries k) ^ n * C (algebraMap ℚ k (1 / n.factorial) * g μ ν ^ n) =
      (X : PowerSeries k) ^ N * r μ ν := fun μ ν => PowerSeries.ext fun j => by
    simp only [map_sub, map_sum, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
    by_cases hj : j < N
    · rw [if_neg (not_le.2 hj), Finset.sum_eq_single j]
      · simp [QuantumGroup.formalExp, PowerSeries.coeff_rescale, mul_comm]
      · intro b _ hb
        split_ifs <;> first | rfl | omega
      · simp [hj]
    · rw [if_pos (not_lt.1 hj), Finset.sum_eq_zero, sub_zero]
      · simp [hr, QuantumGroup.formalExp, PowerSeries.coeff_rescale,
          Nat.sub_add_cancel (not_lt.1 hj), mul_comm]
      · intro b hb
        rw [Finset.mem_range] at hb
        split_ifs <;> first | rfl | omega
  have h : pairWeightScalar V W (fun μ ν => (QuantumGroup.formalExp (g μ ν) : PowerSeries k)) -
      ∑ n ∈ range N,
        (X : PowerSeries k) ^ n • expTerm (pairWeightScalar V W fun μ ν => C (g μ ν)) n =
      (X : PowerSeries k) ^ N • pairWeightScalar V W r :=
    V.ext_tensor W fun μ ν v hv w hw => by
      simp [expTerm_pairWeightScalar, pairWeightScalar_tmul _ _ _ hv hw, smul_smul,
        ← Finset.sum_smul, ← sub_smul, ← key]
  simpa [LinearMap.sub_apply, LinearMap.sum_apply] using LinearMap.congr_fun h m

end Canon.WeightRepresentation

end
