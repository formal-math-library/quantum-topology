/-
The coefficients in the time of the formal path exponential.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.VertexClosure
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Graded
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Times

/-!
# The path exponential as a series of composites

Let an operator on families in the time have as values at natural times, in each order, the
polynomials in the time with operators `T i` on vertex series as coefficients.  Then the
coefficients in the time of its flat sections are the composites of the `T i` given by the
recursion of `dG/dt = ∑ t ^ i T i G`, and these raise the order with the vertices when the `T i` do.

## Main definitions

* `QuantisationTheory.BVBFV.timeSlice`: the coefficient of one power of the time.
* `QuantisationTheory.BVBFV.seriesTerm`: the composites.

## Main results

* `QuantisationTheory.BVBFV.isVertexRaising_seriesTerm`
* `QuantisationTheory.BVBFV.timeSlice_flatSection`: **the coefficients of a flat section.**
* `QuantisationTheory.BVBFV.exists_coeff_pathExponential_eq_sum`: the value at time one.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV Polynomial

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The coefficient of the `m`th power of the time, as a series. -/
def timeSlice {α : Type*} (m : ℕ) (G : α → PowerSeries (LaurentPolynomial ℂ)[X]) :
    α → StateRing :=
  fun l => PowerSeries.mk fun j => (PowerSeries.coeff j (G l)).coeff m

/-- Natural numbers are distinct Laurent polynomials. -/
theorem natCast_laurentPolynomial_injective :
    Function.Injective fun r : ℕ => (r : LaurentPolynomial ℂ) := fun a b hab => by
  have hab' : LaurentPolynomial.C (R := ℂ) a = LaurentPolynomial.C (b : ℂ) := by simpa using hab
  exact Nat.cast_injective (RingHom.injective (LaurentPolynomial.C (R := ℂ)) hab')

/-- Finitely many coefficients have bounded degree in the time. -/
theorem exists_natDegree_lt {W : GradedSpace} (B : ℕ)
    (q : ℕ → List (StateRing × List W.Point))
    (F : List W.Point → PowerSeries (LaurentPolynomial ℂ)[X]) (j : ℕ) :
    ∃ D, ∀ i < B, ∀ x ∈ q i, ∀ k ≤ j, (PowerSeries.coeff k (F x.2)).natDegree < D := by
  let g : List W.Point → ℕ := fun m =>
    (Finset.range (j + 1)).sup fun k => (PowerSeries.coeff k (F m)).natDegree
  let h : ℕ → ℕ := fun i => ((q i).map fun x => g x.2).sum
  refine ⟨(Finset.range B).sup h + 1, fun i hi x hx k hk => Nat.lt_succ_of_le ?_⟩
  have h₁ : (PowerSeries.coeff k (F x.2)).natDegree ≤ g x.2 :=
    Finset.le_sup (f := fun k => (PowerSeries.coeff k (F x.2)).natDegree)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have h₂ : g x.2 ≤ h i :=
    List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)
  exact (h₁.trans h₂).trans (Finset.le_sup (f := h) (Finset.mem_range.2 hi))

/-- A combination of values at one time is a polynomial in the time. -/
theorem coeff_listKernelValue_evalTime {W : GradedSpace} {F : List W.Point →
    PowerSeries (LaurentPolynomial ℂ)[X]} (p : List (StateRing × List W.Point)) (r : ℕ) {j D : ℕ}
    (hp : ∀ x ∈ p, ∀ k ≤ j, (PowerSeries.coeff k (F x.2)).natDegree < D) :
    PowerSeries.coeff j (listKernelValue p (evalTime (r : LaurentPolynomial ℂ) ∘ F)) =
      ∑ m ∈ Finset.range D, (r : LaurentPolynomial ℂ) ^ m *
        PowerSeries.coeff j (listKernelValue p (timeSlice m F)) := by
  induction p with
  | nil => simp [listKernelValue]
  | cons x p ih =>
    simp only [listKernelValue, List.map_cons, List.sum_cons, map_add, mul_add,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih fun y hy => hp y (List.mem_cons_of_mem _ hy)]
    refine congrArg (· + _) ?_
    simp only [PowerSeries.coeff_mul, Function.comp_apply, coeff_evalTime, timeSlice,
      PowerSeries.coeff_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [eval_eq_sum_range' (hp x List.mem_cons_self a.2 (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 ha
      omega)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {G : GaugeData n M N}
  (T : ℕ → (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing)

/-- The coefficient of the `m`th power of the time of the solution of `dG/dt = ∑ t ^ i T i G`. -/
def seriesTerm : ℕ → (List (G.variables ι).Point → StateRing) →
    List (G.variables ι).Point → StateRing
  | 0 => fun f => f
  | m + 1 => fun f => ((m + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (m + 1), T i (seriesTerm (m - i) f)
  termination_by m => m
  decreasing_by omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The recursion starts at the argument. -/
theorem seriesTerm_zero : seriesTerm T 0 = fun f => f := by
  rw [seriesTerm]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The step of the recursion. -/
theorem seriesTerm_succ (m : ℕ) (f : List (G.variables ι).Point → StateRing) :
    seriesTerm T (m + 1) f =
      ((m + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (m + 1), T i (seriesTerm T (m - i) f) := by
  rw [seriesTerm]

variable {T}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- **The composites raise the order with the vertices.** -/
theorem isVertexRaising_seriesTerm (hT : ∀ i, IsVertexRaising 0 (T i)) (m : ℕ) :
    IsVertexRaising 0 (seriesTerm T m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 =>
    rw [seriesTerm_zero]
    exact isVertexRaising_id
  | m + 1 =>
    have h := (IsVertexRaising.sum (A := (Finset.univ : Finset (Fin (m + 1))))
      fun i _ => (hT i).comp (ih (m - i) (by omega))).smul ((m + 1 : ℕ) : ℝ)⁻¹
    simp only [add_zero] at h
    rw [funext (seriesTerm_succ T m)]
    exact h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The coefficients in the time of a formal word-symmetric family are symmetric. -/
theorem isSymmetricFunctional_timeSlice
    {F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (hF : F ∈ timeFunctionals ι G) (m : ℕ) : IsSymmetricFunctional (timeSlice m F) := by
  let φ : PowerSeries (LaurentPolynomial ℂ)[X] →+ StateRing :=
    AddMonoidHom.mk' (fun x => PowerSeries.mk fun j => (PowerSeries.coeff j x).coeff m)
      fun x y => PowerSeries.ext fun j => by simp
  exact ⟨comp_mem_formalFunctionals φ (fun c x => PowerSeries.ext fun j => by simp [φ]) hF.1,
    comp_mem_wordSymmetricSubmodule G φ hF.2⟩

variable {Z : (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
    PowerSeries (LaurentPolynomial ℂ)[X]]
    (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}
  (hmem : ∀ F ∈ timeFunctionals ι G, Z F ∈ timeFunctionals ι G)
  (hT : ∀ i, IsVertexRaising 0 (T i))
  (hval : ∀ (l : List (G.variables ι).Point) (j : ℕ), ∃ B : ℕ,
    (∀ i, B ≤ i → ∀ f, IsSymmetricFunctional f → PowerSeries.coeff j (T i f l) = 0) ∧
      ∀ (r : ℕ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
        PowerSeries.coeff j (timeValue Z (r : LaurentPolynomial ℂ) f l) =
          ∑ i ∈ Finset.range B, (r : LaurentPolynomial ℂ) ^ i * PowerSeries.coeff j (T i f l))

include hT hval

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- **The coefficient in the time of a value.** -/
theorem coeff_coeff_map_eq_sum
    {F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (hF : F ∈ timeFunctionals ι G) (m : ℕ) (l : List (G.variables ι).Point) (j : ℕ) :
    (PowerSeries.coeff j (Z F l)).coeff m =
      ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff j (T i (timeSlice (m - i) F) l) := by
  classical
  obtain ⟨B, hB, hev⟩ := hval l j
  choose q hq using fun i => (hT i).combinations j l
  obtain ⟨D, hdeg⟩ := exists_natDegree_lt B q F j
  set X' : ℕ → ℕ → LaurentPolynomial ℂ := fun i m' =>
    PowerSeries.coeff j (T i (timeSlice m' F) l) with hX
  have heq : PowerSeries.coeff j (Z F l) =
      ∑ i ∈ Finset.range B, ∑ m' ∈ Finset.range D, monomial (i + m') (X' i m') := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun r : ℕ => (r : LaurentPolynomial ℂ)) natCast_laurentPolynomial_injective
      fun r => ?_)
    have hg := evalTime_mem hF (r : LaurentPolynomial ℂ)
    show (PowerSeries.coeff j (Z F l)).eval (r : LaurentPolynomial ℂ) = _
    rw [← coeff_evalTime, show evalTime (r : LaurentPolynomial ℂ) (Z F l) =
      timeValue Z (r : LaurentPolynomial ℂ) (evalTime (r : LaurentPolynomial ℂ) ∘ F) l from
      (congrFun (timeValue_evalTime Z _ F) l).symm, hev r _ hg, eval_finsetSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hq i _ hg j le_rfl, coeff_listKernelValue_evalTime _ r (hdeg i (Finset.mem_range.1 hi)),
      eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [hX]
    rw [eval_monomial, hq i _ (isSymmetricFunctional_timeSlice hF m') j le_rfl, pow_add]
    ring
  have hzero : ∀ i m', D ≤ m' → X' i m' = 0 := by
    intro i m' hm
    by_cases hi : B ≤ i
    · exact hB i hi _ (isSymmetricFunctional_timeSlice hF m')
    rw [hX]
    dsimp only
    rw [hq i _ (isSymmetricFunctional_timeSlice hF m') j le_rfl, listKernelValue, map_list_sum]
    refine List.sum_eq_zero fun y hy => ?_
    rw [List.map_map] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [Function.comp_apply, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 ha
    rw [timeSlice, PowerSeries.coeff_mk, coeff_eq_zero_of_natDegree_lt
      ((hdeg i (not_le.1 hi) x hx a.2 (by omega)).trans_le hm), mul_zero]
  rw [heq, finsetSum_coeff]
  simp only [finsetSum_coeff, coeff_monomial]
  have hrow : ∀ i ∈ Finset.range B, (∑ m' ∈ Finset.range D, if i + m' = m then X' i m' else 0) =
      if i ≤ m then X' i (m - i) else 0 := by
    intro i _
    split_ifs with hi
    · rw [Finset.sum_eq_single (m - i) (fun b _ hb => if_neg (by omega)) fun h => ?_,
        if_pos (by omega)]
      rw [if_pos (by omega), hzero i _ (not_lt.1 fun h' => h (Finset.mem_range.2 h'))]
    · exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter]
  refine Finset.sum_subset (fun i hi => Finset.mem_range.2 ?_) fun i hi hi' => ?_
  · have := (Finset.mem_filter.1 hi).2
    omega
  · refine hB i (not_lt.1 fun h => hi' (Finset.mem_filter.2 ⟨Finset.mem_range.2 h, ?_⟩)) _
      (isSymmetricFunctional_timeSlice hF _)
    have := Finset.mem_range.1 hi
    omega

variable (hZ : ∀ F l, PowerSeries.constantCoeff (Z F l) = 0)

include hmem hZ

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- **The coefficients in the time of a flat section are the composites.** -/
theorem timeSlice_flatSection {f : List (G.variables ι).Point → StateRing}
    (hf : IsSymmetricFunctional f) (m : ℕ) :
    timeSlice m (flatSection Z f) = seriesTerm T m f := by
  have hflat : flatSection Z f ∈ timeFunctionals ι G :=
    flatSection_mem hZ (isPathInvariant_timeFunctionals hmem)
      (constTime_mem_timeFunctionals hf.1 hf.2)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  funext l
  refine PowerSeries.ext fun j => ?_
  rw [timeSlice, PowerSeries.coeff_mk]
  match m with
  | 0 =>
    rw [seriesTerm_zero, coeff_zero_eq_eval_zero, ← coeff_evalTime]
    exact congrArg (PowerSeries.coeff j) (congrFun (evalTime_zero_flatSection hZ f) l)
  | m + 1 =>
    have hd : (PowerSeries.coeff j (timeDeriv (flatSection Z f l))).coeff m =
        ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff j (T i (timeSlice (m - i) (flatSection Z f)) l) := by
      rw [← coeff_coeff_map_eq_sum hT hval hflat]
      exact congrArg (fun F => (PowerSeries.coeff j (F l)).coeff m) (timeDeriv_flatSection hZ f)
    rw [coeff_timeDeriv, coeff_derivative, ← Fin.sum_univ_eq_sum_range
      fun i => PowerSeries.coeff j (T i (timeSlice (m - i) (flatSection Z f)) l)] at hd
    rw [seriesTerm_succ, Pi.smul_apply, Finset.sum_apply, PowerSeries.coeff_smul, map_sum,
      ← Finset.sum_congr rfl fun (i : Fin (m + 1)) _ => congrArg
        (fun F => PowerSeries.coeff j (T i F l)) (ih (m - i) (by omega)), ← hd, mul_comm,
      eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 m.succ_ne_zero), Algebra.smul_def, map_natCast]
    push_cast
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- **The value at time one is the sum of the composites**, finitely many in each order. -/
theorem exists_coeff_pathExponential_eq_sum {f : List (G.variables ι).Point → StateRing}
    (hf : IsSymmetricFunctional f) (l : List (G.variables ι).Point) (j : ℕ) :
    ∃ D, (∀ m, D ≤ m → PowerSeries.coeff j (seriesTerm T m f l) = 0) ∧
      PowerSeries.coeff j (pathExponential Z f l) =
        ∑ m ∈ Finset.range D, PowerSeries.coeff j (seriesTerm T m f l) := by
  have h : ∀ m, PowerSeries.coeff j (seriesTerm T m f l) =
      (PowerSeries.coeff j (flatSection Z f l)).coeff m := fun m => by
    rw [← timeSlice_flatSection hmem hT hval hZ hf m, timeSlice, PowerSeries.coeff_mk]
  refine ⟨(PowerSeries.coeff j (flatSection Z f l)).natDegree + 1, fun m hm => ?_, ?_⟩
  · rw [h, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hm)]
  · rw [pathExponential, Function.comp_apply, coeff_evalTime, eval_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ => by rw [h, one_pow, mul_one]

end QuantisationTheory.BVBFV
