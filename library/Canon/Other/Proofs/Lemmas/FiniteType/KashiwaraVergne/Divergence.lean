import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Operators

/-!
# The divergence and the Jacobian of tangential derivations

The rules of the operators `∂ₖ`, the action of derivations and of substitutions on cyclic words,
and the divergence as a cocycle of the Lie algebra of tangential derivations.

Since the divergence is a cocycle, `u ↦ u + ε · div u`, with `ε` the constant coefficient, is a
homomorphism of Lie algebras modulo the cyclic relations in positive degree; exponentiated, it
gives the cocycle rule of the Jacobian.

## Main results

* `Canon.TangentialDerivation.divergence_lie`
* `Canon.TangentialDerivation.jacobian_lieEval_bch`
-/

namespace Canon

noncomputable section

open GradedCompletion FreeSeries Finset

attribute [local instance] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {X Y : Type*}

namespace FreeSeries

theorem coeff_nil_of_mem_lieSeries {a : FreeSeries R X} (ha : a ∈ lieSeries R X) :
    coeff [] a = 0 := by
  simp [coeff, component_zero_of_mem_lieSeries ha]

section Deriv

variable [Fintype X]

@[simp]
theorem coeff_rightDeriv (k : X) (a : FreeSeries R X) (w : List X) :
    coeff w (rightDeriv k a) = coeff (w ++ [k]) a :=
  coeff_ofCoeff _ w

/-- The operator `∂ₖ`, as a linear map. -/
def rightDerivHom (k : X) : FreeSeries R X →ₗ[R] FreeSeries R X where
  toFun := rightDeriv k
  map_add' a b := ext_coeff fun w => by simp
  map_smul' r a := ext_coeff fun w => by simp

theorem rightDeriv_add (k : X) (a b : FreeSeries R X) :
    rightDeriv k (a + b) = rightDeriv k a + rightDeriv k b :=
  map_add (rightDerivHom k) a b

theorem rightDeriv_sub (k : X) (a b : FreeSeries R X) :
    rightDeriv k (a - b) = rightDeriv k a - rightDeriv k b :=
  map_sub (rightDerivHom k) a b

theorem rightDeriv_smul (k : X) (r : R) (a : FreeSeries R X) :
    rightDeriv k (r • a) = r • rightDeriv k a :=
  map_smul (rightDerivHom k) r a

theorem rightDeriv_sum {ι : Type*} (k : X) (s : Finset ι) (a : ι → FreeSeries R X) :
    rightDeriv k (∑ i ∈ s, a i) = ∑ i ∈ s, rightDeriv k (a i) :=
  map_sum (rightDerivHom k) a s

theorem rightDeriv_mul (k : X) (a b : FreeSeries R X) :
    rightDeriv k (a * b) = a * rightDeriv k b + coeff [] b • rightDeriv k a := by
  refine ext_coeff fun w => ?_
  rw [map_add, map_smul, coeff_rightDeriv, coeff_rightDeriv, coeff_mul, coeff_mul,
    List.length_append, List.length_singleton, sum_range_succ, smul_eq_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
  · rw [mem_range] at hi
    rw [coeff_rightDeriv, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega)]
  · rw [List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by simp), mul_comm]

theorem rightDeriv_var [DecidableEq X] (k i : X) :
    rightDeriv k (var i : FreeSeries R X) = if k = i then 1 else 0 := by
  refine ext_coeff fun w => ?_
  rw [coeff_rightDeriv, coeff_var]
  cases w with
  | nil => split_ifs with h1 h2 <;> simp_all [coeff_one]
  | cons a l => split_ifs with h1 h2 <;> simp_all [coeff_one]

theorem rightDeriv_algebraMap (k : X) (r : R) :
    rightDeriv k (algebraMap R (FreeSeries R X) r) = 0 := by
  classical
  refine ext_coeff fun w => ?_
  simp [Algebra.algebraMap_eq_smul_one, coeff_one]

/-- A series is its constant term plus the sum of the `∂ᵢ a * xᵢ`. -/
theorem eq_add_sum_rightDeriv_mul_var (a : FreeSeries R X) :
    a = algebraMap R _ (coeff [] a) + ∑ i, rightDeriv i a * var i := by
  classical
  refine ext_coeff fun w => ?_
  rcases List.eq_nil_or_concat' w with rfl | ⟨l, k, rfl⟩
  · simp [Algebra.algebraMap_eq_smul_one, coeff_one, coeff_nil_mul_var, map_sum]
  · rw [map_add, map_sum, Algebra.algebraMap_eq_smul_one, map_smul, coeff_one,
      if_neg (by simp), smul_zero, zero_add]
    simp [coeff_append_singleton_mul_var]

end Deriv

theorem mem_cyclicRelations {s : FreeSeries R X} :
    s ∈ cyclicRelations R X ↔ ∀ k, component (k + 1) s ∈ commutatorSpan R X := by
  simp [cyclicRelations]

theorem commutator_mem_cyclicRelations (a b : FreeSeries R X) :
    a * b - b * a ∈ cyclicRelations R X :=
  (Submodule.Quotient.eq _).mp (CyclicWords.tr_mul_comm a b)

theorem algebraMap_mem_cyclicRelations (r : R) :
    algebraMap R (FreeSeries R X) r ∈ cyclicRelations R X :=
  mem_cyclicRelations.mpr fun k => by
    simp [component_algebraMap]

theorem mem_cyclicRelations_of_forall_exists {s : FreeSeries R X}
    (h : ∀ N, ∃ t ∈ cyclicRelations R X, s - t ∈ degreeGE N) : s ∈ cyclicRelations R X := by
  refine mem_cyclicRelations.mpr fun k => ?_
  obtain ⟨t, ht, hst⟩ := h (k + 2)
  have e := hst (k + 1) (by omega)
  rw [map_sub, sub_eq_zero] at e
  exact e ▸ mem_cyclicRelations.mp ht k

theorem tr_eq_zero_iff {s : FreeSeries R X} :
    CyclicWords.tr R X s = 0 ↔ s ∈ cyclicRelations R X :=
  Submodule.Quotient.mk_eq_zero _

/-- A linear map that preserves the degree filtration preserves the cyclic relations as soon as it
does so on constants and on commutators of polynomials. -/
theorem map_mem_cyclicRelations {F : FreeSeries R X →ₗ[R] FreeSeries R Y}
    (hF : ∀ k s, s ∈ degreeGE k → F s ∈ degreeGE k) (h1 : F 1 ∈ cyclicRelations R Y)
    (hc : ∀ a b, F (a * b - b * a) ∈ cyclicRelations R Y)
    {s : FreeSeries R X} (hs : s ∈ cyclicRelations R X) : F s ∈ cyclicRelations R Y := by
  refine mem_cyclicRelations.mpr fun m => ?_
  have h := hF _ _ (sub_truncation_mem (m + 1) s) (m + 1) (Nat.lt_succ_self _)
  rw [map_sub, map_sub, sub_eq_zero] at h
  rw [h]
  refine mem_cyclicRelations.mp ?_ m
  rw [truncation, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rcases k with _ | k
  · obtain ⟨r, hr⟩ : ∃ r : R, component 0 s = algebraMap R _ r := by
      have h := component_mem 0 s
      rw [freeGrading, Submodule.pow_zero] at h
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
      exact ⟨r, hr.symm⟩
    rw [hr, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
    exact Submodule.smul_mem _ r h1
  · have hk := mem_cyclicRelations.mp hs k
    rw [commutatorSpan] at hk
    revert hk
    generalize component (k + 1) s = y
    intro hk
    induction hk using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨p, rfl⟩ := ha
      simp only [map_sub, map_mul]
      rw [← map_sub]
      exact hc _ _
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha

end FreeSeries

namespace TangentialDerivation

variable {m n : ℕ}

/-! ### The action on cyclic words -/

theorem toEnd_one (u : TangentialDerivation R n) : u.toEnd 1 = 0 := by
  simpa using u.toEnd_mul 1 1

theorem toEnd_algebraMap (u : TangentialDerivation R n) (r : R) :
    u.toEnd (algebraMap R _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, toEnd_one, smul_zero]

theorem toEnd_mem_cyclicRelations (u : TangentialDerivation R n) {s : FreeSeries R (Fin n)}
    (hs : s ∈ cyclicRelations R (Fin n)) : u.toEnd s ∈ cyclicRelations R (Fin n) :=
  map_mem_cyclicRelations u.toEnd_mem_degreeGE_self
    (by rw [toEnd_one]; exact zero_mem _)
    (fun a b => by
      have h : u.toEnd (a * b - b * a) =
          (a * u.toEnd b - u.toEnd b * a) + (u.toEnd a * b - b * u.toEnd a) := by
        rw [map_sub, toEnd_mul, toEnd_mul]
        abel
      rw [h]
      exact add_mem (commutator_mem_cyclicRelations _ _) (commutator_mem_cyclicRelations _ _))
    hs

theorem evalOperator_mem_cyclicRelations (u : TangentialDerivation R n) (f : PowerSeries R)
    {s : FreeSeries R (Fin n)} (hs : s ∈ cyclicRelations R (Fin n)) :
    evalOperator u.toEnd f s ∈ cyclicRelations R (Fin n) := by
  refine mem_cyclicRelations.mpr fun j => ?_
  rw [evalOperator_apply, seriesSum, component_mk]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (mem_cyclicRelations.mp ?_ j)
  clear! j
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact u.toEnd_mem_cyclicRelations ih

theorem mergeSeries_mem_cyclicRelations (f : Fin m → Option (Fin n))
    {s : FreeSeries R (Fin n)} (hs : s ∈ cyclicRelations R (Fin n)) :
    mergeSeries f s ∈ cyclicRelations R (Fin m) :=
  map_mem_cyclicRelations (F := (mergeSeries f).toLinearMap) (mergeSeries_mem_degreeGE f)
    (by
      rw [AlgHom.toLinearMap_apply, map_one, ← map_one (algebraMap R (FreeSeries R (Fin m)))]
      exact algebraMap_mem_cyclicRelations 1)
    (fun a b => by
      simp only [AlgHom.toLinearMap_apply, map_sub, map_mul]
      exact commutator_mem_cyclicRelations _ _)
    hs

/-! ### The divergence -/

theorem rightDeriv_toEnd (u : TangentialDerivation R n) (k : Fin n) (a : FreeSeries R (Fin n)) :
    rightDeriv k (u.toEnd a) = u.toEnd (rightDeriv k a) - rightDeriv k a * u.coord k +
      ∑ i, rightDeriv i a * var i * rightDeriv k (u.coord i) := by
  conv_lhs => rw [eq_add_sum_rightDeriv_mul_var a]
  simp only [map_add, toEnd_algebraMap, zero_add, map_sum, toEnd_mul, toEnd_var, rightDeriv_sum,
    rightDeriv_add, rightDeriv_sub, rightDeriv_mul, rightDeriv_var, map_sub, coeff_var,
    coeff_nil_of_mem_lieSeries (u.coord_mem _), coeff_mul]
  simp [mul_sub, sum_add_distrib, sum_sub_distrib, mul_ite, sum_ite_eq, mul_assoc]
  abel

@[simp]
theorem divergenceSeries_add (u v : TangentialDerivation R n) :
    (u + v).divergenceSeries = u.divergenceSeries + v.divergenceSeries := by
  simp [divergenceSeries, rightDeriv_add, mul_add, sum_add_distrib]

@[simp]
theorem divergenceSeries_smul (c : R) (u : TangentialDerivation R n) :
    (c • u).divergenceSeries = c • u.divergenceSeries := by
  simp [divergenceSeries, rightDeriv_smul, smul_sum]

theorem divergence_add (u v : TangentialDerivation R n) :
    (u + v).divergence = u.divergence + v.divergence := by
  simp [divergence]

theorem divergence_smul (c : R) (u : TangentialDerivation R n) :
    (c • u).divergence = c • u.divergence := by
  simp [divergence]

/-- The divergence, as a linear map. -/
def divergenceHom : TangentialDerivation R n →ₗ[R] CyclicWords R (Fin n) where
  toFun := divergence
  map_add' := divergence_add
  map_smul' := divergence_smul

theorem component_zero_divergenceSeries (u : TangentialDerivation R n) :
    component 0 u.divergenceSeries = 0 := by
  simp [divergenceSeries, component_mul, component_var]

theorem divergenceSeries_mem_degreeGE {k : ℕ} {u : TangentialDerivation R n}
    (hu : u ∈ filtration k) : u.divergenceSeries ∈ degreeGE k := by
  refine Submodule.sum_mem _ fun i _ => mem_degreeGE_of_coeff fun w hw => ?_
  rcases w with _ | ⟨a, l⟩
  · simp [coeff_mul, coeff_var]
  · rcases eq_or_ne a i with rfl | ha
    · rw [coeff_cons_var_mul, coeff_rightDeriv]
      exact coeff_eq_zero_of_mem_degreeGE (hu a) _ (by simpa using hw)
    · rw [coeff_mul]
      refine sum_eq_zero fun j _ => ?_
      rw [coeff_var, if_neg, zero_mul]
      cases j <;> simp [ha]

/-- The divergence is a cocycle of the Lie algebra of tangential derivations. -/
theorem divergence_lie (u v : TangentialDerivation R n) :
    ⁅u, v⁆.divergence =
      CyclicWords.tr R (Fin n) (u.toEnd v.divergenceSeries - v.toEnd u.divergenceSeries) := by
  let T := CyclicWords.tr R (Fin n)
  let S : (Fin n → FreeSeries R (Fin n)) → (Fin n → FreeSeries R (Fin n)) → Fin n → Fin n →
      FreeSeries R (Fin n) := fun a b k i =>
    var k * (rightDeriv i (b k) * var i * rightDeriv k (a i))
  have hc : ∀ a x y : FreeSeries R (Fin n), T (x * (y * a)) = T (a * (x * y)) := fun a x y => by
    rw [← mul_assoc]; exact CyclicWords.tr_mul_comm _ _
  have hS : ∑ k, ∑ i, T (S u.coord v.coord k i) = ∑ k, ∑ i, T (S v.coord u.coord k i) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    have e : T (var i * rightDeriv k (v.coord i) * (var k * rightDeriv i (u.coord k))) =
        T (var k * rightDeriv i (u.coord k) * (var i * rightDeriv k (v.coord i))) :=
      CyclicWords.tr_mul_comm _ _
    simpa only [S, mul_assoc] using e
  have key : ∀ k, T (var k * rightDeriv k (⁅u, v⁆.coord k)) =
      T (u.toEnd (var k * rightDeriv k (v.coord k))) -
        T (v.toEnd (var k * rightDeriv k (u.coord k))) +
      (∑ i, T (S u.coord v.coord k i) - ∑ i, T (S v.coord u.coord k i)) := by
    intro k
    rw [coord_lie, toEnd_mul, toEnd_mul, toEnd_var, toEnd_var, rightDeriv_add, rightDeriv_sub,
      rightDeriv_sub, rightDeriv_toEnd, rightDeriv_toEnd, rightDeriv_mul, rightDeriv_mul,
      coeff_nil_of_mem_lieSeries (u.coord_mem k), coeff_nil_of_mem_lieSeries (v.coord_mem k)]
    simp only [zero_smul, add_zero, mul_add, mul_sub, sub_mul, map_add, map_sub, mul_sum,
      map_sum, mul_assoc, hc, S]
    abel
  simp only [divergence, divergenceSeries, map_sum, map_sub]
  rw [sum_congr rfl fun k _ => key k, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hS,
    sub_self, add_zero]

/-! ### Simplicial and coproduct maps -/

theorem rightDeriv_mergeSeries (f : Fin m → Option (Fin n)) {l : Fin m} {j : Fin n}
    (h : f l = some j) (a : FreeSeries R (Fin n)) :
    rightDeriv l (mergeSeries f a) = mergeSeries f (rightDeriv j a) := by
  conv_lhs => rw [eq_add_sum_rightDeriv_mul_var a]
  simp only [map_add, AlgHom.commutes, map_sum, map_mul, mergeSeries_var_eq_sum, mul_sum,
    rightDeriv_add, rightDeriv_algebraMap, rightDeriv_sum, rightDeriv_mul, rightDeriv_var,
    mul_ite, mul_one, mul_zero, coeff_var]
  simp [h, sum_ite_eq]

theorem divergenceSeries_pullback (f : Fin m → Option (Fin n)) (u : TangentialDerivation R n) :
    (u.pullback f).divergenceSeries = mergeSeries f u.divergenceSeries := by
  have h : ∀ l, var l * rightDeriv l ((u.pullback f).coord l) =
      ∑ j, if f l = some j then
        var l * mergeSeries f (rightDeriv j (u.coord j)) else 0 := fun l => by
    cases hl : f l with
    | none =>
      simp [coord_pullback_of_none _ hl, show rightDeriv l
        (0 : FreeSeries R (Fin m)) = 0 from map_zero (rightDerivHom l)]
    | some j => simp [coord_pullback_of_some _ hl, rightDeriv_mergeSeries f hl]
  simp only [divergenceSeries, h, map_sum, map_mul, mergeSeries_var_eq_sum, sum_mul, sum_filter]
  rw [sum_comm]
  simp [ite_mul]

theorem divergence_pullback (f : Fin m → Option (Fin n)) (u : TangentialDerivation R n) :
    (u.pullback f).divergence = CyclicWords.tr R (Fin m) (mergeSeries f u.divergenceSeries) := by
  rw [divergence, divergenceSeries_pullback]

theorem evalOperator_pullback_mergeSeries (f : Fin m → Option (Fin n))
    (u : TangentialDerivation R n) (g : PowerSeries R) (s : FreeSeries R (Fin n)) :
    evalOperator (u.pullback f).toEnd g (mergeSeries f s) =
      mergeSeries f (evalOperator u.toEnd g s) := by
  have h : ∀ k, ((u.pullback f).toEnd ^ k) (mergeSeries f s) =
      mergeSeries f ((u.toEnd ^ k) s) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
        toEnd_pullback_mergeSeries]
  refine GradedCompletion.ext fun j => ?_
  simp only [evalOperator_apply, seriesSum, component_mk, map_smul, h]
  simp [mergeSeries, map_sum]

variable [Algebra ℚ R]

/-- The series whose class of cyclic words is the Jacobian. -/
def jacobianSeries (u : TangentialDerivation R n) : FreeSeries R (Fin n) :=
  evalOperator u.toEnd (jacobianKernel R) u.divergenceSeries

theorem jacobian_eq_tr (u : TangentialDerivation R n) :
    u.jacobian = CyclicWords.tr R (Fin n) u.jacobianSeries :=
  rfl

theorem jacobianSeries_pullback (f : Fin m → Option (Fin n)) (u : TangentialDerivation R n) :
    (u.pullback f).jacobianSeries = mergeSeries f u.jacobianSeries := by
  rw [jacobianSeries, divergenceSeries_pullback, evalOperator_pullback_mergeSeries,
    jacobianSeries]

theorem jacobian_eq_zero_of_divergence_eq_zero {u : TangentialDerivation R n}
    (h : u.divergence = 0) : u.jacobian = 0 :=
  tr_eq_zero_iff.mpr (u.evalOperator_mem_cyclicRelations _ (tr_eq_zero_iff.mp h))

omit [Algebra ℚ R] in
theorem tr_evalOperator_congr (u : TangentialDerivation R n) (f : PowerSeries R)
    {s t : FreeSeries R (Fin n)}
    (h : CyclicWords.tr R (Fin n) s = CyclicWords.tr R (Fin n) t) :
    CyclicWords.tr R (Fin n) (evalOperator u.toEnd f s) =
      CyclicWords.tr R (Fin n) (evalOperator u.toEnd f t) := by
  rw [← sub_eq_zero, ← map_sub, tr_eq_zero_iff] at h ⊢
  rw [← map_sub]
  exact u.evalOperator_mem_cyclicRelations f h

theorem tr_exp_congr (u : TangentialDerivation R n) {s t : FreeSeries R (Fin n)}
    (h : CyclicWords.tr R (Fin n) s = CyclicWords.tr R (Fin n) t) :
    CyclicWords.tr R (Fin n) (u.exp s) = CyclicWords.tr R (Fin n) (u.exp t) := by
  rw [exp_apply, exp_apply]
  exact u.tr_evalOperator_congr _ h

/-! ### The cocycle as a homomorphism of Lie algebras -/

omit [Algebra ℚ R]

theorem coeff_nil_toEnd (u : TangentialDerivation R n) (s : FreeSeries R (Fin n)) :
    coeff [] (u.toEnd s) = 0 :=
  coeff_eq_zero_of_mem_degreeGE (u.raisesDegree_toEnd 0 s (mem_degreeGE_zero s)) _ Nat.one_pos

theorem coeff_nil_divergenceSeries (u : TangentialDerivation R n) :
    coeff [] u.divergenceSeries = 0 := by
  simp [coeff, component_zero_divergenceSeries]

/-- The operator `u + ε · div u` of a tangential derivation, with `ε` the constant coefficient. -/
def cocycleOperator (u : TangentialDerivation R n) : Module.End R (FreeSeries R (Fin n)) :=
  u.toEnd + (coeff []).smulRight u.divergenceSeries

theorem cocycleOperator_apply (u : TangentialDerivation R n) (s : FreeSeries R (Fin n)) :
    u.cocycleOperator s = u.toEnd s + coeff [] s • u.divergenceSeries := rfl

theorem coeff_nil_cocycleOperator (u : TangentialDerivation R n) (s : FreeSeries R (Fin n)) :
    coeff [] (u.cocycleOperator s) = 0 := by
  simp [cocycleOperator_apply, coeff_nil_toEnd, coeff_nil_divergenceSeries]

theorem cocycleOperator_mem_degreeGE {j k : ℕ} {u : TangentialDerivation R n}
    (hu : u ∈ filtration k) {s : FreeSeries R (Fin n)} (hs : s ∈ degreeGE j) :
    u.cocycleOperator s ∈ degreeGE (j + k) := by
  rw [cocycleOperator_apply]
  refine add_mem (toEnd_mem_degreeGE hu hs) ?_
  rcases j with _ | j
  · rw [zero_add]; exact Submodule.smul_mem _ _ (divergenceSeries_mem_degreeGE hu)
  · rw [coeff_eq_zero_of_mem_degreeGE hs [] (Nat.succ_pos j), zero_smul]
    exact zero_mem _

theorem raisesDegree_cocycleOperator (u : TangentialDerivation R n) :
    RaisesDegree u.cocycleOperator :=
  fun _ _ hs => cocycleOperator_mem_degreeGE u.mem_filtration_one hs

/-- The operator `u + ε · div u`, linearly in `u`. -/
def cocycleOperatorHom :
    TangentialDerivation R n →ₗ[R] Module.End R (FreeSeries R (Fin n)) where
  toFun := cocycleOperator
  map_add' u v := LinearMap.ext fun s => by
    simp [cocycleOperator_apply, smul_add]; abel
  map_smul' c u := LinearMap.ext fun s => by
    simp [cocycleOperator_apply, smul_comm c]

variable (R n) in
/-- The series without constant term that vanish among cyclic words. -/
def reducedRelations : Submodule R (FreeSeries R (Fin n)) :=
  cyclicRelations R (Fin n) ⊓ LinearMap.ker (coeff [])

theorem mem_reducedRelations {s : FreeSeries R (Fin n)} :
    s ∈ reducedRelations R n ↔ s ∈ cyclicRelations R (Fin n) ∧ coeff [] s = 0 := by
  simp [reducedRelations]

theorem mem_reducedRelations_of_forall_exists {s : FreeSeries R (Fin n)}
    (h : ∀ N, ∃ t ∈ reducedRelations R n, s - t ∈ degreeGE N) : s ∈ reducedRelations R n := by
  refine mem_reducedRelations.mpr ⟨mem_cyclicRelations_of_forall_exists fun N => ?_, ?_⟩
  · obtain ⟨t, ht, hst⟩ := h N
    exact ⟨t, (mem_reducedRelations.mp ht).1, hst⟩
  · obtain ⟨t, ht, hst⟩ := h 1
    have e := coeff_eq_zero_of_mem_degreeGE hst [] Nat.one_pos
    rwa [map_sub, (mem_reducedRelations.mp ht).2, sub_zero] at e

theorem cocycleOperator_mem_reducedRelations (u : TangentialDerivation R n)
    {s : FreeSeries R (Fin n)} (hs : s ∈ reducedRelations R n) :
    u.cocycleOperator s ∈ reducedRelations R n := by
  obtain ⟨h1, h2⟩ := mem_reducedRelations.mp hs
  refine mem_reducedRelations.mpr ⟨?_, coeff_nil_cocycleOperator u s⟩
  rw [cocycleOperator_apply, h2, zero_smul, add_zero]
  exact u.toEnd_mem_cyclicRelations h1

theorem cocycleOperator_lie_mem (u v : TangentialDerivation R n) (s : FreeSeries R (Fin n)) :
    u.cocycleOperator (v.cocycleOperator s) - v.cocycleOperator (u.cocycleOperator s) -
      ⁅u, v⁆.cocycleOperator s ∈ reducedRelations R n := by
  have e : u.cocycleOperator (v.cocycleOperator s) - v.cocycleOperator (u.cocycleOperator s) -
      ⁅u, v⁆.cocycleOperator s = coeff [] s •
        (u.toEnd v.divergenceSeries - v.toEnd u.divergenceSeries - ⁅u, v⁆.divergenceSeries) := by
    simp only [cocycleOperator_apply u, cocycleOperator_apply v, cocycleOperator_apply ⁅u, v⁆,
      map_add, map_smul, coeff_nil_toEnd, coeff_nil_divergenceSeries, toEnd_lie,
      LinearMap.sub_apply, Module.End.mul_apply, smul_sub, smul_zero, add_zero, zero_smul]
    abel
  rw [e]
  refine Submodule.smul_mem _ _ (mem_reducedRelations.mpr ⟨?_, ?_⟩)
  · rw [← tr_eq_zero_iff, map_sub, ← divergence_lie]
    exact sub_self _
  · simp [coeff_nil_toEnd, coeff_nil_divergenceSeries]

variable (U : Y → TangentialDerivation R n)

theorem lift_cocycleOperator_sub_mem {a : FreeAlgebra R Y} (ha : a ∈ lieWords R Y)
    (s : FreeSeries R (Fin n)) :
    FreeAlgebra.lift R (fun y => (U y).cocycleOperator) a s -
      (lieWordEval U a).cocycleOperator s ∈ reducedRelations R n := by
  obtain ⟨w, hw, hD⟩ : ∃ w : TangentialDerivation R n,
      w.toEnd = FreeAlgebra.lift R (fun y => (U y).toEnd) a ∧
        ∀ s, FreeAlgebra.lift R (fun y => (U y).cocycleOperator) a s - w.cocycleOperator s ∈
          reducedRelations R n := by
    refine LieSubalgebra.lieSpan_induction (p := fun a _ => ∃ w : TangentialDerivation R n,
        w.toEnd = FreeAlgebra.lift R (fun y => (U y).toEnd) a ∧
          ∀ s, FreeAlgebra.lift R (fun y => (U y).cocycleOperator) a s - w.cocycleOperator s ∈
            reducedRelations R n) R ?_ ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨y, rfl⟩
      exact ⟨U y, by simp, fun s => by simp⟩
    · exact ⟨0, by simp, fun s => by
        simp [show (0 : TangentialDerivation R n).cocycleOperator = 0 from
          map_zero cocycleOperatorHom]⟩
    · rintro a b _ _ ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
      refine ⟨u + v, by simp [hu, hv], fun s => ?_⟩
      rw [map_add, show (u + v).cocycleOperator = u.cocycleOperator + v.cocycleOperator from
        map_add cocycleOperatorHom u v, LinearMap.add_apply, LinearMap.add_apply,
        add_sub_add_comm]
      exact add_mem (hu' s) (hv' s)
    · rintro r a _ ⟨u, hu, hu'⟩
      refine ⟨r • u, by simp [hu], fun s => ?_⟩
      rw [map_smul, show (r • u).cocycleOperator = r • u.cocycleOperator from
        map_smul cocycleOperatorHom r u, LinearMap.smul_apply, LinearMap.smul_apply, ← smul_sub]
      exact Submodule.smul_mem _ r (hu' s)
    · rintro a b _ _ ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
      refine ⟨⁅u, v⁆, by simp [toEnd_lie, hu, hv, LieRing.of_associative_ring_bracket],
        fun s => ?_⟩
      set A := FreeAlgebra.lift R (fun y => (U y).cocycleOperator) a with hA
      set B := FreeAlgebra.lift R (fun y => (U y).cocycleOperator) b with hB
      have h1 := hu' (B s)
      have h2 := u.cocycleOperator_mem_reducedRelations (hv' s)
      have h3 := hv' (A s)
      have h4 := v.cocycleOperator_mem_reducedRelations (hu' s)
      rw [map_sub] at h2 h4
      rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, LinearMap.sub_apply,
        Module.End.mul_apply, Module.End.mul_apply, ← hA, ← hB]
      convert add_mem (sub_mem (add_mem h1 h2) (add_mem h3 h4))
        (cocycleOperator_lie_mem u v s) using 1
      abel
  rw [toEnd_injective ((toEnd_lieWordEval U ha).trans hw.symm)]
  exact hD s

variable {φ : FreeSeries R Y}

/-- Modulo the reduced relations, Lie series commute with `u ↦ u + ε · div u`. -/
theorem evalOperators_cocycleOperator_sub_mem (hφ : φ ∈ lieSeries R Y)
    (s : FreeSeries R (Fin n)) :
    evalOperators (fun y => (U y).cocycleOperator) φ s - (lieEval U φ).cocycleOperator s ∈
      reducedRelations R n := by
  refine mem_reducedRelations_of_forall_exists fun N => ⟨_, Submodule.sum_mem _ fun k
    (_ : k ∈ range N) => lift_cocycleOperator_sub_mem U (mem_lieSeries.mp hφ k) s, ?_⟩
  have h1 := evalOperators_sub_sum_mem (fun y => (U y).raisesDegree_cocycleOperator) φ s N
  have h2 := cocycleOperator_mem_degreeGE (lieEval_sub_sum_mem U hφ N) (mem_degreeGE_zero s)
  have e : (lieEval U φ - ∑ k ∈ range N, lieWordEval U (component k φ)).cocycleOperator =
      (lieEval U φ).cocycleOperator -
        ∑ k ∈ range N, (lieWordEval U (component k φ)).cocycleOperator := by
    show cocycleOperatorHom _ = _
    rw [map_sub, map_sum]
    rfl
  rw [e, zero_add, LinearMap.sub_apply, LinearMap.sum_apply] at h2
  convert sub_mem h1 h2 using 1
  rw [sum_sub_distrib]
  abel

theorem evalOperators_cocycleOperator_mem_reducedRelations (hφ : φ ∈ lieSeries R Y)
    {s : FreeSeries R (Fin n)} (hs : s ∈ reducedRelations R n) :
    evalOperators (fun y => (U y).cocycleOperator) φ s ∈ reducedRelations R n := by
  simpa using add_mem (evalOperators_cocycleOperator_sub_mem U hφ s)
    ((lieEval U φ).cocycleOperator_mem_reducedRelations hs)

theorem divergence_lieEval_eq_zero (hφ : φ ∈ lieSeries R Y) (hU : ∀ y, (U y).divergence = 0) :
    (lieEval U φ).divergence = 0 := by
  have hw : ∀ a ∈ lieWords R Y, (lieWordEval U a).divergence = 0 := by
    intro a ha
    obtain ⟨w, hw, h0⟩ : ∃ w : TangentialDerivation R n,
        w.toEnd = FreeAlgebra.lift R (fun y => (U y).toEnd) a ∧ w.divergence = 0 := by
      refine LieSubalgebra.lieSpan_induction (p := fun a _ => ∃ w : TangentialDerivation R n,
        w.toEnd = FreeAlgebra.lift R (fun y => (U y).toEnd) a ∧ w.divergence = 0)
        R ?_ ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨y, rfl⟩
        exact ⟨U y, by simp, hU y⟩
      · exact ⟨0, by simp, map_zero (divergenceHom (R := R) (n := n))⟩
      · rintro a b _ _ ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
        exact ⟨u + v, by simp [hu, hv], by simp [divergence_add, hu', hv']⟩
      · rintro r a _ ⟨u, hu, hu'⟩
        exact ⟨r • u, by simp [hu], by simp [divergence_smul, hu']⟩
      · rintro a b _ _ ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
        refine ⟨⁅u, v⁆, by simp [toEnd_lie, hu, hv, LieRing.of_associative_ring_bracket], ?_⟩
        rw [divergence, tr_eq_zero_iff] at hu' hv'
        rw [divergence_lie, map_sub, tr_eq_zero_iff.mpr (u.toEnd_mem_cyclicRelations hv'),
          tr_eq_zero_iff.mpr (v.toEnd_mem_cyclicRelations hu'), sub_self]
    rw [toEnd_injective ((toEnd_lieWordEval U ha).trans hw.symm), h0]
  refine tr_eq_zero_iff.mpr (mem_cyclicRelations_of_forall_exists fun N =>
    ⟨(∑ k ∈ range N, lieWordEval U (component k φ)).divergenceSeries, tr_eq_zero_iff.mp ?_, ?_⟩)
  · show divergenceHom _ = 0
    rw [map_sum]
    exact sum_eq_zero fun k _ => hw _ (mem_lieSeries.mp hφ k)
  · have h := divergenceSeries_mem_degreeGE (lieEval_sub_sum_mem U hφ N)
    have e := divergenceSeries_add (lieEval U φ - ∑ k ∈ range N, lieWordEval U (component k φ))
      (∑ k ∈ range N, lieWordEval U (component k φ))
    rw [sub_add_cancel] at e
    rw [e, add_sub_cancel_right]
    exact h

/-! ### The cocycle rule of the Jacobian -/

theorem evalOperator_cocycleOperator_of_coeff_nil (u : TangentialDerivation R n)
    (g : PowerSeries R) {s : FreeSeries R (Fin n)} (hs : coeff [] s = 0) :
    evalOperator u.cocycleOperator g s = evalOperator u.toEnd g s := by
  have h : ∀ k, (u.cocycleOperator ^ k) s = (u.toEnd ^ k) s ∧ coeff [] ((u.toEnd ^ k) s) = 0 := by
    intro k
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih.1,
        cocycleOperator_apply, ih.2, zero_smul, add_zero]
      exact ⟨rfl, coeff_nil_toEnd u _⟩
  exact GradedCompletion.ext fun d => by simp [evalOperator_apply, seriesSum, (h _).1]

variable [Algebra ℚ R]

theorem exp_cocycleOperator_one (u : TangentialDerivation R n) :
    evalOperator u.cocycleOperator (PowerSeries.exp R) 1 = 1 + u.jacobianSeries := by
  have h : ∀ k, (u.cocycleOperator ^ (k + 1)) 1 = (u.toEnd ^ k) u.divergenceSeries ∧
      coeff [] ((u.toEnd ^ k) u.divergenceSeries) = 0 := by
    intro k
    induction k with
    | zero => simp [cocycleOperator_apply, toEnd_one, coeff_one, coeff_nil_divergenceSeries]
    | succ k ih =>
      rw [pow_succ', pow_succ' u.toEnd, Module.End.mul_apply, Module.End.mul_apply, ih.1,
        cocycleOperator_apply, ih.2, zero_smul, add_zero]
      exact ⟨rfl, coeff_nil_toEnd u _⟩
  refine GradedCompletion.ext fun d => ?_
  rw [map_add, jacobianSeries, evalOperator_apply, evalOperator_apply, seriesSum, seriesSum,
    component_mk, component_mk, sum_range_succ', add_comm]
  refine congrArg₂ (· + ·) (by simp) ?_
  rw [sum_range_succ, map_smul (component d) _ ((u.toEnd ^ d) u.divergenceSeries),
    u.raisesDegree_toEnd.pow_mem
      (mem_degreeGE_one.mpr u.component_zero_divergenceSeries) d d (by omega), smul_zero,
    add_zero]
  exact sum_congr rfl fun k _ => by
    rw [map_smul, map_smul, (h k).1]
    simp [jacobianKernel, PowerSeries.coeff_exp]

/-- The cocycle rule of the Jacobian for the Campbell–Hausdorff product. -/
theorem jacobian_lieEval_bch (U : Fin 2 → TangentialDerivation R n) {s : FreeSeries R (Fin n)}
    (hs : CyclicWords.tr R (Fin n) s = (U 1).jacobian) :
    (lieEval U (bch R)).jacobian =
      (U 0).jacobian + CyclicWords.tr R (Fin n) ((U 0).exp s) := by
  set T := fun y => (U y).cocycleOperator with hTdef
  have hT : ∀ y, RaisesDegree (T y) := fun y => (U y).raisesDegree_cocycleOperator
  set w := lieEval U (bch R) with hw
  set E := evalOperators T (bch R) with hE
  have hlie : bch R ∈ lieSeries R (Fin 2) := bch_mem_lieSeries
  have hpow : ∀ k, (E ^ k) 1 - (w.cocycleOperator ^ k) 1 ∈ reducedRelations R n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := evalOperators_cocycleOperator_mem_reducedRelations U hlie ih
      rw [map_sub] at h1
      have h2 := evalOperators_cocycleOperator_sub_mem U hlie ((w.cocycleOperator ^ k) 1)
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      simpa [hE, hw, hTdef] using add_mem h1 h2
  have hexp : evalOperator E (PowerSeries.exp R) 1 -
      evalOperator w.cocycleOperator (PowerSeries.exp R) 1 ∈ cyclicRelations R (Fin n) := by
    refine mem_cyclicRelations.mpr fun j => ?_
    rw [map_sub, evalOperator_apply, evalOperator_apply, seriesSum, seriesSum, component_mk,
      component_mk, ← sum_sub_distrib]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul, map_smul, ← smul_sub, ← map_sub]
    exact Submodule.smul_mem _ _
      (mem_cyclicRelations.mp (mem_reducedRelations.mp (hpow k)).1 j)
  have hprod : evalOperator E (PowerSeries.exp R) 1 =
      1 + ((U 0).jacobianSeries + (U 0).exp (U 1).jacobianSeries) := by
    have e := congrArg (evalOperators T) (exp_log
      (GradedCompletion.exp (var 0) (component_zero_var 0) *
        GradedCompletion.exp (var 1) (component_zero_var 1) : FreeSeries R (Fin 2))
      (by simp [component_mul, component_zero_exp]))
    simp only [evalOperators_mul hT, GradedCompletion.exp, evalOperators_evalSeries hT,
      evalOperators_var hT] at e
    simp only [hE, bch, GradedCompletion.exp]
    rw [e, Module.End.mul_apply, hTdef, exp_cocycleOperator_one, map_add,
      exp_cocycleOperator_one, evalOperator_cocycleOperator_of_coeff_nil, ← exp_apply, add_assoc]
    exact coeff_eq_zero_of_mem_degreeGE (evalOperator_mem_degreeGE (U 1).raisesDegree_toEnd _
      (mem_degreeGE_one.mpr (U 1).component_zero_divergenceSeries)) _ Nat.one_pos
  rw [hprod, exp_cocycleOperator_one, add_sub_add_left_eq_sub, ← tr_eq_zero_iff, map_sub,
    map_add, sub_eq_zero] at hexp
  rw [jacobian_eq_tr w, ← hexp, tr_exp_congr (U 0)
    (hs.trans (jacobian_eq_tr (U 1))), ← jacobian_eq_tr]

end TangentialDerivation

end

end Canon
