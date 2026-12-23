import Canon.Other.Proofs.Lemmas.FiniteType.Completion.Series
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Algebra
import Canon.Other.Proofs.Lemmas.FiniteType.Series.TangentialExpansion

/-!
# Lie series of tangential derivations

Evaluation of series in non-commuting variables at operators that raise the degree is a
homomorphism of algebras, compatible with power series in one variable. At tangential derivations
a Lie series evaluates to a tangential derivation, `lieEval`, natural in the simplicial and
coproduct maps.

## Main definitions

* `Canon.evalOperatorsHom`
* `Canon.TangentialDerivation.lieEval`

## Main results

* `Canon.evalOperators_mul`, `Canon.evalOperators_evalSeries`
* `Canon.TangentialDerivation.toEnd_lieEval`, `Canon.TangentialDerivation.pullback_lieEval`
-/

namespace Canon

noncomputable section

open GradedCompletion FreeSeries Finset

attribute [local instance] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {X X' Y : Type*}

/-- An element of degree at least `k` for every `k` is zero. -/
theorem FreeSeries.eq_of_forall_sub_mem_degreeGE {s t : FreeSeries R X}
    (h : ∀ k, s - t ∈ degreeGE k) : s = t :=
  GradedCompletion.ext fun n => by simpa [sub_eq_zero] using h (n + 1) n n.lt_succ_self

theorem lift_apply_mem_degreeGE {T : Y → Module.End R (FreeSeries R X)}
    (hT : ∀ y, RaisesDegree (T y)) {k j : ℕ} {a : FreeAlgebra R Y} (ha : a ∈ freeGrading R Y k)
    {s : FreeSeries R X} (hs : s ∈ degreeGE j) :
    FreeAlgebra.lift R T a s ∈ degreeGE (j + k) := by
  rw [freeGrading_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    clear * - hT hs
    induction w with
    | nil => simpa [wordProd] using hs
    | cons y l ih =>
      have hx : (wordProd (y :: l) : FreeAlgebra R Y) = FreeAlgebra.ι R y * wordProd l := by
        simp [wordProd]
      rw [hx, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply]
      exact hT y _ _ ih
  | zero => simp
  | add x x' _ _ hx hx' => rw [map_add, LinearMap.add_apply]; exact add_mem hx hx'
  | smul r x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

variable {T : Y → Module.End R (FreeSeries R X)}

theorem evalOperators_apply (T : Y → Module.End R (FreeSeries R X)) (φ : FreeSeries R Y)
    (s : FreeSeries R X) : evalOperators T φ s =
      seriesSum fun k => FreeAlgebra.lift R T (component k φ) s := rfl

theorem evalOperators_sub_sum_mem (hT : ∀ y, RaisesDegree (T y)) (φ : FreeSeries R Y)
    (s : FreeSeries R X) (K : ℕ) :
    evalOperators T φ s - ∑ k ∈ range K, FreeAlgebra.lift R T (component k φ) s ∈ degreeGE K := by
  intro m hm
  rw [evalOperators_apply, map_sub, map_sum, component_seriesSum (fun k => by
    simpa using lift_apply_mem_degreeGE hT (component_mem k φ) (mem_degreeGE_zero s)) hm, sub_self]

theorem evalOperators_mem_degreeGE (hT : ∀ y, RaisesDegree (T y)) {j k : ℕ}
    {φ : FreeSeries R Y} (hφ : φ ∈ degreeGE k) {s : FreeSeries R X} (hs : s ∈ degreeGE j) :
    evalOperators T φ s ∈ degreeGE (j + k) := by
  intro m hm
  rw [evalOperators_apply, seriesSum, component_mk]
  refine sum_eq_zero fun i _ => ?_
  rcases lt_or_ge i k with hi | hi
  · simp [hφ i hi]
  · exact lift_apply_mem_degreeGE hT (component_mem i φ) hs m (by omega)

theorem evalOperators_add (T : Y → Module.End R (FreeSeries R X)) (φ ψ : FreeSeries R Y) :
    evalOperators T (φ + ψ) = evalOperators T φ + evalOperators T ψ :=
  LinearMap.ext fun s => GradedCompletion.ext fun n => by
    simp [evalOperators_apply, seriesSum, sum_add_distrib]

theorem evalOperators_smul (T : Y → Module.End R (FreeSeries R X)) (r : R) (φ : FreeSeries R Y) :
    evalOperators T (r • φ) = r • evalOperators T φ :=
  LinearMap.ext fun s => GradedCompletion.ext fun n => by
    simp [evalOperators_apply, seriesSum, smul_sum]

theorem evalOperators_mul (hT : ∀ y, RaisesDegree (T y)) (φ ψ : FreeSeries R Y) :
    evalOperators T (φ * ψ) = evalOperators T φ * evalOperators T ψ := by
  refine LinearMap.ext fun s => FreeSeries.eq_of_forall_sub_mem_degreeGE fun K => ?_
  set L := fun k (χ : FreeSeries R Y) => FreeAlgebra.lift R T (component k χ)
  have h1 := evalOperators_sub_sum_mem hT (φ * ψ) s K
  have h2 := evalOperators_sub_sum_mem hT φ (evalOperators T ψ s) K
  have h3 : ∑ k ∈ range K, L k φ (evalOperators T ψ s) -
      ∑ k ∈ range K, L k φ (∑ j ∈ range K, L j ψ s) ∈ degreeGE K := by
    rw [← sum_sub_distrib]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← map_sub]
    exact fun m hm => lift_apply_mem_degreeGE hT (component_mem k φ)
      (evalOperators_sub_sum_mem hT ψ s K) m (by omega)
  have h4 : ∑ k ∈ range K, L k (φ * ψ) s - ∑ k ∈ range K, L k φ (∑ j ∈ range K, L j ψ s) ∈
      degreeGE K := by
    have hsub : (range K).biUnion antidiagonal ⊆ range K ×ˢ range K := fun p hp => by
      simp only [mem_biUnion, mem_range, mem_antidiagonal, mem_product] at hp ⊢
      omega
    have e : ∑ k ∈ range K, L k (φ * ψ) s =
        ∑ p ∈ (range K).biUnion antidiagonal, L p.1 φ (L p.2 ψ s) := by
      rw [sum_biUnion fun a _ b _ hab => disjoint_left.mpr fun p ha hb =>
        hab ((mem_antidiagonal.mp ha).symm.trans (mem_antidiagonal.mp hb))]
      simp [L, component_mul, map_sum, map_mul, LinearMap.sum_apply]
    rw [e, sum_congr rfl fun k _ => map_sum (L k φ) _ _, ← sum_product', ← sum_sdiff hsub,
      sub_add_cancel_right]
    refine neg_mem (Submodule.sum_mem _ fun p hp => ?_)
    simp only [mem_sdiff, mem_biUnion, mem_range, mem_antidiagonal, mem_product, not_exists,
      not_and] at hp
    have h := lift_apply_mem_degreeGE hT (component_mem p.1 φ)
      (lift_apply_mem_degreeGE hT (component_mem p.2 ψ) (mem_degreeGE_zero s))
    refine fun m hm => h m ?_
    by_contra hlt
    exact hp.2 (p.1 + p.2) (by omega) rfl
  convert sub_mem (add_mem h1 h4) (add_mem h2 h3) using 1
  simp only [Module.End.mul_apply, L]
  abel

/-- Evaluation at operators that raise the degree, as a homomorphism of algebras. -/
def evalOperatorsHom (T : Y → Module.End R (FreeSeries R X)) (hT : ∀ y, RaisesDegree (T y)) :
    FreeSeries R Y →ₐ[R] Module.End R (FreeSeries R X) :=
  AlgHom.ofLinearMap
    { toFun := evalOperators T
      map_add' := evalOperators_add T
      map_smul' := evalOperators_smul T }
    (LinearMap.ext fun s => evalOperators_one T s) (evalOperators_mul hT)

@[simp]
theorem evalOperatorsHom_apply (T : Y → Module.End R (FreeSeries R X))
    (hT : ∀ y, RaisesDegree (T y)) (φ : FreeSeries R Y) :
    evalOperatorsHom T hT φ = evalOperators T φ := rfl

theorem evalOperators_var (hT : ∀ y, RaisesDegree (T y)) (y : Y) :
    evalOperators T (var y) = T y := by
  refine LinearMap.ext fun s => GradedCompletion.ext fun n => ?_
  rcases n with _ | n
  · simpa [evalOperators_apply, seriesSum, component_var] using
      (hT y 0 s (mem_degreeGE_zero s) 0 (by omega)).symm
  · rw [evalOperators_apply, seriesSum, component_mk,
      sum_eq_single 1 (fun k _ hk => by simp [component_var, hk]) (by simp)]
    simp [component_var]

theorem raisesDegree_evalOperators (hT : ∀ y, RaisesDegree (T y)) {φ : FreeSeries R Y}
    (hφ : component 0 φ = 0) : RaisesDegree (evalOperators T φ) :=
  fun _ _ hs => evalOperators_mem_degreeGE hT (mem_degreeGE_one.mpr hφ) hs

theorem evalSeries_sub_sum_mem (x : FreeSeries R Y) (hx : component 0 x = 0) (f : PowerSeries R)
    (K : ℕ) :
    evalSeries x hx f - ∑ k ∈ range K, PowerSeries.coeff k f • x ^ k ∈ degreeGE K := by
  intro m hm
  rw [map_sub, map_sum, component_evalSeries, sub_eq_zero]
  simp only [map_smul]
  refine sum_subset (range_subset_range.mpr hm) fun k _ hk => ?_
  simp only [mem_range] at hk
  rw [pow_mem_degreeGE hx k m (by omega), smul_zero]

theorem evalOperators_evalSeries (hT : ∀ y, RaisesDegree (T y)) (x : FreeSeries R Y)
    (hx : component 0 x = 0) (f : PowerSeries R) :
    evalOperators T (evalSeries x hx f) = evalOperator (evalOperators T x) f := by
  refine LinearMap.ext fun s => FreeSeries.eq_of_forall_sub_mem_degreeGE fun K => ?_
  have h1 : evalOperators T (evalSeries x hx f - ∑ k ∈ range (K + 1),
      PowerSeries.coeff k f • x ^ k) s ∈ degreeGE (0 + (K + 1)) :=
    evalOperators_mem_degreeGE hT (evalSeries_sub_sum_mem x hx f (K + 1)) (mem_degreeGE_zero s)
  have h2 := sub_sum_range_mem (raisesDegree_evalOperators hT hx) f s K
  rw [← evalOperatorsHom_apply T hT, map_sub, map_sum, LinearMap.sub_apply] at h1
  simp only [map_smul, map_pow, evalOperatorsHom_apply, LinearMap.sum_apply,
    LinearMap.smul_apply] at h1
  intro m hm
  have e1 := h1 m (by omega)
  have e2 := h2 m (by omega)
  rw [map_sub, sub_eq_zero] at e1 e2 ⊢
  rw [e1, e2]

/-- A map of series that preserves the degree and intertwines two families of operators
intertwines their evaluations. -/
theorem evalOperators_intertwine {T' : Y → Module.End R (FreeSeries R X')}
    (hT : ∀ y, RaisesDegree (T y)) (hT' : ∀ y, RaisesDegree (T' y))
    (L : FreeSeries R X →ₗ[R] FreeSeries R X')
    (hL : ∀ k s, s ∈ degreeGE k → L s ∈ degreeGE k) (h : ∀ y s, L (T y s) = T' y (L s))
    (φ : FreeSeries R Y) (s : FreeSeries R X) :
    L (evalOperators T φ s) = evalOperators T' φ (L s) := by
  have key : ∀ a s, L (FreeAlgebra.lift R T a s) = FreeAlgebra.lift R T' a (L s) := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 r => intro s; simp
    | grade1 y => intro s; simpa using h y s
    | mul a b ha hb => intro s; simp [map_mul, ha, hb]
    | add a b ha hb => intro s; simp [map_add, ha, hb]
  refine FreeSeries.eq_of_forall_sub_mem_degreeGE fun K => ?_
  have h1 := hL _ _ (evalOperators_sub_sum_mem hT φ s K)
  have h2 := evalOperators_sub_sum_mem hT' φ (L s) K
  simp only [map_sub, map_sum, key] at h1
  simpa using sub_mem h1 h2

namespace TangentialDerivation

variable {m n : ℕ}

theorem mem_filtration_of_toEnd {k : ℕ} {u : TangentialDerivation R n}
    (h : ∀ i, u.toEnd (var i) ∈ degreeGE (k + 1)) : u ∈ filtration k := by
  intro i d hd
  set c : FreeSeries R (Fin n) := GradedCompletion.of d ⟨component d (u.coord i), component_mem d _⟩
  have hc : ∀ e, component e c = if e = d then component d (u.coord i) else 0 := fun e => by
    simp [c, component_of]
  have hlie : c ∈ lieSeries R (Fin n) := mem_lieSeries.mpr fun e => by
    rw [hc]
    split_ifs
    · exact mem_lieSeries.mp (u.coord_mem i) d
    · exact zero_mem _
  have hi : coeff [i] c = 0 := by
    rcases eq_or_ne d 1 with rfl | hd1
    · simpa [coeff, hc] using u.coeff_self i
    · simp [coeff, hc, Ne.symm hd1]
  have hv : (var i : FreeSeries R (Fin n)) ∈ degreeGE 1 :=
    mem_degreeGE_one.mpr (component_zero_var i)
  have e : var i * c = c * var i := by
    refine GradedCompletion.ext fun e => ?_
    rw [component_mul, component_mul]
    simp only [component_var, hc, ite_mul, zero_mul, mul_ite, mul_zero]
    by_cases he : e = d + 1
    · subst he
      have h0 := h i (d + 1) (by omega)
      rw [toEnd_var, map_sub, sub_eq_zero, component_mul, component_mul] at h0
      simp only [component_var, ite_mul, zero_mul, mul_ite, mul_zero] at h0
      rw [sum_eq_single (1, d) (fun p hp hne => ?_) (by simp [add_comm]),
        sum_eq_single (d, 1) (fun p hp hne => ?_) (by simp)] at h0
      · rw [sum_eq_single (1, d) (fun p hp hne => ?_) (by simp [add_comm]),
          sum_eq_single (d, 1) (fun p hp hne => ?_) (by simp)]
        · simpa using h0
        all_goals
          rw [mem_antidiagonal] at hp
          split_ifs <;> first | rfl | (exfalso; apply hne; ext <;> omega)
      all_goals
        rw [mem_antidiagonal] at hp
        split_ifs <;> first | rfl | (exfalso; apply hne; ext <;> omega)
    · rw [sum_eq_zero fun p hp => ?_, sum_eq_zero fun p hp => ?_]
      all_goals
        rw [mem_antidiagonal] at hp
        split_ifs <;> first | rfl | omega
  have h0 := eq_zero_of_var_mul_eq_mul_var hlie hi e
  simpa [hc] using congrArg (component d) h0

variable (U : Y → TangentialDerivation R n)

theorem exists_toEnd_eq_lift (f : Fin m → Option (Fin n)) {a : FreeAlgebra R Y}
    (ha : a ∈ lieWords R Y) :
    ∃ w : TangentialDerivation R n,
      w.toEnd = FreeAlgebra.lift R (fun y => (U y).toEnd) a ∧
        (w.pullback f).toEnd = FreeAlgebra.lift R (fun y => ((U y).pullback f).toEnd) a := by
  refine LieSubalgebra.lieSpan_induction (p := fun a _ => ∃ w : TangentialDerivation R n,
      w.toEnd = FreeAlgebra.lift R (fun y => (U y).toEnd) a ∧
        (w.pullback f).toEnd = FreeAlgebra.lift R (fun y => ((U y).pullback f).toEnd) a)
    R ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨y, rfl⟩
    exact ⟨U y, by simp, by simp⟩
  · exact ⟨0, by simp, by simp [show (0 : TangentialDerivation R n).pullback f = 0 from
      map_zero (pullbackHom f)]⟩
  · rintro a b _ _ ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
    exact ⟨u + v, by simp [hu, hv], by simp [pullback_add, hu', hv']⟩
  · rintro r a _ ⟨u, hu, hu'⟩
    exact ⟨r • u, by simp [hu], by simp [pullback_smul, hu']⟩
  · rintro a b _ _ ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
    exact ⟨⁅u, v⁆, by simp [toEnd_lie, hu, hv, LieRing.of_associative_ring_bracket],
      by simp [pullback_lie, toEnd_lie, hu', hv', LieRing.of_associative_ring_bracket]⟩

open Classical in
/-- The value of a Lie word at tangential derivations; zero on elements that are not Lie
words. -/
def lieWordEval (a : FreeAlgebra R Y) : TangentialDerivation R n :=
  if ha : a ∈ lieWords R Y then (exists_toEnd_eq_lift U some ha).choose else 0

theorem toEnd_lieWordEval {a : FreeAlgebra R Y} (ha : a ∈ lieWords R Y) :
    (lieWordEval U a).toEnd = FreeAlgebra.lift R (fun y => (U y).toEnd) a := by
  rw [lieWordEval, dif_pos ha]
  exact (exists_toEnd_eq_lift U some ha).choose_spec.1

theorem pullback_lieWordEval (f : Fin m → Option (Fin n)) {a : FreeAlgebra R Y}
    (ha : a ∈ lieWords R Y) :
    (lieWordEval U a).pullback f = lieWordEval (fun y => (U y).pullback f) a := by
  obtain ⟨w, h, h'⟩ := exists_toEnd_eq_lift U f ha
  refine toEnd_injective ?_
  rw [toEnd_lieWordEval _ ha, ← h',
    toEnd_injective (h.trans (toEnd_lieWordEval U ha).symm)]

theorem raisesDegree_family (y : Y) : RaisesDegree (U y).toEnd := (U y).raisesDegree_toEnd

theorem lieWordEval_mem_filtration {k : ℕ} {a : FreeAlgebra R Y} (ha : a ∈ lieWords R Y)
    (hk : a ∈ freeGrading R Y k) : lieWordEval U a ∈ filtration k :=
  mem_filtration_of_toEnd fun i => by
    rw [toEnd_lieWordEval U ha, add_comm k 1]
    exact lift_apply_mem_degreeGE (raisesDegree_family U) hk
      (mem_degreeGE_one.mpr (component_zero_var i))

open Classical in
/-- The value of a Lie series at tangential derivations; zero on series that are not Lie. -/
def lieEval (φ : FreeSeries R Y) : TangentialDerivation R n :=
  if hφ : φ ∈ lieSeries R Y then
    { coord := fun i => seriesSum fun k => (lieWordEval U (component k φ)).coord i
      coord_mem := fun i => mem_lieSeries.mpr fun d => by
        rw [seriesSum, component_mk]
        exact Submodule.sum_mem (lieWords R (Fin n)).toSubmodule fun k _ =>
          mem_lieSeries.mp ((lieWordEval U (component k φ)).coord_mem i) d
      coeff_self := fun i => by
        have h : ∀ k, (lieWordEval U (component k φ)).coord i ∈ degreeGE k := fun k =>
          lieWordEval_mem_filtration U (mem_lieSeries.mp hφ k) (component_mem k φ) i
        have e : coeff [i] (seriesSum fun k => (lieWordEval U (component k φ)).coord i) =
            ∑ k ∈ range 2, coeff [i] ((lieWordEval U (component k φ)).coord i) := by
          simp [coeff, component_seriesSum h (N := 2) (n := 1) (by omega), sum_range_succ]
        rw [e]
        exact sum_eq_zero fun k _ => (lieWordEval U (component k φ)).coeff_self i }
  else 0

variable {φ : FreeSeries R Y}

theorem lieEval_sub_sum_mem (hφ : φ ∈ lieSeries R Y) (K : ℕ) :
    lieEval U φ - ∑ k ∈ range K, lieWordEval U (component k φ) ∈ filtration K := by
  intro i d hd
  have h : ∀ k, (lieWordEval U (component k φ)).coord i ∈ degreeGE k := fun k =>
    lieWordEval_mem_filtration U (mem_lieSeries.mp hφ k) (component_mem k φ) i
  have e : (∑ k ∈ range K, lieWordEval U (component k φ)).coord =
      ∑ k ∈ range K, (lieWordEval U (component k φ)).coord :=
    map_sum (coordHom (R := R) (n := n)) _ _
  rw [coord_sub, Pi.sub_apply, e, Finset.sum_apply, map_sub, map_sum, lieEval, dif_pos hφ,
    component_seriesSum h hd, sub_self]

theorem toEnd_lieEval (hφ : φ ∈ lieSeries R Y) :
    (lieEval U φ).toEnd = evalOperators (fun y => (U y).toEnd) φ := by
  refine LinearMap.ext fun s => FreeSeries.eq_of_forall_sub_mem_degreeGE fun K => ?_
  have h1 := toEnd_mem_degreeGE (lieEval_sub_sum_mem U hφ K) (mem_degreeGE_zero s)
  rw [zero_add] at h1
  have e : (∑ k ∈ range K, lieWordEval U (component k φ)).toEnd =
      ∑ k ∈ range K, (lieWordEval U (component k φ)).toEnd :=
    map_sum (toEndHom (R := R) (n := n)) _ _
  simp only [toEnd_sub, e, LinearMap.sub_apply, LinearMap.sum_apply,
    toEnd_lieWordEval U (mem_lieSeries.mp hφ _)] at h1
  simpa using sub_mem h1 (evalOperators_sub_sum_mem (raisesDegree_family U) φ s K)

theorem lieEval_mem_filtration {k : ℕ} (hφ : φ ∈ lieSeries R Y) (hk : φ ∈ degreeGE k) :
    lieEval U φ ∈ filtration k :=
  mem_filtration_of_toEnd fun i => by
    rw [toEnd_lieEval U hφ, add_comm k 1]
    exact evalOperators_mem_degreeGE (raisesDegree_family U) hk
      (mem_degreeGE_one.mpr (component_zero_var i))

theorem lieEval_var (y : Y) : lieEval U (var y) = U y :=
  toEnd_injective ((toEnd_lieEval U (var_mem_lieSeries y)).trans
    (evalOperators_var (raisesDegree_family U) y))

theorem lieEval_add {ψ : FreeSeries R Y} (hφ : φ ∈ lieSeries R Y) (hψ : ψ ∈ lieSeries R Y) :
    lieEval U (φ + ψ) = lieEval U φ + lieEval U ψ :=
  toEnd_injective <| by
    rw [toEnd_lieEval U (add_mem hφ hψ), toEnd_add, toEnd_lieEval U hφ, toEnd_lieEval U hψ,
      evalOperators_add]

theorem lieEval_smul (r : R) (hφ : φ ∈ lieSeries R Y) :
    lieEval U (r • φ) = r • lieEval U φ :=
  toEnd_injective <| by
    rw [toEnd_lieEval U (Submodule.smul_mem _ r hφ), toEnd_smul, toEnd_lieEval U hφ,
      evalOperators_smul]

theorem pullback_lieEval (f : Fin m → Option (Fin n)) (hφ : φ ∈ lieSeries R Y) :
    (lieEval U φ).pullback f = lieEval (fun y => (U y).pullback f) φ := by
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration fun K => ?_)
  have h1 := pullback_mem_filtration f (lieEval_sub_sum_mem U hφ K)
  have h2 := lieEval_sub_sum_mem (fun y => (U y).pullback f) hφ K
  rw [← pullbackHom_apply, map_sub, map_sum] at h1
  simp only [pullbackHom_apply, pullback_lieWordEval U f (mem_lieSeries.mp hφ _)] at h1
  simpa using sub_mem h1 h2

end TangentialDerivation

end

end Canon
