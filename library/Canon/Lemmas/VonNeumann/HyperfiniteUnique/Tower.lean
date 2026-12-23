import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Defs

/-!
# A dense dyadic tower from refinements of matrix units

Part of the proof that two hyperfinite factors of type II₁ are isomorphic (Murray and
von Neumann): a factor in which every system of `2 ^ k × 2 ^ k` matrix units can be refined so as
to approximate finitely many given operators in trace norm contains a dyadic tower whose levels
approximate every operator of the factor.

## Main definitions

* `VonNeumannAlgebra.halfUnits e`: the family of level `k` obtained from a family of level
  `k + 1` by summing over the last letter.
* `VonNeumannAlgebra.coarsenUnits k e m`: the family of level `m ≤ k` below a family `e` of
  level `k`. It is defined by recursion on `k`, so that no level has to be rewritten along an
  equation between natural numbers.

## Main statements

* `VonNeumannAlgebra.coarsenUnits_eq_of_forall_eq_sum_append`: a family that is the sum of a
  finer one over the last `j` letters is its coarsening.
* `VonNeumannAlgebra.IsTraceSeq.exists_pos_le_norm_ampApply_sub`: a finite-dimensional space
  of operators of `M` is closed for the trace norm.
* `VonNeumannAlgebra.exists_isDyadicTower_of_refinement`: the tower, built stage by stage; each
  stage is a proper refinement because `M` is infinite-dimensional.
* `VonNeumannAlgebra.exists_isDyadicTower_dense_of_refinement`: the tower is dense in trace norm
  when `M` is approximated by a sequence of finite-dimensional `*`-algebras.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The family of level `k` obtained from a family of level `k + 1` by summing over the last
letter of the two words. -/
def halfUnits {k : ℕ} (e : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → H →L[ℂ] H) :
    (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H :=
  fun a b => ∑ c : Bool, e (Fin.snoc (α := fun _ => Bool) a c) (Fin.snoc (α := fun _ => Bool) b c)

/-- Summing over the last letter turns matrix units of level `k + 1` into matrix units of level
`k` with the same sum. -/
theorem IsMatrixUnitsOf.halfUnits [CompleteSpace H] {k : ℕ}
    {e : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → H →L[ℂ] H} {p : H →L[ℂ] H}
    (he : IsMatrixUnitsOf e p) : IsMatrixUnitsOf (halfUnits e) p := by
  refine ⟨fun a b a' b' => ?_, fun a b => ?_, ?_⟩
  · simp only [VonNeumannAlgebra.halfUnits, Finset.sum_mul, Finset.mul_sum, he.mul, Fin.snoc_inj]
    by_cases h : b = a'
    · simp [h]
    · simp [h]
  · simp only [VonNeumannAlgebra.halfUnits, star_sum, he.star_eq]
  · rw [← he.sum_eq, ← (Fin.snocEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl

/-- The span of the coarser family lies in the span of the finer one. -/
theorem unitsSpan_halfUnits_le {k : ℕ}
    (e : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → H →L[ℂ] H) :
    unitsSpan (halfUnits e) ≤ unitsSpan e := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ab, rfl⟩
  exact Submodule.sum_mem _ fun c _ => Submodule.subset_span ⟨(_, _), rfl⟩

/-- The family of level `m` below a family `e` of level `k`, obtained by summing over the last
`k - m` letters; it is `0` for `k < m`. -/
def coarsenUnits : ∀ k : ℕ, ((Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H) → ∀ m : ℕ,
    (Fin m → Bool) → (Fin m → Bool) → H →L[ℂ] H
  | 0, e, m => if h : m = 0 then h ▸ e else 0
  | k + 1, e, m => if h : m = k + 1 then h ▸ e else coarsenUnits k (halfUnits e) m

/-- Coarsening to the level of the family changes nothing. -/
@[simp]
theorem coarsenUnits_self (k : ℕ) (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H) :
    coarsenUnits k e k = e := by
  cases k <;> simp [coarsenUnits]

/-- Below level `k + 1`, coarsening first sums over the last letter. -/
theorem coarsenUnits_succ_of_le {k m : ℕ} (h : m ≤ k)
    (e : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → H →L[ℂ] H) :
    coarsenUnits (k + 1) e m = coarsenUnits k (halfUnits e) m := by
  have hne : m ≠ k + 1 := by omega
  simp [coarsenUnits, hne]

/-- Each coarsening is obtained from the next finer one by summing over the last letter. -/
theorem coarsenUnits_eq_halfUnits {k m : ℕ} (h : m < k)
    (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H) :
    coarsenUnits k e m = halfUnits (coarsenUnits k e (m + 1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with rfl | hlt
    · rw [coarsenUnits_self, coarsenUnits_succ_of_le le_rfl, coarsenUnits_self]
    · rw [coarsenUnits_succ_of_le hlt.le, coarsenUnits_succ_of_le hlt, ih hlt]

/-- Coarsening in two steps is coarsening in one. -/
theorem coarsenUnits_coarsenUnits {k k' m : ℕ} (hm : m ≤ k) (hk : k ≤ k')
    (e : (Fin k' → Bool) → (Fin k' → Bool) → H →L[ℂ] H) :
    coarsenUnits k (coarsenUnits k' e k) m = coarsenUnits k' e m := by
  induction k' with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [coarsenUnits_self]
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [coarsenUnits_self]
    · have hk' : k ≤ k' := Nat.lt_succ_iff.mp hlt
      rw [coarsenUnits_succ_of_le hk', coarsenUnits_succ_of_le (hm.trans hk'), ih hk']

/-- A property of families that passes from level `k + 1` to level `k` under `halfUnits` passes
to all coarser levels. -/
theorem coarsenUnits_induction
    {P : ∀ k : ℕ, ((Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H) → Prop}
    (hP : ∀ k e, P (k + 1) e → P k (halfUnits e)) {k m : ℕ} (hm : m ≤ k)
    {e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H} (he : P k e) : P m (coarsenUnits k e m) := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := by omega
    rwa [coarsenUnits_self]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · rwa [coarsenUnits_self]
    · have hm' : m ≤ k := Nat.lt_succ_iff.mp hlt
      rw [coarsenUnits_succ_of_le hm']
      exact ih hm' (hP k e he)


/-- If a family `e` of level `k` is obtained from a family `e'` of level `k + j` by summing over
the last `j` letters, then `e` is the coarsening of `e'` to level `k`. -/
theorem coarsenUnits_eq_of_forall_eq_sum_append {k : ℕ} :
    ∀ {j : ℕ} {e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H}
      {e' : (Fin (k + j) → Bool) → (Fin (k + j) → Bool) → H →L[ℂ] H},
      (∀ a b, e a b = ∑ c : Fin j → Bool, e' (Fin.append a c) (Fin.append b c)) →
      coarsenUnits (k + j) e' k = e
  | 0, e, e', h => by
    refine (coarsenUnits_self k e').trans ?_
    funext a b
    have hc : ∀ (a : Fin k → Bool) (c : Fin 0 → Bool), Fin.append a c = a := fun a c => by
      rw [Subsingleton.elim c Fin.elim0, Fin.append_elim0]
      rfl
    rw [h a b, Fintype.sum_unique, hc, hc]
  | j + 1, e, e', h => by
    refine (coarsenUnits_succ_of_le (Nat.le_add_right k j) e').trans ?_
    refine coarsenUnits_eq_of_forall_eq_sum_append fun a b => ?_
    rw [h a b, ← (Fin.snocEquiv fun _ : Fin (j + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
    change e' (Fin.append a (Fin.snoc c x)) (Fin.append b (Fin.snoc c x)) = _
    rw [Fin.append_snoc, Fin.append_snoc]

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- A finite-dimensional space of operators of `M` is closed for the trace norm: an operator of
`M` outside it stays at a positive distance. -/
theorem IsTraceSeq.exists_pos_le_norm_ampApply_sub (hΞ : M.IsTraceSeq Ξ)
    (V : Submodule ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ V] (hV : ∀ a ∈ V, a ∈ M)
    {z : H →L[ℂ] H} (hz : z ∈ M) (hzV : z ∉ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ V, δ ≤ ‖ampApply Ξ (z - y)‖ := by
  let L : (H →L[ℂ] H) →ₗ[ℂ] lp (fun _ : ℕ => H) 2 :=
    { toFun := ampApply Ξ
      map_add' := ampApply_add Ξ
      map_smul' := ampApply_smul Ξ }
  have hclosed : IsClosed (V.map L : Set (lp (fun _ : ℕ => H) 2)) :=
    Submodule.closed_of_finiteDimensional (V.map L)
  have hne : (V.map L : Set (lp (fun _ : ℕ => H) 2)).Nonempty := ⟨0, zero_mem _⟩
  have hnot : L z ∉ (V.map L : Set (lp (fun _ : ℕ => H) 2)) := by
    rintro ⟨y, hy, hyz⟩
    have h0 : ampApply Ξ (z - y) = 0 := by
      rw [ampApply_sub]
      exact sub_eq_zero.mpr hyz.symm
    have hzy : z = y := sub_eq_zero.mp (hΞ.faithful _ (sub_mem hz (hV y hy)) h0)
    exact hzV (hzy ▸ hy)
  refine ⟨_, (hclosed.notMem_iff_infDist_pos hne).mp hnot, fun y hy => ?_⟩
  refine (Metric.infDist_le_dist_of_mem (Submodule.mem_map_of_mem hy)).trans_eq ?_
  rw [dist_eq_norm, ampApply_sub]
  rfl

/-- The span of a finite family of matrix units is finite-dimensional. -/
instance finiteDimensional_unitsSpan {ι : Type*} [Finite ι] (e : ι → ι → H →L[ℂ] H) :
    FiniteDimensional ℂ (unitsSpan e) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- An infinite-dimensional von Neumann algebra is not contained in the span of finitely many
operators. -/
theorem exists_mem_notMem_unitsSpan (hinf : ¬ FiniteDimensional ℂ M.toStarSubalgebra)
    {ι : Type*} [Finite ι] (e : ι → ι → H →L[ℂ] H) : ∃ z ∈ M, z ∉ unitsSpan e := by
  by_contra hcon
  have hle : M.toStarSubalgebra.toSubalgebra.toSubmodule ≤ unitsSpan e := fun z hz =>
    by_contra fun h => hcon ⟨z, hz, h⟩
  exact hinf (Submodule.finiteDimensional_of_le hle)


/-- The span of a family of operators of `M` lies in `M`. -/
theorem mem_of_mem_unitsSpan {ι : Type*} {e : ι → ι → H →L[ℂ] H} (he : ∀ a b, e a b ∈ M)
    {y : H →L[ℂ] H} (hy : y ∈ unitsSpan e) : y ∈ M := by
  have hle : unitsSpan e ≤ M.toStarSubalgebra.toSubalgebra.toSubmodule :=
    Submodule.span_le.mpr (by rintro _ ⟨ab, rfl⟩; exact he _ _)
  exact hle hy

/-- One step of the construction of the tower: matrix units of an infinite-dimensional `M` that
can be refined so as to approximate finitely many given operators can be refined *properly* so
as to approximate finitely many given operators. -/
theorem exists_coarsenUnits_eq_of_refinement (hinf : ¬ FiniteDimensional ℂ M.toStarSubalgebra)
    (hΞ : M.IsTraceSeq Ξ) {k : ℕ} {e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H}
    (hemem : ∀ a b, e a b ∈ M)
    (href : ∀ (m : ℕ) (x : Fin m → H →L[ℂ] H), (∀ i, x i ∈ M) → ∀ ε : ℝ, 0 < ε →
      ∃ (j : ℕ) (e' : (Fin (k + j) → Bool) → (Fin (k + j) → Bool) → H →L[ℂ] H),
        IsMatrixUnitsOf e' 1 ∧ (∀ a b, e' a b ∈ M) ∧
        (∀ a b, e a b = ∑ c : Fin j → Bool, e' (Fin.append a c) (Fin.append b c)) ∧
        ∀ i, ∃ y ∈ unitsSpan e', ‖ampApply Ξ (x i - y)‖ < ε)
    {m : ℕ} (x : Fin m → H →L[ℂ] H) (hx : ∀ i, x i ∈ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k' : ℕ) (e' : (Fin k' → Bool) → (Fin k' → Bool) → H →L[ℂ] H), k < k' ∧
      IsMatrixUnitsOf e' 1 ∧ (∀ a b, e' a b ∈ M) ∧ coarsenUnits k' e' k = e ∧
      ∀ i, ∃ y ∈ unitsSpan e', ‖ampApply Ξ (x i - y)‖ < ε := by
  obtain ⟨z, hz, hzV⟩ := exists_mem_notMem_unitsSpan hinf e
  obtain ⟨δ, hδ, hzδ⟩ := hΞ.exists_pos_le_norm_ampApply_sub (unitsSpan e)
    (fun a ha => mem_of_mem_unitsSpan hemem ha) hz hzV
  obtain ⟨j, e', he', hmem', hsum, happ⟩ := href (m + 1) (Fin.cons z x)
    (Fin.cases hz hx) (min ε δ) (lt_min hε hδ)
  have hco := coarsenUnits_eq_of_forall_eq_sum_append hsum
  refine ⟨k + j, e', ?_, he', hmem', hco, fun i => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · exfalso
      have hee : e' = e := (coarsenUnits_self k e').symm.trans hco
      obtain ⟨y, hy, hlt⟩ := happ 0
      rw [hee] at hy
      exact absurd (hzδ y hy) (not_le.mpr (hlt.trans_le (min_le_right _ _)))
    · omega
  · obtain ⟨y, hy, hlt⟩ := happ i.succ
    exact ⟨y, hy, hlt.trans_le (min_le_left _ _)⟩

/-- **Construction of the tower.** In an infinite-dimensional `M` with a trace vector in which
every system of dyadic matrix units can be refined so as to approximate finitely many given
operators in trace norm, there is a dyadic tower whose levels approximate every term of a given
sequence of operators of `M`. -/
theorem exists_isDyadicTower_of_refinement (hinf : ¬ FiniteDimensional ℂ M.toStarSubalgebra)
    (hΞ : M.IsTraceSeq Ξ)
    (href : ∀ (k : ℕ) (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H), IsMatrixUnitsOf e 1 →
      (∀ a b, e a b ∈ M) → ∀ (m : ℕ) (x : Fin m → H →L[ℂ] H), (∀ i, x i ∈ M) →
      ∀ ε : ℝ, 0 < ε →
      ∃ (j : ℕ) (e' : (Fin (k + j) → Bool) → (Fin (k + j) → Bool) → H →L[ℂ] H),
        IsMatrixUnitsOf e' 1 ∧ (∀ a b, e' a b ∈ M) ∧
        (∀ a b, e a b = ∑ c : Fin j → Bool, e' (Fin.append a c) (Fin.append b c)) ∧
        ∀ i, ∃ y ∈ unitsSpan e', ‖ampApply Ξ (x i - y)‖ < ε)
    (d : ℕ → H →L[ℂ] H) (hd : ∀ i, d i ∈ M) :
    ∃ E : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → H →L[ℂ] H, IsDyadicTower M E ∧
      ∀ i, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ y ∈ unitsSpan (E n), ‖ampApply Ξ (d i - y)‖ < ε := by
  classical
  -- the stages: a level and matrix units of `M` of that level
  let S : Type u := Σ k : ℕ, {e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H //
    IsMatrixUnitsOf e 1 ∧ ∀ a b, e a b ∈ M}
  have step : ∀ (n : ℕ) (s : S), ∃ s' : S, s.1 < s'.1 ∧ coarsenUnits s'.1 s'.2.1 s.1 = s.2.1 ∧
      ∀ i : Fin (n + 1), ∃ y ∈ unitsSpan s'.2.1, ‖ampApply Ξ (d i - y)‖ < 1 / ((n : ℝ) + 1) := by
    rintro n ⟨k, e, he, hemem⟩
    obtain ⟨k', e', hlt, he', hmem', hco, happ⟩ :=
      exists_coarsenUnits_eq_of_refinement hinf hΞ hemem (href k e he hemem)
        (fun i : Fin (n + 1) => d i) (fun i => hd i) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨k', e', he', hmem'⟩, hlt, hco, happ⟩
  choose f hf using step
  have h₀ : IsMatrixUnitsOf (fun _ _ : Fin 0 → Bool => (1 : H →L[ℂ] H)) 1 :=
    ⟨fun i j k l => by simp [Subsingleton.elim j k], fun _ _ => star_one _, by simp⟩
  let s₀ : S := ⟨0, fun _ _ => 1, h₀, fun _ _ => one_mem _⟩
  let seq : ℕ → S := fun n => Nat.rec s₀ (fun n s => f n s) n
  have hseq : ∀ n, seq (n + 1) = f n (seq n) := fun n => rfl
  have hlt : ∀ n, (seq n).1 < (seq (n + 1)).1 := fun n => (hf n (seq n)).1
  have hmono : Monotone fun n => (seq n).1 := monotone_nat_of_le_succ fun n => (hlt n).le
  have hlevel : ∀ n, n ≤ (seq n).1 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlt n))
  -- the coarsenings of later stages agree with those of earlier ones
  have hcoh : ∀ n n', n ≤ n' → ∀ m, m ≤ (seq n).1 →
      coarsenUnits (seq n').1 (seq n').2.1 m = coarsenUnits (seq n).1 (seq n).2.1 m := by
    intro n n' hnn'
    induction n', hnn' using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n' hn' ih =>
      intro m hm
      rw [← ih m hm, ← (hf n' (seq n')).2.1]
      exact (coarsenUnits_coarsenUnits (hm.trans (hmono hn')) (hlt n').le _).symm
  refine ⟨fun m => coarsenUnits (seq m).1 (seq m).2.1 m,
    ⟨fun m => ?_, fun m => ?_, fun m a b => ?_⟩, fun i ε hε => ?_⟩
  · exact coarsenUnits_induction (P := fun _ e => ∀ a b, e a b ∈ M)
      (fun _ _ h _ _ => sum_mem fun _ _ => h _ _) (hlevel m) (seq m).2.2.2
  · exact coarsenUnits_induction (P := fun _ e => IsMatrixUnitsOf e 1) (fun _ _ h => h.halfUnits)
      (hlevel m) (seq m).2.2.1
  · have h1 := hcoh m (m + 1) (Nat.le_succ m) m (hlevel m)
    have h2 := coarsenUnits_eq_halfUnits (Nat.lt_of_succ_le (hlevel (m + 1))) (seq (m + 1)).2.1
    exact congrFun (congrFun (h1.symm.trans h2) a) b
  · obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
    obtain ⟨y, hy, hy'⟩ := (hf (max i n₀) (seq (max i n₀))).2.2
      ⟨i, Nat.lt_succ_of_le (le_max_left i n₀)⟩
    refine ⟨(seq (max i n₀ + 1)).1, y, ?_, hy'.trans_le (le_trans ?_ hn₀.le)⟩
    · have hE := hcoh (max i n₀ + 1) _ (hlevel (max i n₀ + 1)) _ le_rfl
      rw [coarsenUnits_self] at hE
      beta_reduce
      rw [hE]
      exact hy
    · have hle : (n₀ : ℝ) ≤ (max i n₀ : ℕ) := by exact_mod_cast le_max_right i n₀
      exact one_div_le_one_div_of_le (by positivity) (by linarith)


variable {E : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → H →L[ℂ] H}

/-- The spans of the levels of a dyadic tower increase. -/
theorem IsDyadicTower.monotone_unitsSpan (hE : IsDyadicTower M E) :
    Monotone fun n => unitsSpan (E n) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h : E n = halfUnits (E (n + 1)) := funext fun a => funext fun b => hE.refine n a b
  rw [h]
  exact unitsSpan_halfUnits_le _

/-- The operators that the levels of a dyadic tower approximate in trace norm form a linear
subspace: approximation passes from a set of operators to its span. -/
theorem IsDyadicTower.exists_near_of_mem_span (hE : IsDyadicTower M E)
    {s : Set (H →L[ℂ] H)}
    (hs : ∀ a ∈ s, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ y ∈ unitsSpan (E n), ‖ampApply Ξ (a - y)‖ < ε)
    {a : H →L[ℂ] H} (ha : a ∈ Submodule.span ℂ s) :
    ∀ ε : ℝ, 0 < ε → ∃ n, ∃ y ∈ unitsSpan (E n), ‖ampApply Ξ (a - y)‖ < ε := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact hs a ha
  | zero => exact fun ε hε => ⟨0, 0, zero_mem _, by rwa [ampApply_sub, sub_self, norm_zero]⟩
  | add a b _ _ iha ihb =>
    intro ε hε
    obtain ⟨n₁, y₁, hy₁, h₁⟩ := iha (ε / 2) (half_pos hε)
    obtain ⟨n₂, y₂, hy₂, h₂⟩ := ihb (ε / 2) (half_pos hε)
    refine ⟨max n₁ n₂, y₁ + y₂, add_mem (hE.monotone_unitsSpan (le_max_left n₁ n₂) hy₁)
      (hE.monotone_unitsSpan (le_max_right n₁ n₂) hy₂), ?_⟩
    have h : a + b - (y₁ + y₂) = (a - y₁) + (b - y₂) := by abel
    rw [h, ampApply_add]
    exact (norm_add_le _ _).trans_lt (by linarith)
  | smul c a _ iha =>
    intro ε hε
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, 0, zero_mem _, by rwa [zero_smul, ampApply_sub, sub_self, norm_zero]⟩
    · obtain ⟨n, y, hy, h⟩ := iha (ε / ‖c‖) (div_pos hε (norm_pos_iff.mpr hc))
      refine ⟨n, c • y, Submodule.smul_mem _ c hy, ?_⟩
      rw [← smul_sub, ampApply_smul, norm_smul]
      calc ‖c‖ * ‖ampApply Ξ (a - y)‖ < ‖c‖ * (ε / ‖c‖) :=
            mul_lt_mul_of_pos_left h (norm_pos_iff.mpr hc)
        _ = ε := mul_div_cancel₀ ε (norm_ne_zero_iff.mpr hc)

/-- The terms of a sequence of finite-dimensional `*`-algebras of operators are spanned by the
terms of a single sequence of operators taken from them. -/
theorem exists_seq_span_of_finiteDimensional (A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H))
    (hfin : ∀ n, FiniteDimensional ℂ (A n)) :
    ∃ d : ℕ → H →L[ℂ] H, (∀ i, ∃ n, d i ∈ A n) ∧
      ∀ n, ∀ a ∈ A n, a ∈ Submodule.span ℂ (Set.range d) := by
  have hfg : ∀ n, ∃ s : Finset (H →L[ℂ] H),
      Submodule.span ℂ (s : Set (H →L[ℂ] H)) = (A n).toSubalgebra.toSubmodule := fun n =>
    Module.Finite.iff_fg.mp (hfin n)
  choose s hs using hfg
  have hcount : (insert 0 (⋃ n, (s n : Set (H →L[ℂ] H)))).Countable :=
    (Set.countable_iUnion fun n => (s n).countable_toSet).insert 0
  obtain ⟨d, hd⟩ := hcount.exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨d, fun i => ?_, fun n a ha => ?_⟩
  · have hi : d i ∈ insert 0 (⋃ n, (s n : Set (H →L[ℂ] H))) := hd ▸ Set.mem_range_self i
    rcases hi with h0 | hi
    · exact ⟨0, h0 ▸ zero_mem _⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
      have hmem : d i ∈ (A n).toSubalgebra.toSubmodule := hs n ▸ Submodule.subset_span hn
      exact ⟨n, hmem⟩
  · have ha' : a ∈ Submodule.span ℂ (s n : Set (H →L[ℂ] H)) := by rw [hs n]; exact ha
    refine Submodule.span_mono ?_ ha'
    rw [← hd]
    exact (Set.subset_iUnion (fun n => (s n : Set (H →L[ℂ] H))) n).trans (Set.subset_insert _ _)

/-- **A dense dyadic tower from refinements.** Let `M` be infinite-dimensional with a trace
vector, approximated in trace norm by a sequence of finite-dimensional `*`-algebras inside it,
and suppose that every system of dyadic matrix units of `M` can be refined so as to approximate
finitely many given operators of `M` in trace norm. Then `M` has a dyadic tower whose levels
approximate every operator of `M` in trace norm. -/
theorem exists_isDyadicTower_dense_of_refinement
    (hinf : ¬ FiniteDimensional ℂ M.toStarSubalgebra) (hΞ : M.IsTraceSeq Ξ)
    (href : ∀ (k : ℕ) (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H), IsMatrixUnitsOf e 1 →
      (∀ a b, e a b ∈ M) → ∀ (m : ℕ) (x : Fin m → H →L[ℂ] H), (∀ i, x i ∈ M) →
      ∀ ε : ℝ, 0 < ε →
      ∃ (j : ℕ) (e' : (Fin (k + j) → Bool) → (Fin (k + j) → Bool) → H →L[ℂ] H),
        IsMatrixUnitsOf e' 1 ∧ (∀ a b, e' a b ∈ M) ∧
        (∀ a b, e a b = ∑ c : Fin j → Bool, e' (Fin.append a c) (Fin.append b c)) ∧
        ∀ i, ∃ y ∈ unitsSpan e', ‖ampApply Ξ (x i - y)‖ < ε)
    (A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (hfin : ∀ n, FiniteDimensional ℂ (A n))
    (hA : ∀ n, ∀ a ∈ A n, a ∈ M)
    (hdense : ∀ x ∈ M, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ a ∈ A n, ‖ampApply Ξ (x - a)‖ < ε) :
    ∃ E : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → H →L[ℂ] H, IsDyadicTower M E ∧
      ∀ x ∈ M, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ y ∈ unitsSpan (E n), ‖ampApply Ξ (x - y)‖ < ε := by
  obtain ⟨d, hd, hspan⟩ := exists_seq_span_of_finiteDimensional A hfin
  obtain ⟨E, hE, hEd⟩ := exists_isDyadicTower_of_refinement hinf hΞ href d fun i => by
    obtain ⟨n, hn⟩ := hd i
    exact hA n _ hn
  refine ⟨E, hE, fun x hx ε hε => ?_⟩
  obtain ⟨n, a, ha, hxa⟩ := hdense x hx (ε / 2) (half_pos hε)
  obtain ⟨n', y, hy, hay⟩ := hE.exists_near_of_mem_span (s := Set.range d)
    (by rintro _ ⟨i, rfl⟩; exact hEd i) (hspan n a ha) (ε / 2) (half_pos hε)
  refine ⟨n', y, hy, ?_⟩
  have h : x - y = (x - a) + (a - y) := by abel
  rw [h, ampApply_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

end VonNeumannAlgebra
