import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.Bicommutant
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Weak operator closures of unions of finite-dimensional spaces of operators

Lemmas on the closure, in the weak operator topology, of the union of a sequence of
finite-dimensional spaces (or `*`-algebras) of bounded operators on a complex Hilbert space `H`.

## Main statements

* `WeakClosure.closure_image_iUnion`: for an increasing sequence of unital `*`-subalgebras the
  weak operator closure of the union is its bicommutant.
* `WeakClosure.isSeparable_apply_closure`: the vectors `x ξ`, for `x` in the weak operator closure
  of a union of countably many finite-dimensional spaces of operators, form a separable set.
* `WeakClosure.exists_chain_closure_eq_univ`: on a separable Hilbert space the identity and the
  rank-one operators built from a dense sequence span an increasing sequence of
  finite-dimensional `*`-algebras whose union is weakly dense in all bounded operators.
* `WeakClosure.isSeparable_closure_iUnion`: the norm closure of a countable union of
  finite-dimensional subspaces is separable.
-/

open scoped InnerProductSpace

namespace WeakClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Increasing sequences of `*`-subalgebras -/

/-- The union of an increasing sequence of `*`-subalgebras, as a `*`-subalgebra. -/
def chainUnion (A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (hA : Monotone A) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := ⋃ n, (A n : Set (H →L[ℂ] H))
  mul_mem' := by
    intro a b ha hb
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr
      ⟨max m n, mul_mem (hA (le_max_left m n) hm) (hA (le_max_right m n) hn)⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr
      ⟨max m n, add_mem (hA (le_max_left m n) hm) (hA (le_max_right m n) hn)⟩
  algebraMap_mem' := fun c => Set.mem_iUnion.mpr ⟨0, (A 0).algebraMap_mem c⟩
  star_mem' := by
    intro a ha
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨m, star_mem hm⟩

/-- The underlying set of `chainUnion A hA` is the union of the `A n`. -/
theorem coe_chainUnion (A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (hA : Monotone A) :
    (chainUnion A hA : Set (H →L[ℂ] H)) = ⋃ n, (A n : Set (H →L[ℂ] H)) := rfl

/-- The weak operator closure of the union of an increasing sequence of unital `*`-subalgebras
is the bicommutant of the union. -/
theorem closure_image_iUnion (A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (hA : Monotone A) :
    closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n : Set (H →L[ℂ] H)) :
        Set (H →WOT[ℂ] H)) =
      ContinuousLinearMapWOT.ofCLM ''
        Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) := by
  rw [← coe_chainUnion A hA]
  exact (Bicommutant.image_ofCLM_centralizer_centralizer (chainUnion A hA)).symm

/-! ### Separability -/

omit [CompleteSpace H] in
/-- For a finite-dimensional space `F` of operators, the vectors `a ξ` with `a ∈ F` form a
separable set. -/
theorem isSeparable_apply (F : Submodule ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ F] (ξ : H) :
    TopologicalSpace.IsSeparable {y : H | ∃ a ∈ F, a ξ = y} := by
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  have hcont : Continuous (fun a : F => (a : H →L[ℂ] H) ξ) :=
    (ContinuousLinearMap.apply ℂ H ξ).continuous.comp continuous_subtype_val
  refine (TopologicalSpace.isSeparable_range hcont).mono ?_
  rintro y ⟨a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

/-- If every `A n` is a finite-dimensional space of operators, the vectors `x ξ`, for `x` in the
weak operator closure of the union of the `A n`, form a separable subset of `H`. -/
theorem isSeparable_apply_closure (A : ℕ → Submodule ℂ (H →L[ℂ] H))
    (hfin : ∀ n, FiniteDimensional ℂ (A n)) (ξ : H) :
    TopologicalSpace.IsSeparable {y : H | ∃ x : H →L[ℂ] H, ContinuousLinearMapWOT.ofCLM x ∈
      closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n : Set (H →L[ℂ] H)) :
        Set (H →WOT[ℂ] H)) ∧ x ξ = y} := by
  set S : Set H := ⋃ n, {y : H | ∃ a ∈ A n, a ξ = y} with hS
  have hSsep : TopologicalSpace.IsSeparable S :=
    TopologicalSpace.IsSeparable.iUnion fun n => isSeparable_apply (A n) ξ
  set K : Submodule ℂ H := (Submodule.span ℂ S).topologicalClosure with hK
  have hKsep : TopologicalSpace.IsSeparable (K : Set H) := by
    rw [hK, Submodule.topologicalClosure_coe]
    exact hSsep.span.closure
  refine hKsep.mono ?_
  rintro y ⟨x, hx, rfl⟩
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [SetLike.mem_coe, ← K.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro η hη
  have hclosed : IsClosed {T : H →WOT[ℂ] H | ⟪η, T ξ⟫_ℂ = 0} :=
    isClosed_eq ((ContinuousLinearMapWOT.continuous_iff.mp continuous_id) ξ η) continuous_const
  have hsub : (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n : Set (H →L[ℂ] H)) :
      Set (H →WOT[ℂ] H)) ⊆ {T : H →WOT[ℂ] H | ⟪η, T ξ⟫_ℂ = 0} := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    have haξ : a ξ ∈ K :=
      Submodule.le_topologicalClosure _
        (Submodule.subset_span (Set.mem_iUnion.mpr ⟨n, a, hn, rfl⟩))
    have h := (Submodule.mem_orthogonal K η).mp hη _ haξ
    change ⟪η, a ξ⟫_ℂ = 0
    rw [← inner_conj_symm, h, map_zero]
  exact closure_minimal hsub hclosed hx

omit [CompleteSpace H] in
/-- Bounded operators act transitively on nonzero vectors: some operator sends a given nonzero
vector `ξ` to a given vector `y`. -/
theorem exists_apply_eq {ξ : H} (hξ : ξ ≠ 0) (y : H) : ∃ x : H →L[ℂ] H, x ξ = y := by
  refine ⟨((⟪ξ, ξ⟫_ℂ)⁻¹ : ℂ) • (innerSL ℂ ξ).smulRight y, ?_⟩
  have h : ⟪ξ, ξ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hξ
  change (⟪ξ, ξ⟫_ℂ)⁻¹ • (⟪ξ, ξ⟫_ℂ • y) = y
  rw [smul_smul, inv_mul_cancel₀ h, one_smul]

/-! ### Finite-dimensional spaces of operators -/

/-- The norm closure of the union of countably many finite-dimensional subspaces of a normed
space is separable. -/
theorem isSeparable_closure_iUnion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ℕ → Submodule ℂ E) (hfin : ∀ n, FiniteDimensional ℂ (A n)) :
    TopologicalSpace.IsSeparable (closure (⋃ n, (A n : Set E))) := by
  refine (TopologicalSpace.IsSeparable.iUnion fun n => ?_).closure
  have : ProperSpace (A n) := FiniteDimensional.proper ℂ (A n)
  have h := TopologicalSpace.isSeparable_range (continuous_subtype_val (p := fun x => x ∈ A n))
  rwa [Subtype.range_coe_subtype] at h

/-! ### Rank-one operators on a separable space -/

/-- The linear span of a set `S` of operators, as a `*`-subalgebra, when the span contains the
identity and the products and adjoints of elements of `S`. -/
def spanStarSubalgebra (S : Set (H →L[ℂ] H)) (hone : (1 : H →L[ℂ] H) ∈ Submodule.span ℂ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ Submodule.span ℂ S)
    (hstar : ∀ a ∈ S, star a ∈ Submodule.span ℂ S) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Submodule.span ℂ S
  mul_mem' := by
    intro a b ha hb
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hmul a ha b hb
  one_mem' := hone
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c hone
  star_mem' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact hstar x hx
    | zero =>
      rw [star_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [star_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [star_smul]
      exact Submodule.smul_mem _ _ hx

/-- The identity together with the rank-one operators `|x i⟩⟨x j|` for `i, j < n`. -/
def rankOneSet (x : ℕ → H) (n : ℕ) : Set (H →L[ℂ] H) :=
  insert 1 ((fun p : ℕ × ℕ => InnerProductSpace.rankOne ℂ (x p.1) (x p.2)) ''
    (Set.Iio n ×ˢ Set.Iio n))

omit [CompleteSpace H] in
/-- The set `rankOneSet x n` is finite. -/
theorem finite_rankOneSet (x : ℕ → H) (n : ℕ) : (rankOneSet x n).Finite :=
  (((Set.finite_Iio n).prod (Set.finite_Iio n)).image _).insert 1

omit [CompleteSpace H] in
/-- The sets `rankOneSet x n` increase with `n`. -/
theorem rankOneSet_mono (x : ℕ → H) {m n : ℕ} (h : m ≤ n) : rankOneSet x m ⊆ rankOneSet x n := by
  refine Set.insert_subset_insert (Set.image_mono ?_)
  rintro p ⟨h1, h2⟩
  exact ⟨lt_of_lt_of_le h1 h, lt_of_lt_of_le h2 h⟩

/-- The span of the identity and the rank-one operators `|x i⟩⟨x j|`, `i, j < n`: a
finite-dimensional unital `*`-algebra of operators. -/
noncomputable def rankOneAlg (x : ℕ → H) (n : ℕ) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  spanStarSubalgebra (rankOneSet x n) (Submodule.subset_span (Set.mem_insert _ _))
    (by
      rintro a (rfl | ⟨p, hp, rfl⟩) b hb
      · rw [one_mul]
        exact Submodule.subset_span hb
      · rcases hb with rfl | ⟨q, hq, rfl⟩
        · rw [mul_one]
          exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
        · change InnerProductSpace.rankOne ℂ (x p.1) (x p.2) ∘L
            InnerProductSpace.rankOne ℂ (x q.1) (x q.2) ∈ _
          rw [InnerProductSpace.rankOne_comp_rankOne]
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ ⟨(p.1, q.2), ⟨hp.1, hq.2⟩, rfl⟩)))
    (by
      rintro a (rfl | ⟨p, hp, rfl⟩)
      · rw [star_one]
        exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(p.2, p.1), ⟨hp.2, hp.1⟩, rfl⟩))

/-- The algebras `rankOneAlg x n` increase with `n`. -/
theorem rankOneAlg_mono (x : ℕ → H) : Monotone (rankOneAlg x) :=
  fun _ _ h _ ha => Submodule.span_mono (rankOneSet_mono x h) ha

/-- Each algebra `rankOneAlg x n` is finite-dimensional. -/
theorem finiteDimensional_rankOneAlg (x : ℕ → H) (n : ℕ) :
    FiniteDimensional ℂ (rankOneAlg x n) :=
  FiniteDimensional.span_of_finite ℂ (finite_rankOneSet x n)

/-- The rank-one operator `|x i⟩⟨x j|` lies in `rankOneAlg x n` for `i, j < n`. -/
theorem rankOne_mem_rankOneAlg (x : ℕ → H) {i j n : ℕ} (hi : i < n) (hj : j < n) :
    InnerProductSpace.rankOne ℂ (x i) (x j) ∈ rankOneAlg x n :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), ⟨hi, hj⟩, rfl⟩)

/-- If the sequence `x` is dense in `H`, only the scalar operators commute with all the algebras
`rankOneAlg x n`. -/
theorem exists_eq_smul_one_of_mem_centralizer (x : ℕ → H) (hx : DenseRange x) {y : H →L[ℂ] H}
    (hy : y ∈ Set.centralizer (⋃ n, (rankOneAlg x n : Set (H →L[ℂ] H)))) :
    ∃ c : ℂ, y = c • (1 : H →L[ℂ] H) := by
  refine VonNeumannAlgebra.exists_eq_smul_one_of_commute_rankOne y ?_
  have h0 : ∀ i j : ℕ, InnerProductSpace.rankOne ℂ (x i) (x j) * y =
      y * InnerProductSpace.rankOne ℂ (x i) (x j) := by
    intro i j
    refine hy _ (Set.mem_iUnion.mpr ⟨max i j + 1, ?_⟩)
    exact rankOne_mem_rankOneAlg x (Nat.lt_succ_of_le (le_max_left _ _))
      (Nat.lt_succ_of_le (le_max_right _ _))
  have h1 : ∀ (u : H) (j : ℕ), InnerProductSpace.rankOne ℂ u (x j) * y =
      y * InnerProductSpace.rankOne ℂ u (x j) := by
    intro u j
    have hc : Continuous fun u : H => InnerProductSpace.rankOne ℂ u (x j) :=
      (continuous_eval_const (x j)).comp
        (InnerProductSpace.rankOne ℂ (E := H) (F := H)).continuous
    have hclosed : IsClosed {u : H | InnerProductSpace.rankOne ℂ u (x j) * y =
        y * InnerProductSpace.rankOne ℂ u (x j)} :=
      isClosed_eq (hc.mul continuous_const) (continuous_const.mul hc)
    have hsub : Set.range x ⊆ {u : H | InnerProductSpace.rankOne ℂ u (x j) * y =
        y * InnerProductSpace.rankOne ℂ u (x j)} := by
      rintro _ ⟨i, rfl⟩
      exact h0 i j
    have huniv := hclosed.closure_subset_iff.mpr hsub
    rw [hx.closure_eq] at huniv
    exact huniv (Set.mem_univ u)
  intro u v
  have hc : Continuous fun v : H => InnerProductSpace.rankOne ℂ u v :=
    (InnerProductSpace.rankOne ℂ (E := H) (F := H) u).continuous
  have hclosed : IsClosed {v : H | InnerProductSpace.rankOne ℂ u v * y =
      y * InnerProductSpace.rankOne ℂ u v} :=
    isClosed_eq (hc.mul continuous_const) (continuous_const.mul hc)
  have hsub : Set.range x ⊆ {v : H | InnerProductSpace.rankOne ℂ u v * y =
      y * InnerProductSpace.rankOne ℂ u v} := by
    rintro _ ⟨j, rfl⟩
    exact h1 u j
  have huniv := hclosed.closure_subset_iff.mpr hsub
  rw [hx.closure_eq] at huniv
  exact huniv (Set.mem_univ v)

/-- On a separable Hilbert space there is an increasing sequence of finite-dimensional
`*`-algebras of operators whose union is dense in all bounded operators for the weak operator
topology. -/
theorem exists_chain_closure_eq_univ [TopologicalSpace.SeparableSpace H] :
    ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧ (∀ n, FiniteDimensional ℂ (A n)) ∧
      closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n : Set (H →L[ℂ] H)) :
        Set (H →WOT[ℂ] H)) = Set.univ := by
  refine ⟨rankOneAlg (TopologicalSpace.denseSeq H), rankOneAlg_mono _,
    finiteDimensional_rankOneAlg _, ?_⟩
  rw [closure_image_iUnion _ (rankOneAlg_mono _)]
  refine Set.eq_univ_of_forall fun T => ⟨T.toCLM, ?_, rfl⟩
  intro y hy
  obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_mem_centralizer _
    (TopologicalSpace.denseRange_denseSeq H) hy
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

end WeakClosure
