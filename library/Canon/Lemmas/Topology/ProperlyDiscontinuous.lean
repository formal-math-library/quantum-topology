/-
Properly discontinuous actions on proper metric spaces.
-/
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Properly discontinuous actions on metric spaces

For a group acting on a metric space, the classical definition of a properly discontinuous
action asks that for every closed ball only finitely many elements of the group move the ball to
a set meeting it. This file shows that such an action is properly discontinuous in the sense of
Mathlib and that the group is countable, and that a proper metric space with a compact quotient
by a finite group acting by homeomorphisms is compact. Conversely, if every point has a
neighbourhood that only the identity moves to a set meeting it and the orbit space is Hausdorff,
then every compact set, and so every closed ball of a proper metric space, meets only finitely
many of its translates.
-/

open Metric Set

variable {G E : Type*} [Group G] [PseudoMetricSpace E] [MulAction G E]

/-- If for every closed ball only finitely many elements of a group move the ball to a set
meeting it, then the action is properly discontinuous in the sense of Mathlib. -/
theorem properlyDiscontinuousSMul_of_finite_closedBall
    (h : ∀ (c : E) (r : ℝ),
      {g : G | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) :
    ProperlyDiscontinuousSMul G E := by
  refine ⟨fun {K L} hK hL => ?_⟩
  rcases isEmpty_or_nonempty E with hE | ⟨⟨c⟩⟩
  · refine Set.Finite.subset Set.finite_empty fun g hg => ?_
    obtain ⟨x, -⟩ := hg
    exact isEmptyElim x
  obtain ⟨r, hr⟩ := (hK.union hL).isBounded.subset_closedBall c
  refine (h c r).subset fun g hg => ?_
  obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := hg
  exact ⟨g • y, ⟨y, hr (Or.inl hy), rfl⟩, hr (Or.inr hx)⟩

/-- If a group acts on a nonempty metric space in such a way that for every closed ball only
finitely many elements of the group move the ball to a set meeting it, then the group is
countable. -/
theorem countable_of_finite_closedBall [Nonempty E]
    (h : ∀ (c : E) (r : ℝ),
      {g : G | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) :
    Countable G := by
  obtain ⟨c⟩ := ‹Nonempty E›
  have hsub : (univ : Set G) ⊆
      ⋃ n : ℕ, {g : G | ((fun p => g • p) '' closedBall c n ∩ closedBall c n).Nonempty} := by
    intro g _
    obtain ⟨n, hn⟩ := exists_nat_ge (dist (g • c) c)
    exact mem_iUnion.2 ⟨n, g • c, ⟨c, mem_closedBall_self (Nat.cast_nonneg n), rfl⟩, hn⟩
  exact countable_univ_iff.1 ((countable_iUnion fun n : ℕ => (h c n).countable).mono hsub)

/-- If the quotient of a proper metric space by a finite group acting by homeomorphisms is
compact, then the space is compact. -/
theorem compactSpace_of_finite_of_compactSpace_quotient [ProperSpace E] [ContinuousConstSMul G E]
    [Finite G] [CompactSpace (MulAction.orbitRel.Quotient G E)] : CompactSpace E := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨c⟩⟩
  · exact ⟨by rw [Set.univ_eq_empty_iff.2 hE]; exact isCompact_empty⟩
  set π : E → MulAction.orbitRel.Quotient G E := Quotient.mk _ with hπ
  have hopen : ∀ n : ℕ, IsOpen (π '' ball c n) := fun n => isOpenMap_quotient_mk'_mul _ isOpen_ball
  have hcover : (univ : Set (MulAction.orbitRel.Quotient G E)) ⊆ ⋃ n : ℕ, π '' ball c n := by
    intro x _
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨n, hn⟩ := exists_nat_gt (dist p c)
    exact mem_iUnion.2 ⟨n, p, hn, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  obtain ⟨N, hN⟩ := t.exists_le
  have hall : ∀ p : E, p ∈ ⋃ g : G, (fun q => g • q) '' closedBall c N := by
    intro p
    obtain ⟨n, hn, q, hq, hqp⟩ := mem_iUnion₂.1 (ht (mem_univ (π p)))
    obtain ⟨g, hg⟩ := Quotient.exact hqp
    refine mem_iUnion.2 ⟨g⁻¹, q, ?_, ?_⟩
    · exact ball_subset_closedBall (ball_subset_ball (Nat.cast_le.2 (hN n hn)) hq)
    · change g⁻¹ • q = p
      rw [← hg, inv_smul_smul]
  have hcompact : IsCompact (⋃ g : G, (fun q => g • q) '' closedBall c N) :=
    isCompact_iUnion fun g => (isCompact_closedBall c N).image (continuous_const_smul g)
  rw [eq_univ_of_forall hall] at hcompact
  exact ⟨hcompact⟩

/-- Let a group act by homeomorphisms on a topological space in such a way that every point has a
neighbourhood that only the identity moves to a set meeting it, and suppose that the orbit space
is Hausdorff. Then for every compact set only finitely many elements of the group move the set to
a set meeting it. -/
theorem finite_setOf_image_inter_nonempty_of_isCompact {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [T2Space (MulAction.orbitRel.Quotient G X)]
    (hw : ∀ x : X, ∃ U ∈ nhds x, ∀ g : G, ((fun p => g • p) '' U ∩ U).Nonempty → g = 1)
    {K : Set X} (hK : IsCompact K) :
    {g : G | ((fun p => g • p) '' K ∩ K).Nonempty}.Finite := by
  set π : X → MulAction.orbitRel.Quotient G X := Quotient.mk _ with hπ
  have hπc : Continuous π := continuous_quotient_mk'
  have hπg : ∀ (g : G) (x : X), π (g • x) = π x := fun g x => Quotient.sound ⟨g, rfl⟩
  have key : ∀ q : X × X, ∃ W ∈ nhds q, {g : G | ∃ x, (x, g • x) ∈ W}.Finite := by
    rintro ⟨x, y⟩
    by_cases hxy : π x = π y
    · obtain ⟨h, rfl⟩ := Quotient.exact hxy.symm
      obtain ⟨U, hU, hUw⟩ := hw x
      refine ⟨U ×ˢ ((fun p => h • p) '' U),
        prod_mem_nhds hU ((isOpenMap_smul h).image_mem_nhds hU), ?_⟩
      refine (Set.finite_singleton h).subset ?_
      rintro g ⟨z, hz, u, hu, hgz⟩
      have h1 : h⁻¹ * g = 1 := by
        refine hUw (h⁻¹ * g) ⟨u, ⟨z, hz, ?_⟩, hu⟩
        have hgz' : h • u = g • z := hgz
        show (h⁻¹ * g) • z = u
        rw [mul_smul, ← hgz', inv_smul_smul]
      exact (inv_mul_eq_one.1 h1).symm
    · obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hxy
      refine ⟨(π ⁻¹' A) ×ˢ (π ⁻¹' B),
        prod_mem_nhds ((hA.preimage hπc).mem_nhds hxA) ((hB.preimage hπc).mem_nhds hyB), ?_⟩
      refine Set.finite_empty.subset ?_
      rintro g ⟨z, hzA, hzB⟩
      have hzB' : π z ∈ B := by
        have : π (g • z) ∈ B := hzB
        rwa [hπg] at this
      exact Set.disjoint_left.1 hAB hzA hzB'
  choose W hW hfin using key
  obtain ⟨t, -, htK⟩ := (hK.prod hK).elim_nhds_subcover W fun q _ => hW q
  refine (t.finite_toSet.biUnion fun q _ => hfin q).subset ?_
  rintro g ⟨_, ⟨x, hx, rfl⟩, hgx⟩
  obtain ⟨q, hq, hmem⟩ := Set.mem_iUnion₂.1 (htK (Set.mk_mem_prod hx hgx))
  exact Set.mem_iUnion₂.2 ⟨q, hq, x, hmem⟩

/-- Let a group act by homeomorphisms on a proper metric space in such a way that every point has
a neighbourhood that only the identity moves to a set meeting it, and suppose that the orbit space
is Hausdorff. Then for every closed ball only finitely many elements of the group move the ball to
a set meeting it. -/
theorem finite_closedBall_of_forall_exists_nhds_of_t2Space [ProperSpace E]
    [ContinuousConstSMul G E] [T2Space (MulAction.orbitRel.Quotient G E)]
    (hw : ∀ e : E, ∃ U ∈ nhds e, ∀ g : G, ((fun p => g • p) '' U ∩ U).Nonempty → g = 1) (c : E)
    (r : ℝ) : {g : G | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite :=
  finite_setOf_image_inter_nonempty_of_isCompact hw (isCompact_closedBall c r)
