import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldTop
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClass
import Canon.Other.Proofs.Manifold.FundamentalClass

/-!
# The local classes of a fundamental class

At every point `x` of a closed connected manifold a cycle of a fundamental class generates the
cycles of the dimension modulo the chains missing `x`, freely: the map `Hₙ(M) → Hₙ(M, M ∖ x)` is
an isomorphism. The local multiplicity of a generator of `Hₙ(M)` is locally constant, hence
constant, and the local classes divided by it glue to a class of which the generator is that
multiple, so it is one.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]

/-- Near `x` the cycle `z` is `a > 0` times a chain that generates at each point the cycles of the
dimension modulo the chains missing it. -/
private def HasMultiplicity (z : singularChains M (m + 1)) (a : ℤ) (x : M) : Prop :=
  0 < a ∧ ∃ W ∈ 𝓝 x, ∃ γ : singularChains M (m + 1), IsCycleAway W γ ∧
    ∀ y ∈ W, IsNullAway {y} (z - a • γ) ∧
      ∀ w, IsCycleAway {y} w → ∃ k : ℤ, IsNullAway {y} (w - k • γ)

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] in
private theorem isCycleAway_of_cycle {z : singularChains M (m + 1)}
    (hz : z ∈ singularCycles M m) (A : Set M) : IsCycleAway A z := by
  rw [isCycleAway_succ, show singularBoundary M m z = 0 from hz]
  exact zero_mem _

/-- The multiplicity is determined by the point, when the cycle is not null there. -/
private theorem HasMultiplicity.unique {z : singularChains M (m + 1)} {x : M} {a b : ℤ}
    (ha : HasMultiplicity z a x) (hb : HasMultiplicity z b x) (hx : ¬IsNullAway {x} z) :
    a = b := by
  obtain ⟨hapos, W, hW, γ, hγ, hWγ⟩ := ha
  obtain ⟨hbpos, V, hV, δ, hδ, hVδ⟩ := hb
  have hxW := mem_of_mem_nhds hW
  have hxV := mem_of_mem_nhds hV
  obtain ⟨hzγ, hgenγ⟩ := hWγ x hxW
  obtain ⟨hzδ, hgenδ⟩ := hVδ x hxV
  have hγx := hγ.mono (singleton_subset_iff.2 hxW)
  have hδx := hδ.mono (singleton_subset_iff.2 hxV)
  obtain ⟨l, hl⟩ := hgenγ δ hδx
  obtain ⟨l', hl'⟩ := hgenδ γ hγx
  have hγne : ∀ k : ℤ, IsNullAway {x} (k • γ) → k = 0 := fun k hk ↦ by_contra fun hk0 ↦ hx <| by
    have := hzγ.add ((isNullAway_of_zsmul hγx hk0 hk).zsmul a)
    rwa [sub_add_cancel] at this
  have h1 : (1 - l' * l) = 0 := hγne _ (by
    have := hl'.add (hl.zsmul l')
    convert this using 1
    rw [sub_zsmul, one_zsmul, mul_zsmul, zsmul_sub]
    abel)
  have h2 : b * l - a = 0 := hγne _ (by
    have := ((hzγ.sub hzδ).sub (hl.zsmul b))
    convert this using 1
    rw [sub_zsmul, mul_zsmul, zsmul_sub]
    abel)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' (sub_eq_zero.1 h1).symm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · linarith
  · linarith

/-- A cycle of the dimension that is null at no point has a multiplicity near each point. -/
private theorem exists_hasMultiplicity {z : singularChains M (m + 1)}
    (hz : z ∈ singularCycles M m) {x : M} (hx : ¬IsNullAway {x} z) :
    ∃ a, HasMultiplicity z a x := by
  obtain ⟨K, hK, γ, hγ, hgen⟩ := exists_nhds_generator (m := m) x
  obtain ⟨k, hk⟩ := hgen x (mem_of_mem_nhds hK) z (isCycleAway_of_cycle hz _)
  have hW : K ∩ {y | IsNullAway {y} (z - k • γ)} ∈ 𝓝 x :=
    inter_mem hK hk.eventually_singleton
  rcases lt_trichotomy k 0 with h | rfl | h
  · refine ⟨-k, neg_pos.2 h, _, hW, -γ, ?_, fun y hy ↦ ⟨?_, fun w hw ↦ ?_⟩⟩
    · rw [← neg_one_zsmul]; exact (hγ.mono inter_subset_left).zsmul _
    · rw [zsmul_neg, neg_zsmul, neg_neg]; exact hy.2
    · obtain ⟨j, hj⟩ := hgen y hy.1 w hw
      exact ⟨-j, by rwa [zsmul_neg, neg_zsmul, neg_neg]⟩
  · exact absurd (by simpa using hk) hx
  · exact ⟨k, h, _, hW, γ, hγ.mono inter_subset_left, fun y hy ↦ ⟨hy.2, hgen y hy.1⟩⟩

/-- A cycle of a fundamental class is null at no point. -/
private theorem not_isNullAway [CompactSpace M] [PreconnectedSpace M] {z : singularCycles M m}
    (hne : cycleClass M m z ≠ 0) (x : M) : ¬IsNullAway {x} z.1 := fun hx ↦ by
  have hnhds : ∀ x : M, ∃ K ∈ 𝓝 x, ∀ y ∈ K, ∀ y' ∈ K,
      IsNullAway {y} z.1 → IsNullAway {y'} z.1 := fun x ↦
    exists_nhds_isNullAway_iff_of_mem_source (chartAt (EuclideanSpace ℝ (Fin (m + 1))) x)
      (mem_chart_source _ x) z.2
  have hloc : IsLocallyConstant fun y : M ↦ IsNullAway {y} z.1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ by
      obtain ⟨K, hK, h⟩ := hnhds y
      filter_upwards [hK] with y' hy'
      exact propext ⟨h y' hy' y (mem_of_mem_nhds hK), h y (mem_of_mem_nhds hK) y' hy'⟩
  obtain ⟨w, hw⟩ := (isTopExact_univ (M := M) (n := m + 1) (Nat.succ_ne_zero m) (m + 1) z.1 le_rfl
    (isCycleAway_of_cycle z.2 _) fun _ y _ ↦
      (hloc.apply_eq_of_preconnectedSpace x y).mp hx).exists_eq_boundary
  exact hne ((cycleClass_eq_zero_iff z).2 ⟨w, hw⟩)

/-- The local classes of multiplicity `a` glue over a compact manifold. -/
private theorem exists_zsmul_eq [CompactSpace M] {z : singularCycles M m} {a : ℤ}
    (ha : ∀ x, HasMultiplicity z.1 a x) :
    ∃ c : singularCycles M m, cycleClass M m z = a • cycleClass M m c := by
  have hx : ∀ x : M, ∃ K ∈ 𝓝 x, IsCompact K ∧
      K ⊆ (chartAt (EuclideanSpace ℝ (Fin (m + 1))) x).source ∧
      ∃ γ, IsCycleAway K γ ∧ ∀ y ∈ K, IsNullAway {y} (z.1 - a • γ) := fun x ↦ by
    obtain ⟨-, W, hW, γ, hγ, hWγ⟩ := ha x
    obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds
      (inter_mem hW
        ((chartAt (EuclideanSpace ℝ (Fin (m + 1))) x).open_source.mem_nhds (mem_chart_source _ x)))
    exact ⟨K, hK, hKc, hKW.trans inter_subset_right, γ,
      hγ.mono (hKW.trans inter_subset_left), fun y hy ↦ (hWγ y (hKW hy).1).1⟩
  choose K hK hKc hKs γ hγ hKγ using hx
  have hapos : ∀ x : M, 0 < a := fun x ↦ (ha x).1
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun x _ ↦ hK x
  suffices ∀ l : List M, ∃ c, IsCycleAway (⋃ x ∈ l, K x) c ∧
      ∀ y ∈ ⋃ x ∈ l, K x, IsNullAway {y} (z.1 - a • c) by
    obtain ⟨c, hc, hloc⟩ := this t.toList
    have e : (⋃ x ∈ t.toList, K x) = univ := eq_univ_of_forall fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
      exact mem_iUnion₂.2 ⟨x, Finset.mem_toList.2 hx, hxy⟩
    rw [e] at hc hloc
    have hcc : c ∈ singularCycles M m := by
      rw [isCycleAway_succ, compl_univ, chainsWithin_empty, AddSubgroup.mem_bot] at hc
      exact hc
    refine ⟨⟨c, hcc⟩, ?_⟩
    rw [← map_zsmul, ← sub_eq_zero, ← map_sub, cycleClass_eq_zero_iff]
    exact (isTopExact_univ (Nat.succ_ne_zero m) (m + 1) _ le_rfl
      (isCycleAway_of_cycle (z - a • ⟨c, hcc⟩ : singularCycles M m).2 _)
      fun _ y _ ↦ hloc y (mem_univ y)).exists_eq_boundary
  intro l
  induction l with
  | nil => exact ⟨0, by simp [IsCycleAway, zero_mem], by simp⟩
  | cons x l ih =>
    obtain ⟨b, hb, hzb⟩ := ih
    have hl : IsClosed (⋃ y ∈ l, K y) :=
      (List.finite_toSet l).isClosed_biUnion fun y _ ↦ (hKc y).isClosed
    have hexact : IsTopExact (m + 1) (K x ∩ ⋃ y ∈ l, K y) := by
      have := isTopExact_of_subset_source (by rw [finrank_euclideanSpace_fin]; omega)
        (chartAt (EuclideanSpace ℝ (Fin (m + 1))) x) ((hKc x).inter_right hl)
        (inter_subset_left.trans (hKs x))
      rwa [finrank_euclideanSpace_fin] at this
    obtain ⟨c, hc, hca, hcb⟩ := exists_glue_of_isTopExact (t := 0) (hKc x).isClosed hl hexact
      (by rw [sub_zero]; exact isCycleAway_succ.1 (hγ x))
      (by rw [sub_zero]; exact isCycleAway_succ.1 hb)
      fun y hy ↦ isNullAway_of_zsmul (((hγ x).mono (singleton_subset_iff.2 hy.1)).sub
        (hb.mono (singleton_subset_iff.2 hy.2))) (hapos y).ne' (by
          have := (hzb y hy.2).sub (hKγ x y hy.1)
          convert this using 1
          rw [zsmul_sub]
          abel)
    have e : (⋃ y ∈ x :: l, K y) = K x ∪ ⋃ y ∈ l, K y := by
      simp [iUnion_or, iUnion_union_distrib]
    rw [e]
    rw [sub_zero] at hc
    refine ⟨c, isCycleAway_succ.2 hc, fun y hy ↦ ?_⟩
    rcases hy with hy | hy
    · have := (hKγ x y hy).sub ((hca y hy).zsmul a)
      convert this using 1
      rw [zsmul_sub]
      abel
    · have := (hzb y hy).sub ((hcb y hy).zsmul a)
      convert this using 1
      rw [zsmul_sub]
      abel

/-- On a closed connected manifold a cycle of a fundamental class generates, at every point, the
cycles of the dimension modulo the chains missing the point, and no non-zero multiple of it is
null there: `Hₙ(M) → Hₙ(M, M ∖ x)` is an isomorphism. -/
theorem IsFundamentalClass.local_isomorphism [CompactSpace M] [ConnectedSpace M] {z : singularCycles M m}
    (h : IsFundamentalClass (m + 1) M (cycleClass M m z)) (x : M) :
    (∀ w, IsCycleAway {x} w → ∃ k : ℤ, IsNullAway {x} (w - k • z.1)) ∧
      ∀ k : ℤ, IsNullAway {x} (k • z.1) → k = 0 := by
  have hk' : ∀ k : ℤ, (fun k : ℤ => k • cycleClass M m z) k = k • cycleClass M m z := fun _ => rfl
  have hne : cycleClass M m z ≠ 0 := fun h0 ↦
    one_ne_zero (h.bijective.1 (a₁ := 1) (a₂ := 0) (by simp [h0]))
  have hnn := not_isNullAway hne
  choose a ha using fun y ↦ exists_hasMultiplicity z.2 (hnn y)
  have hloc : IsLocallyConstant a := (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ by
    obtain ⟨hpos, W, hW, γ, hγ, hWγ⟩ := ha y
    filter_upwards [eventually_mem_nhds_iff.2 hW] with y' hy'
    exact (ha y').unique ⟨hpos, W, hy', γ, hγ, hWγ⟩ (hnn y')
  have hconst : ∀ y, HasMultiplicity z.1 (a x) y := fun y ↦
    hloc.apply_eq_of_preconnectedSpace y x ▸ ha y
  obtain ⟨c, hc⟩ := exists_zsmul_eq hconst
  obtain ⟨k, hk⟩ := h.bijective.2 (cycleClass M m c)
  have hak : a x * k = 1 := h.bijective.1 (a₁ := a x * k) (a₂ := 1) (by
    simp only [hk', one_zsmul, mul_zsmul] at hk ⊢
    rw [hk, ← hc])
  obtain ⟨hpos, W, hW, γ, hγ, hWγ⟩ := ha x
  obtain ⟨hzγ, hgen⟩ := hWγ x (mem_of_mem_nhds hW)
  have ha1 : a x = 1 := Int.eq_one_of_mul_eq_one_right hpos.le hak
  rw [ha1, one_smul] at hzγ
  refine ⟨fun w hw ↦ ?_, fun j hj ↦ by_contra fun hj0 ↦
    hnn x (isNullAway_of_zsmul (isCycleAway_of_cycle z.2 _) hj0 hj)⟩
  obtain ⟨j, hj⟩ := hgen w hw
  refine ⟨j, ?_⟩
  have := hj.sub (hzγ.zsmul j)
  convert this using 1
  rw [zsmul_sub]
  abel

end Canon

end
