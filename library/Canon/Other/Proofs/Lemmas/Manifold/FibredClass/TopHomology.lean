import Canon.Other.Proofs.Lemmas.Manifold.Chart.Degree
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.OpenCollarExtension
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalBetti
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClass
import Canon.Other.Proofs.Manifold.FundamentalClass
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# Top homology of compact orientable manifolds

On a closed connected orientable manifold the local generators of degree one in the charts of an
oriented atlas glue to a cycle, and every cycle of the dimension is a multiple of it up to a
boundary, so it represents a fundamental class. With the vanishing for a non-empty boundary this
gives the top rational Betti number of a compact connected orientable manifold: one if there is no
boundary and zero otherwise.

## Main results

* `Canon.IsOrientableManifold.exists_isFundamentalClass`
* `Canon.toNat_bettiNumber_rat_top`
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  {𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))))}

/-- In an oriented atlas, a cycle modulo the chains missing a point of degree zero there is null
there. -/
theorem isNullAway_of_atlasDegree_eq_zero (h : ChangesPreserveOrientation 𝒜)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))} (he : φ ∈ 𝒜) {y : M}
    (hy : y ∈ φ.source) {z : singularChains M (m + 1)} (hz : IsCycleAway {y} z)
    (h0 : atlasDegree 𝒜 y z = 0) : IsNullAway {y} z := by
  obtain ⟨K, hK, g, hg, hgen⟩ := exists_nhds_generator (m := m) y
  have hgy := hg.mono (singleton_subset_iff.2 (mem_of_mem_nhds hK))
  obtain ⟨k, hk⟩ := hgen y (mem_of_mem_nhds hK) z hz
  have hone := natAbs_atlasDegree_eq_one h he hy hgy (hgen y (mem_of_mem_nhds hK))
  have h1 := atlasDegree_eq_zero_of_isNullAway h he hy hk
  rw [sub_eq_add_neg, ← neg_zsmul, atlasDegree_add h he hy hz (hgy.zsmul _),
    atlasDegree_zsmul h he hy hgy, h0, zero_add, mul_eq_zero, neg_eq_zero] at h1
  rcases h1 with rfl | h1
  · simpa using hk
  · rw [h1] at hone
    exact absurd hone (by simp)

omit [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] in
/-- The degree is subtractive. -/
theorem atlasDegree_sub (h : ChangesPreserveOrientation 𝒜)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))} (he : φ ∈ 𝒜) {y : M}
    (hy : y ∈ φ.source) {z w : singularChains M (m + 1)} (hz : IsCycleAway {y} z)
    (hw : IsCycleAway {y} w) :
    atlasDegree 𝒜 y (z - w) = atlasDegree 𝒜 y z - atlasDegree 𝒜 y w := by
  rw [sub_eq_add_neg z, ← neg_one_zsmul w, atlasDegree_add h he hy hz (hw.zsmul _),
    atlasDegree_zsmul h he hy hw]
  ring

/-- Near every point one chain has degree one. -/
theorem exists_nhds_atlasDegree_eq_one (h : ChangesPreserveOrientation 𝒜)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))} (he : φ ∈ 𝒜) {x : M}
    (hx : x ∈ φ.source) :
    ∃ A, IsCompact A ∧ A ∈ 𝓝 x ∧ ∃ γ, IsCycleAway A γ ∧ ∀ y ∈ A, atlasDegree 𝒜 y γ = 1 := by
  obtain ⟨K, hK, g, hg, hgen⟩ := exists_nhds_generator (m := m) x
  have hxK := mem_of_mem_nhds hK
  obtain ⟨A, hAc, hA, hAs, hAK, -, hconst⟩ := exists_nhds_atlasDegree_eq h he hx hK
  have hgx := hg.mono (singleton_subset_iff.2 hxK)
  obtain ⟨d, hd⟩ : ∃ d, atlasDegree 𝒜 x g = d := ⟨_, rfl⟩
  have hone := natAbs_atlasDegree_eq_one h he hx hgx (hgen x hxK)
  refine ⟨A, hAc, hA, d • g, (hg.mono hAK).zsmul d, fun y hy ↦ ?_⟩
  rw [atlasDegree_zsmul h he (hAs hy) (hg.mono (singleton_subset_iff.2 (hAK hy))),
    hconst g (hg.mono hAK) y hy x (mem_of_mem_nhds hA), hd]
  rw [hd] at hone
  exact mul_self_eq_one_iff.2 (Int.natAbs_eq_iff.1 hone)

/-- The local generators of degree one glue over a closed manifold. -/
theorem exists_atlasDegree_eq_one [CompactSpace M] (h : ChangesPreserveOrientation 𝒜)
    (hcov : ∀ x, ∃ e ∈ 𝒜, x ∈ e.source) :
    ∃ c : singularCycles M m, ∀ y, atlasDegree 𝒜 y c.1 = 1 := by
  have hn : ∀ x : M, ∃ A, IsCompact A ∧ A ∈ 𝓝 x ∧ ∃ γ, IsCycleAway A γ ∧
      ∀ y ∈ A, atlasDegree 𝒜 y γ = 1 := fun x ↦ by
    obtain ⟨e, he, hx⟩ := hcov x
    exact exists_nhds_atlasDegree_eq_one h he hx
  choose A hAc hA γ hγ hone using hn
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover A fun x _ ↦ hA x
  suffices ∀ l : List M, ∃ c, IsCycleAway (⋃ x ∈ l, A x) c ∧
      ∀ y ∈ ⋃ x ∈ l, A x, atlasDegree 𝒜 y c = 1 by
    obtain ⟨c, hc, hdeg⟩ := this t.toList
    have e : (⋃ x ∈ t.toList, A x) = univ := eq_univ_of_forall fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
      exact mem_iUnion₂.2 ⟨x, Finset.mem_toList.2 hx, hxy⟩
    rw [e] at hc hdeg
    rw [isCycleAway_succ, compl_univ, chainsWithin_empty, AddSubgroup.mem_bot] at hc
    exact ⟨⟨c, hc⟩, fun y ↦ hdeg y (mem_univ y)⟩
  intro l
  induction l with
  | nil => exact ⟨0, by simp [IsCycleAway, zero_mem], by simp⟩
  | cons x l ih =>
    obtain ⟨b, hb, hbdeg⟩ := ih
    have hl : IsClosed (⋃ y ∈ l, A y) :=
      (List.finite_toSet l).isClosed_biUnion fun y _ ↦ (hAc y).isClosed
    have hexact : IsTopExact (m + 1) (A x ∩ ⋃ y ∈ l, A y) :=
      isTopExact_of_isCompact_manifold (Nat.succ_ne_zero m) ((hAc x).inter_right hl)
    obtain ⟨c, hc, hca, hcb⟩ := exists_glue_of_isTopExact (t := 0) (hAc x).isClosed hl hexact
      (by rw [sub_zero]; exact isCycleAway_succ.1 (hγ x))
      (by rw [sub_zero]; exact isCycleAway_succ.1 hb) fun y hy ↦ by
        obtain ⟨e, he, hye⟩ := hcov y
        have h1 := (hγ x).mono (singleton_subset_iff.2 hy.1)
        have h2 := hb.mono (singleton_subset_iff.2 hy.2)
        refine isNullAway_of_atlasDegree_eq_zero h he hye (h1.sub h2) ?_
        rw [atlasDegree_sub h he hye h1 h2, hone x y hy.1, hbdeg y hy.2, sub_self]
    have e : (⋃ y ∈ x :: l, A y) = A x ∪ ⋃ y ∈ l, A y := by
      simp [iUnion_or, iUnion_union_distrib]
    rw [sub_zero] at hc
    rw [e]
    refine ⟨c, isCycleAway_succ.2 hc, fun y hy ↦ ?_⟩
    obtain ⟨φ, he, hye⟩ := hcov y
    have hcy : IsCycleAway {y} c :=
      (isCycleAway_succ.2 hc : IsCycleAway _ c).mono (singleton_subset_iff.2 hy)
    have key : ∀ w, IsCycleAway {y} w → IsNullAway {y} (c - w) →
        atlasDegree 𝒜 y c = atlasDegree 𝒜 y w := fun w hw hnull ↦ sub_eq_zero.1 <| by
      rw [← atlasDegree_sub h he hye hcy hw]
      exact atlasDegree_eq_zero_of_isNullAway h he hye hnull
    rcases hy with hy | hy
    · exact (key _ ((hγ x).mono (singleton_subset_iff.2 hy)) (hca y hy)).trans (hone x y hy)
    · exact (key _ (hb.mono (singleton_subset_iff.2 hy)) (hcb y hy)).trans (hbdeg y hy)

/-- On a closed connected manifold with an oriented atlas the cycle of degree one generates the
homology of the dimension freely. -/
theorem exists_bijective_zsmul [CompactSpace M] [ConnectedSpace M]
    (h : ChangesPreserveOrientation 𝒜) (hcov : ∀ x, ∃ e ∈ 𝒜, x ∈ e.source) :
    ∃ g : singularHomology (m + 1) M, Function.Bijective fun k : ℤ => k • g := by
  obtain ⟨c, hc⟩ := exists_atlasDegree_eq_one h hcov
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨e, he, hx₀⟩ := hcov x₀
  have haway : ∀ (w : singularCycles M m) (A : Set M), IsCycleAway A w.1 := fun w A ↦ by
    rw [isCycleAway_succ, show singularBoundary M m w.1 = 0 from w.2]
    exact zero_mem _
  refine ⟨cycleClass M m c, (injective_iff_map_eq_zero
    (zmultiplesHom _ (cycleClass M m c))).2 fun k hk ↦ ?_, fun a ↦ ?_⟩
  · change k • cycleClass M m c = 0 at hk
    rw [← map_zsmul, cycleClass_eq_zero_iff] at hk
    obtain ⟨a, ha⟩ := hk
    have h0 : atlasDegree 𝒜 x₀ (k • c.1) = 0 :=
      atlasDegree_eq_zero_of_isNullAway h he hx₀ (by
        rw [← AddSubgroupClass.coe_zsmul, ← ha]
        exact isNullAway_boundary a)
    rwa [atlasDegree_zsmul h he hx₀ (haway c _), hc, mul_one] at h0
  · obtain ⟨z, rfl⟩ := cycleClass_surjective (X := M) (n := m) a
    refine ⟨atlasDegree 𝒜 x₀ z.1, (sub_eq_zero.1 ?_).symm⟩
    beta_reduce
    rw [← map_zsmul, ← map_sub, cycleClass_eq_zero_iff]
    set w := z - atlasDegree 𝒜 x₀ z.1 • c
    have hw0 : IsNullAway {x₀} w.1 := by
      refine isNullAway_of_atlasDegree_eq_zero h he hx₀ (haway w _) ?_
      show atlasDegree 𝒜 x₀ (z.1 - atlasDegree 𝒜 x₀ z.1 • c.1) = 0
      rw [atlasDegree_sub h he hx₀ (haway z _) ((haway c _).zsmul _),
        atlasDegree_zsmul h he hx₀ (haway c _), hc, mul_one, sub_self]
    exact (isTopExact_univ (Nat.succ_ne_zero m) (m + 1) w.1 le_rfl (haway w _)
      fun _ y _ ↦ IsNullAway.of_preconnected w.2 hw0 y).exists_eq_boundary

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] in
/-- A closed connected orientable manifold has a fundamental class. -/
theorem IsOrientableManifold.exists_isFundamentalClass [CompactSpace M] [ConnectedSpace M]
    (h : IsOrientableManifold (m + 1) M) (hb : manifoldBoundary (m + 1) M = ∅) :
    ∃ g : singularHomology (m + 1) M, IsFundamentalClass (m + 1) M g := by
  obtain ⟨hM, A, hA, hAA⟩ := h
  have := hM.t2Space
  have hint := manifoldBoundary_eq_empty_iff.1 hb
  have hcov : ∀ x, ∃ e ∈ A, x ∈ e.source := fun x ↦ hA x (hint ▸ mem_univ x)
  choose c hc hxc using hcov
  let : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M :=
    { atlas := range c, chartAt := c, mem_chart_source := hxc, chart_mem_atlas := mem_range_self }
  obtain ⟨g, hg⟩ := exists_bijective_zsmul (𝒜 := A) hAA fun x ↦ ⟨c x, hc x, hxc x⟩
  exact ⟨g, IsClosedTopologicalManifold.isFundamentalClass
    ⟨inferInstance, hM.t2Space, hM.secondCountable, hint⟩ hg⟩

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] in
open Classical in
/-- The top rational Betti number of a compact connected orientable manifold is one without
boundary and zero with it. -/
theorem toNat_bettiNumber_rat_top [CompactSpace M] [ConnectedSpace M]
    (h : IsOrientableManifold (m + 1) M) :
    (bettiNumber ℚ (m + 1) M).toNat = if manifoldBoundary (m + 1) M = ∅ then 1 else 0 := by
  rw [toNat_bettiNumber_rat]
  split_ifs with hb
  · obtain ⟨g, hg'⟩ := h.exists_isFundamentalClass hb
    have hg := hg'.bijective
    exact ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ g)
      (by convert hg using 1; ext k; exact int_smul_eq_zsmul _ k g)).finrank_eq.symm).trans
      (Module.finrank_self ℤ)
  · have := subsingleton_singularHomology_of_manifoldBoundary_nonempty (i := m) h.1
      (nonempty_iff_ne_empty.2 hb) le_rfl
    exact Module.finrank_zero_of_subsingleton

end Canon

end
