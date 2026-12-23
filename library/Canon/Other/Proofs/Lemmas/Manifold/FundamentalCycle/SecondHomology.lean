import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Nonzero
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Propagation
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator

/-!
# Second homology of oriented three-manifolds without first homology

Every two-cycle of a closed oriented 3-manifold bounds near each point, and two local choices of a
bounding chain differ by a multiple of the positive local generator. Where first homology
vanishes the multiples are the differences of one function, so the choices can be made to agree
and glue to a chain bounding the cycle.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology

namespace Canon

variable {M : Type} [TopologicalSpace M]

/-- The chains that are null away from a point. -/
def nullAwaySubgroup (n : ℕ) (y : M) : AddSubgroup (singularChains M n) where
  carrier := {z | IsNullAway {y} z}
  zero_mem' := isNullAway_of_mem (zero_mem _)
  add_mem' := IsNullAway.add
  neg_mem' := IsNullAway.neg

/-- The class of a chain modulo the chains that are null away from a point. -/
def classAway {n : ℕ} (y : M) :
    singularChains M n →+ singularChains M n ⧸ nullAwaySubgroup n y :=
  QuotientAddGroup.mk' _

theorem classAway_eq {n : ℕ} {y : M} {a b : singularChains M n} :
    classAway y a = classAway y b ↔ IsNullAway {y} (a - b) :=
  QuotientAddGroup.eq_iff_sub_mem

theorem classAway_eq_zero {n : ℕ} {y : M} {a : singularChains M n} :
    classAway y a = 0 ↔ IsNullAway {y} a :=
  QuotientAddGroup.eq_zero_iff a

/-- `g` generates the three-cycles modulo the chains missing `y`, and `ω` is a positive multiple
of it there. -/
def IsPositiveGenerator (ω g : singularChains M 3) (y : M) : Prop :=
  IsCycleAway {y} g ∧ (∀ c, IsCycleAway {y} c → ∃ k : ℤ, classAway y c = k • classAway y g) ∧
    ∃ k : ℤ, 0 < k ∧ classAway y ω = k • classAway y g

namespace IsPositiveGenerator

variable {ω g g' : singularChains M 3} {y : M}

theorem eq_zero_of_zsmul (h : IsPositiveGenerator ω g y)
    (hω : ∀ k : ℤ, k • classAway y ω = 0 → k = 0) {j : ℤ} (hj : j • classAway y g = 0) :
    j = 0 := by
  obtain ⟨-, -, k, -, hk⟩ := h
  refine hω j ?_
  rw [hk, smul_comm, hj, smul_zero]

/-- Positive generators at a point agree there. -/
theorem classAway_eq (h : IsPositiveGenerator ω g y) (h' : IsPositiveGenerator ω g' y)
    (hω : ∀ k : ℤ, k • classAway y ω = 0 → k = 0) : classAway y g = classAway y g' := by
  obtain ⟨p, hp⟩ := h.2.1 g' h'.1
  obtain ⟨q, hq⟩ := h'.2.1 g h.1
  obtain ⟨k, hk, hkω⟩ := h.2.2
  obtain ⟨k', hk', hk'ω⟩ := h'.2.2
  have hqp : q * p = 1 := by
    have : (q * p - 1) • classAway y g = 0 := by
      rw [sub_smul, mul_smul, ← hp, ← hq, one_smul, sub_self]
    exact sub_eq_zero.1 (h.eq_zero_of_zsmul hω this)
  have hkp : k = k' * p := by
    have : (k - k' * p) • classAway y g = 0 := by
      rw [sub_smul, mul_smul, ← hp, ← hkω, ← hk'ω, sub_self]
    exact sub_eq_zero.1 (h.eq_zero_of_zsmul hω this)
  have hp1 : p = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hqp with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact h1
    · subst h1; omega
  rw [hp, hp1, one_smul]

end IsPositiveGenerator

variable [T2Space M] [CompactSpace M] [PathConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

omit [PathConnectedSpace M] in
/-- A closed oriented 3-manifold has a cycle whose local classes are of infinite order, and near
every point a generator positive on it. -/
theorem exists_positiveGenerators (o : ManifoldOrientation (𝓡 3) M) :
    ∃ ω : singularChains M 3, (∀ (y : M) (k : ℤ), k • classAway y ω = 0 → k = 0) ∧
      ∀ x : M, ∃ K ∈ 𝓝 x, ∃ g, IsCycleAway K g ∧ ∀ y ∈ K, IsPositiveGenerator ω g y := by
  obtain ⟨ω, hω⟩ := exists_isFundamentalCycle (m := 2) o
  have hfree : ∀ (y : M) (k : ℤ), k • classAway y ω = 0 → k = 0 := fun y k hk ↦ by
    by_contra hk0
    obtain ⟨σ, s, hσ, hs⟩ := hω.hasLocalOrientationClass (m := 2) y
    have hs0 : s ≠ 0 := by
      obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hσ <;> decide
    refine hσ.not_isNullAway_zsmul (mul_ne_zero hk0 hs0) (classAway_eq_zero.1 ?_)
    rw [mul_smul, map_zsmul, ← classAway_eq.2 hs, hk]
  refine ⟨ω, hfree, fun x ↦ ?_⟩
  obtain ⟨K, hK, g, hg, hgen⟩ := exists_nhds_generator (m := 2) x
  have hωc : ∀ y : M, IsCycleAway {y} ω := fun y ↦ by
    rw [IsCycleAway, show (singularChainComplex M).d (2 + 1) (2 + 1 - 1) ω = 0 from
      hω.isSingularCycle]
    exact zero_mem _
  obtain ⟨k, hk⟩ := hgen x (mem_of_mem_nhds hK) ω (hωc x)
  have hk0 : k ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, sub_zero] at hk
    exact one_ne_zero (hfree x 1 (by rw [one_smul]; exact classAway_eq_zero.2 hk))
  obtain ⟨s, hs, hsk⟩ : ∃ s : ℤ, s * s = 1 ∧ 0 < s * k := by
    rcases hk0.lt_or_gt with h | h
    · exact ⟨-1, rfl, by omega⟩
    · exact ⟨1, rfl, by omega⟩
  refine ⟨K ∩ {y | IsNullAway {y} (ω - k • g)}, inter_mem hK hk.eventually_singleton, s • g,
    (hg.mono inter_subset_left).zsmul s, fun y ⟨hy, hyk⟩ ↦
      ⟨(hg.mono (singleton_subset_iff.2 hy)).zsmul s, fun c hc ↦ ?_, s * k, hsk,
      ?_⟩⟩
  · obtain ⟨j, hj⟩ := hgen y hy c hc
    refine ⟨j * s, ?_⟩
    rw [map_zsmul, smul_smul, mul_assoc, hs, mul_one, ← map_zsmul, classAway_eq]
    exact hj
  · rw [map_zsmul, smul_smul, mul_right_comm, hs, one_mul, ← map_zsmul, classAway_eq]
    exact hyk

/-- A one-cycle of a space without first homology bounds. -/
theorem exists_boundary_eq_of_subsingleton_firstHomology {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) [Subsingleton (AbelianizedFundamentalGroup X x)] {z :
      singularChains X 1}
    (hz : singularBoundary X 0 z = 0) : ∃ w, singularBoundary X 1 w = z := by
  have : Subsingleton (singularHomology 1 X) :=
    (Hurewicz.hurewiczIso x).toLinearEquiv.symm.injective.subsingleton
  exact (cycleClass_eq_zero_iff ⟨z, hz⟩).1 (Subsingleton.elim _ _)

/-- A two-cycle of a closed oriented 3-manifold without first homology bounds. -/
theorem exists_boundary_eq_of_oriented (o : ManifoldOrientation (𝓡 3) M)
    (hH : ∀ x : M, Subsingleton (AbelianizedFundamentalGroup M x)) {z : singularChains M 2}
    (hz : singularBoundary M 1 z = 0) : ∃ a, singularBoundary M 2 a = z := by
  classical
  obtain ⟨ω, hfree, hpos⟩ := exists_positiveGenerators o
  -- chart balls on which the cycle bounds and which carry a positive generator
  have hloc : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ IsPathConnected V ∧
      V ⊆ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source ∧ ∃ a g,
        IsCycleAway V g ∧ (∀ y ∈ V, IsPositiveGenerator ω g y) ∧
          singularBoundary M 2 a - z ∈ chainsWithin Vᶜ 2 := by
    intro x
    obtain ⟨K, hK, g, hgc, hg⟩ := hpos x
    obtain ⟨a, ha⟩ := isNullAway_singleton_of_manifold (m := 2) (i := 1) (by norm_num) (y := x)
      (z := z) (by rw [isCycleAway_succ, hz]; exact zero_mem _)
    obtain ⟨C, hC, hCx, hzC⟩ := exists_isCompact_chainsWithin ha
    let φ := chartAt (EuclideanSpace ℝ (Fin 3)) x
    have hx : x ∈ φ.source := mem_chart_source _ x
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_ball.mem_iff.1 (inter_mem
      (φ.open_target.mem_nhds (φ.map_source hx))
      ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds (t := K ∩ Cᶜ) (by
        rw [φ.left_inv hx]
        exact inter_mem hK (hC.isClosed.isOpen_compl.mem_nhds fun h ↦ hCx h rfl))))
    have hb : Metric.ball (φ x) r ⊆ φ.target := fun p hp ↦ (hrs hp).1
    refine ⟨φ.symm '' Metric.ball (φ x) r,
      φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hb,
      ⟨φ x, Metric.mem_ball_self hr, φ.left_inv hx⟩,
      ((convex_ball _ _).isPathConnected ⟨_, Metric.mem_ball_self hr⟩).image'
        (φ.continuousOn_symm.mono hb), image_subset_iff.2 fun p hp ↦ φ.map_target (hb hp), a, g,
      hgc.mono (image_subset_iff.2 fun p hp ↦ (hrs hp).2.1), fun y hy ↦ ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hy
      exact hg _ (hrs hp).2.1
    · rw [← neg_sub]
      refine neg_mem (chainsWithin_mono (fun y hy ↦ ?_) hzC)
      rintro ⟨p, hp, rfl⟩
      exact (hrs hp).2.2 hy
  choose V hVo hxV hVc hVs a g hgc hg ha using hloc
  have hd : ∀ {x y y'}, y ∈ V x → y ∈ V y' → IsCycleAway {y} (a x - a y') := fun {x y y'} h h' ↦ by
    rw [isCycleAway_succ, map_sub, ← sub_sub_sub_cancel_right _ _ z]
    exact sub_mem (chainsWithin_mono (compl_subset_compl.2 (singleton_subset_iff.2 h)) (ha x))
      (chainsWithin_mono (compl_subset_compl.2 (singleton_subset_iff.2 h')) (ha y'))
  have hn : ∀ x y, ∃ k : ℤ,
      y ∈ V x → classAway y (a x - a y) = k • classAway y (g y) := fun x y ↦ by
    by_cases h : y ∈ V x
    · obtain ⟨k, hk⟩ := (hg y y (hxV y)).2.1 _ (hd h (hxV y))
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose n hn using hn
  -- two coefficient functions differ by a locally constant function
  have hconst : ∀ x x' (y₀ : M), y₀ ∈ V x → y₀ ∈ V x' →
      ∀ᶠ y in 𝓝 y₀, n x y - n x' y = n x y₀ - n x' y₀ := by
    intro x x' y₀ h h'
    have h₀ : IsNullAway {y₀} (a x - a x' - (n x y₀ - n x' y₀) • g y₀) := by
      rw [← classAway_eq, map_zsmul, sub_smul, ← hn x y₀ h, ← hn x' y₀ h', ← map_sub,
        sub_sub_sub_cancel_right]
    filter_upwards [h₀.eventually_singleton, (hVo x).mem_nhds h, (hVo x').mem_nhds h',
      (hVo y₀).mem_nhds (hxV y₀)] with y hy hyx hyx' hy₀
    have e : (n x y - n x' y - (n x y₀ - n x' y₀)) • classAway y (g y) = 0 := by
      rw [sub_smul, sub_smul, ← hn x y hyx, ← hn x' y hyx', ← map_sub, sub_sub_sub_cancel_right,
        (hg y y (hxV y)).classAway_eq (hg y₀ y hy₀) (hfree y), ← map_zsmul, sub_eq_zero,
        classAway_eq]
      exact hy
    exact sub_eq_zero.1 ((hg y y (hxV y)).eq_zero_of_zsmul (hfree y) e)
  -- the cochain of differences on small one-simplices
  let v₀ : stdSimplex ℝ (Fin 2) := stdSimplex.vertex 0
  let v₁ : stdSimplex ℝ (Fin 2) := stdSimplex.vertex 1
  have hindep : ∀ (x x' : M) (σ : SingularSimplex M 1), range σ ⊆ V x → range σ ⊆ V x' →
      n x (σ v₁) - n x (σ v₀) = n x' (σ v₁) - n x' (σ v₀) := by
    intro x x' σ h h'
    have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
    have hl : IsLocallyConstant fun t ↦ n x (σ t) - n x' (σ t) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t ↦
        σ.continuous.continuousAt.eventually (hconst x x' (σ t) (h ⟨t, rfl⟩) (h' ⟨t, rfl⟩))
    linarith [hl.apply_eq_of_preconnectedSpace v₁ v₀]
  let φ : singularChains M 1 →+ ℤ := evalChain fun σ ↦
    if h : ∃ x, range σ ⊆ V x then n h.choose (σ v₁) - n h.choose (σ v₀) else 0
  have hφ : ∀ {x} (σ : SingularSimplex M 1), range σ ⊆ V x →
      φ σ.toChain = n x (σ v₁) - n x (σ v₀) := fun {x} σ h ↦ by
    simp only [φ, evalChain_toChain, dif_pos (⟨x, h⟩ : ∃ x, range σ ⊆ V x)]
    exact hindep _ _ σ (⟨x, h⟩ : ∃ x, range σ ⊆ V x).choose_spec h
  have hφd : ∀ c ∈ smallChains V 2, φ (singularBoundary M 1 c) = 0 := by
    refine fun c hc ↦ chainsOf_le (H := (φ.comp (singularBoundary M 1)).ker) ?_ hc
    rintro σ ⟨x, hσ⟩
    have hv : ∀ (i : Fin 3) (j : Fin 2),
        σ.face i (stdSimplex.vertex j) = σ (stdSimplex.vertex (i.succAbove j)) := fun i j ↦
      congrArg σ (stdSimplex.map_vertex _ _)
    show φ (singularBoundary M 1 σ.toChain) = 0
    rw [singularBoundary_toChain, map_sum, Fin.sum_univ_three]
    have hr : ∀ i, range (σ.face i) ⊆ V x := fun i ↦ by
      rintro _ ⟨t, rfl⟩
      exact hσ ⟨_, rfl⟩
    simp only [map_zsmul, hφ _ (hr _), v₀, v₁, hv]
    simp [Fin.succAbove, Fin.lt_def]
  have hcov : ∀ x, ∃ i, x ∈ V i := fun x ↦ ⟨x, hxV x⟩
  have hcyc : ∀ c ∈ smallChains V 1, singularBoundary M 0 c = 0 → φ c = 0 := fun c hc hc0 ↦ by
    obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := M)
    have := hH x₀
    obtain ⟨w, hw⟩ := exists_boundary_eq_of_subsingleton_firstHomology x₀ hc0
    obtain ⟨w', hw', hww⟩ := exists_smallChains_boundary_eq hVo hcov hc hw
    rw [← hww]
    exact hφd w' hw'
  -- its potential
  let pt : M → singularChains M 0 := fun y ↦
    SingularSimplex.toChain (ContinuousMap.const _ y : SingularSimplex M 0)
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := M)
  have hpath : ∀ y, ∃ p ∈ smallChains V 1, singularBoundary M 0 p = pt y - pt x₀ := fun y ↦ by
    let γ := PathConnectedSpace.somePath x₀ y
    refine exists_smallChains_boundary_eq hVo hcov (sub_mem ?_ ?_)
      (c := (pathSimplex γ.toContinuousMap).toChain)
      (by rw [singularBoundary_pathSimplex]; simp [pt])
    · exact toChain_mem_chainsOf ⟨y, by rintro _ ⟨t, rfl⟩; exact hxV y⟩
    · exact toChain_mem_chainsOf ⟨x₀, by rintro _ ⟨t, rfl⟩; exact hxV x₀⟩
  choose p hp hpd using hpath
  have hf : ∀ x, ∀ y ∈ V x, n x y - φ (p y) = n x x - φ (p x) := by
    intro x y hy
    obtain ⟨γ, hγ⟩ := (hVc x).joinedIn x (hxV x) y hy
    let σ : SingularSimplex M 1 := pathSimplex γ.toContinuousMap
    have hσ : range σ ⊆ V x := by rintro _ ⟨t, rfl⟩; exact hγ _
    have h1 : σ v₁ = y := by simp [σ, v₁, pathSimplex, stdSimplex.vertex]
    have h0 : σ v₀ = x := by simp [σ, v₀, pathSimplex, stdSimplex.vertex]
    have := hcyc (p x + σ.toChain - p y)
      (sub_mem (add_mem (hp x) (toChain_mem_chainsOf ⟨x, hσ⟩)) (hp y)) (by
        rw [map_sub, map_add, hpd, hpd, singularBoundary_pathSimplex]
        simp [pt])
    rw [map_sub, map_add, hφ σ hσ, h1, h0] at this
    omega
  -- the corrected local chains agree and glue
  let b : M → singularChains M 3 := fun x ↦ a x - (n x x - φ (p x)) • g x
  have hb : ∀ x, ∀ y ∈ V x,
    classAway y (b x) = classAway y (a y) + φ (p y) • classAway y (g y) := by
    intro x y hy
    have h1 := hn x y hy
    rw [map_sub] at h1
    rw [map_sub, map_zsmul, (hg x y hy).classAway_eq (hg y y (hxV y)) (hfree y), ← hf x y hy,
      sub_smul, ← h1]
    abel
  have hbd : ∀ x, ∀ L ⊆ V x, singularBoundary M 2 (b x) - z ∈ chainsWithin Lᶜ 2 := fun x L hL ↦ by
    rw [map_sub, map_zsmul, sub_right_comm]
    exact sub_mem (chainsWithin_mono (compl_subset_compl.2 hL) (ha x))
      (zsmul_mem (isCycleAway_succ.1 ((hgc x).mono hL)) _)
  have hL : ∀ x, ∃ L ∈ 𝓝 x, IsCompact L ∧ L ⊆ V x := fun x ↦ by
    obtain ⟨L, hL, hLV, hLc⟩ := local_compact_nhds ((hVo x).mem_nhds (hxV x))
    exact ⟨L, hL, hLc, hLV⟩
  choose L hLn hLc hLV using hL
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover L fun x _ ↦ hLn x
  suffices ∀ l : List M, ∃ c, singularBoundary M 2 c - z ∈ chainsWithin (⋃ x ∈ l, L x)ᶜ 2 ∧
      ∀ y ∈ ⋃ x ∈ l, L x, classAway y c = classAway y (a y) + φ (p y) • classAway y (g y) by
    obtain ⟨c, hc, -⟩ := this t.toList
    rw [show (⋃ x ∈ t.toList, L x) = univ from eq_univ_of_forall fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
      exact mem_iUnion₂.2 ⟨x, Finset.mem_toList.2 hx, hxy⟩, compl_univ, chainsWithin_empty,
      AddSubgroup.mem_bot, sub_eq_zero] at hc
    exact ⟨c, hc⟩
  intro l
  induction l with
  | nil => exact ⟨0, by simp [chainsWithin_univ], by simp⟩
  | cons x l ih =>
    obtain ⟨c, hc, hcl⟩ := ih
    have hl : IsClosed (⋃ y ∈ l, L y) :=
      (List.finite_toSet l).isClosed_biUnion fun y _ ↦ (hLc y).isClosed
    have hex : IsTopExact (2 + 1) (L x ∩ ⋃ y ∈ l, L y) := by
      have := isTopExact_of_subset_source (by rw [finrank_euclideanSpace_fin]; omega)
        (chartAt (EuclideanSpace ℝ (Fin 3)) x) ((hLc x).inter_right hl)
        ((inter_subset_left.trans (hLV x)).trans (hVs x))
      rwa [finrank_euclideanSpace_fin] at this
    obtain ⟨d, hd, hdx, hdl⟩ := exists_glue_of_isTopExact (hLc x).isClosed hl hex
      (hbd x _ (hLV x)) hc fun y hy ↦
        classAway_eq.1 ((hb x y (hLV x hy.1)).trans (hcl y hy.2).symm)
    have e : (⋃ y ∈ x :: l, L y) = L x ∪ ⋃ y ∈ l, L y := by
      simp [iUnion_or, iUnion_union_distrib]
    rw [e]
    refine ⟨d, hd, fun y hy ↦ hy.elim (fun h ↦ ?_) fun h ↦ ?_⟩
    · exact (classAway_eq.2 (hdx y h)).trans (hb x y (hLV x h))
    · exact (classAway_eq.2 (hdl y h)).trans (hcl y h)

end Canon

end
