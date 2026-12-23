import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarGrowth

/-!
# Closed surfaces with liftable maps are spheres

The classification of compact surfaces without tameness hypotheses, in the case needed for
incompressible surfaces: a compact connected surface without boundary all whose maps to the circle
and to the projective plane lift, in particular a simply connected one, is the sphere.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology

namespace Canon

variable {S : Type*} [TopologicalSpace S]

/-- Each point is the centre of an embedded closed disc. -/
lemma HasPlaneCharts.exists_discMap (hS : HasPlaneCharts S) (x : S) :
    ∃ p : ℂ → S, IsDiscMap p ∧ x ∈ p '' ball 0 (1 / 2) := by
  obtain ⟨e, he⟩ := hS x
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (e.map_source he))
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, e x + (r : ℂ) * z ∈ e.target := fun z hz ↦ hsub (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz))
  refine ⟨fun z ↦ e.symm (e x + (r : ℂ) * z),
    ⟨e.continuousOn_symm.comp (by fun_prop) hmem, fun z hz w hw h ↦ ?_⟩,
    0, mem_ball_self (by norm_num), by simp [he]⟩
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne')
    (add_left_cancel (e.symm.injOn (hmem z hz) (hmem w hw) h))

variable [T2Space S] [Nonempty S]

/-- Finitely many discs with connected union lie in one planar set, in a surface with liftable
maps. -/
theorem exists_isPlanar_of_discs (hS : HasPlaneCharts S) (hl : HasLiftableMaps S) {κ : Type*}
    {t : Finset κ} (ht : t.Nonempty) {q : κ → ℂ → S} (hq : ∀ k, IsDiscMap (q k)) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < 1) (hconn : IsPreconnected (⋃ k ∈ t, q k '' ball 0 ρ)) :
    ∃ K, IsPlanar K ∧ ∀ k ∈ t, q k '' ball 0 ρ ⊆ K := by
  classical
  suffices h : ∀ n K, IsPlanar K → (∃ k ∈ t, q k '' ball 0 ρ ⊆ K) →
      (t.filter fun k ↦ ¬ q k '' ball 0 ρ ⊆ K).card = n →
      ∃ K', IsPlanar K' ∧ ∀ k ∈ t, q k '' ball 0 ρ ⊆ K' by
    obtain ⟨k, hk⟩ := ht
    exact h _ _ (hq k).isPlanar ⟨k, hk, image_mono
      ((ball_subset_ball hρ.le).trans ball_subset_closedBall)⟩ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hK ⟨k₀, hk₀, hk₀K⟩ hn
  by_cases hall : ∀ k ∈ t, q k '' ball 0 ρ ⊆ K
  · exact ⟨K, hK, hall⟩
  obtain ⟨k, hk, hkK, hmeet⟩ : ∃ k ∈ t, ¬ q k '' ball 0 ρ ⊆ K ∧
      (q k '' closedBall 0 ρ ∩ K).Nonempty := by
    by_contra! hne
    push Not at hall
    obtain ⟨k₁, hk₁, hk₁K⟩ := hall
    have hopen : ∀ k, IsOpen (q k '' ball 0 ρ) := fun k ↦
      isOpen_image_of_planeCharts hasPlaneCharts_plane hS isOpen_ball
        ((hq k).continuousOn.mono ((ball_subset_ball hρ.le).trans ball_subset_closedBall))
        ((hq k).injOn.mono ((ball_subset_ball hρ.le).trans ball_subset_closedBall))
    set A := ⋃ k ∈ t.filter (fun k ↦ q k '' ball 0 ρ ⊆ K), q k '' ball 0 ρ
    set B := ⋃ k ∈ t.filter (fun k ↦ ¬ q k '' ball 0 ρ ⊆ K), q k '' ball 0 ρ
    obtain ⟨x, -, hxA, hxB⟩ := hconn A B (isOpen_biUnion fun k _ ↦ hopen k)
      (isOpen_biUnion fun k _ ↦ hopen k) (iUnion₂_subset fun k hk x hx ↦
        (em (q k '' ball 0 ρ ⊆ K)).imp
          (fun h ↦ mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk, h⟩, hx⟩)
          fun h ↦ mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk, h⟩, hx⟩)
      (by
        have hx₀ := mem_image_of_mem (q k₀) (mem_ball_self (x := (0 : ℂ)) hρ0)
        exact ⟨_, mem_iUnion₂.2 ⟨k₀, hk₀, hx₀⟩,
          mem_iUnion₂.2 ⟨k₀, Finset.mem_filter.2 ⟨hk₀, hk₀K⟩, hx₀⟩⟩)
      (by
        have hx₁ := mem_image_of_mem (q k₁) (mem_ball_self (x := (0 : ℂ)) hρ0)
        exact ⟨_, mem_iUnion₂.2 ⟨k₁, hk₁, hx₁⟩,
          mem_iUnion₂.2 ⟨k₁, Finset.mem_filter.2 ⟨hk₁, hk₁K⟩, hx₁⟩⟩)
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hxA
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hxB
    exact eq_empty_iff_forall_notMem.1 (hne b (Finset.mem_filter.1 hb).1
      (Finset.mem_filter.1 hb).2) x
      ⟨image_mono ball_subset_closedBall hxb, (Finset.mem_filter.1 ha).2 hxa⟩
  obtain ⟨K', hK', hsub⟩ := hK.exists_superset hS hl (hq k) hρ hmeet
  refine ih _ ?_ K' hK' ⟨k₀, hk₀, hk₀K.trans (subset_union_left.trans hsub)⟩ rfl
  rw [← hn]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun j hj ↦ ?_) |>.2 ⟨k,
    Finset.mem_filter.2 ⟨hk, hkK⟩, fun hkf ↦ (Finset.mem_filter.1 hkf).2
      ((image_mono ball_subset_closedBall).trans (subset_union_right.trans hsub))⟩)
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, fun h ↦ hj.2 (h.trans (subset_union_left.trans hsub))⟩

/-- A connected compact set has a planar neighbourhood, in a surface with liftable maps. -/
theorem exists_isPlanar_nhds (hS : HasPlaneCharts S) (hl : HasLiftableMaps S) {C : Set S}
    (hC : IsCompact C) (hCc : IsPreconnected C) (hne : C.Nonempty) :
    ∃ K, IsPlanar K ∧ C ⊆ interior K := by
  classical
  choose p hp hpx using hS.exists_discMap
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ closedBall 0 1 :=
    (ball_subset_ball (by norm_num)).trans ball_subset_closedBall
  have hopen : ∀ x, IsOpen (p x '' ball 0 (1 / 2)) := fun x ↦
    isOpen_image_of_planeCharts hasPlaneCharts_plane hS isOpen_ball
      ((hp x).continuousOn.mono hsub) ((hp x).injOn.mono hsub)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover _ hopen fun x _ ↦ mem_iUnion.2 ⟨x, hpx x⟩
  let t' := t.filter fun x ↦ (C ∩ p x '' ball 0 (1 / 2)).Nonempty
  have hcov : C ⊆ ⋃ x ∈ t', p x '' ball 0 (1 / 2) := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨x, Finset.mem_filter.2 ⟨hx, ⟨y, hy, hyx⟩⟩, hyx⟩
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨x₀, hx₀, -⟩ := mem_iUnion₂.1 (hcov hy₀)
  have hconn : IsPreconnected (⋃ x ∈ t', p x '' ball 0 (1 / 2)) := by
    refine isPreconnected_of_forall y₀ fun y hy ↦ ?_
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    obtain ⟨z, hzC, hzx⟩ := (Finset.mem_filter.1 hx).2
    exact ⟨C ∪ p x '' ball 0 (1 / 2),
      union_subset hcov fun w hw ↦ mem_iUnion₂.2 ⟨x, hx, hw⟩, Or.inl hy₀, Or.inr hyx,
      hCc.union z hzC hzx
        ((convex_ball _ _).isPreconnected.image _ ((hp x).continuousOn.mono hsub))⟩
  obtain ⟨K, hK, hKt⟩ :=
    exists_isPlanar_of_discs hS hl ⟨x₀, hx₀⟩ hp (by norm_num) (by norm_num) hconn
  exact ⟨K, hK, hcov.trans (iUnion₂_subset fun x hx ↦ interior_maximal (hKt x hx) (hopen x))⟩

/-- A planar set that is everything is a sphere. -/
theorem IsPlanar.nonempty_homeomorph_sphere [CompactSpace S] (hS : HasPlaneCharts S)
    (h : IsPlanar (univ : Set S)) : Nonempty (S ≃ₜ TwoSphere) := by
  obtain ⟨f, ι, hι, g, hfg⟩ := h
  have hι' : IsEmpty ι := ⟨fun i ↦ by
    obtain ⟨x, hx, -⟩ := hfg.mem_image_of_mem_sphere i (z := 1) norm_one
    have hfr := hfg.frontier_eq hS
    rw [frontier_univ] at hfr
    obtain ⟨y, hy, -⟩ : g i 1 ∈ f '' IsPlanarRegion.circle univ f g i := by
      rw [hfg.image_circle i]
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 norm_one)
    exact notMem_empty y (hfr.symm ▸ mem_iUnion.2 ⟨i, hy⟩)⟩
  have hsurj : range f = univ := by
    rw [← image_univ, hfg.image_eq, iUnion_of_empty, compl_empty]
  exact ⟨(continuousOn_univ.1 hfg.continuousOn).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨injOn_univ.1 hfg.injOn, range_eq_univ.1 hsurj⟩)⟩

omit [Nonempty S] in
/-- **Classification**: a compact connected surface without boundary all whose maps to the circle
and to the projective plane lift is a sphere. -/
theorem nonempty_homeomorph_sphere_of_hasLiftableMaps [CompactSpace S] [ConnectedSpace S]
    (hS : manifoldInterior 2 S = univ) (hl : HasLiftableMaps S) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Nonempty S := ConnectedSpace.toNonempty
  have hc := hasPlaneCharts_of_manifoldInterior_eq_univ hS
  obtain ⟨K, hK, hKu⟩ :=
    exists_isPlanar_nhds hc hl isCompact_univ isPreconnected_univ univ_nonempty
  have : K = univ := univ_subset_iff.1 (hKu.trans interior_subset)
  exact (this ▸ hK : IsPlanar (univ : Set S)).nonempty_homeomorph_sphere hc

omit [Nonempty S] in
/-- A compact simply connected surface without boundary is a sphere. -/
theorem nonempty_homeomorph_sphere_of_simplyConnected [CompactSpace S] [SimplyConnectedSpace S]
    (hS : manifoldInterior 2 S = univ) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  choose e he using fun x : S ↦ (hS ▸ mem_univ x : x ∈ manifoldInterior 2 S)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 2)) S
  exact nonempty_homeomorph_sphere_of_hasLiftableMaps hS .of_simplyConnected

end Canon

end
