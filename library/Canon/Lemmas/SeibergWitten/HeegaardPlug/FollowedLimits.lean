/-
Families of paths whose zeros follow points that tend to given points.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointsInDisc
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedPhase

/-!
# Limits of followed points

## Main result

* `SeibergWitten.HeegaardPlug.FollowsPoints.curry`: if the points that are followed by the families
  of a sequence tend to given points, then the families follow these in the limit.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open FloerAnalysis.GenericCurves SeibergWitten.LargeField SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.FollowsPoints

/-- What holds near each point of a compact set holds on it. -/
private theorem eventually_forall {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {B C : Set X}
    (hC : IsCompact C) (hB : C ⊆ B) {p : ι → X → Prop}
    (h : ∀ y ∈ C, ∀ᶠ z in l ×ˢ 𝓝[B] y, p z.1 z.2) : ∀ᶠ i in l, ∀ y ∈ C, p i y := by
  have h1 : {z : ι × X | z.2 ∈ B → p z.1 z.2} ∈ l ×ˢ 𝓝ˢ C := by
    refine hC.mem_prod_nhdsSet_of_forall fun y hy => ?_
    obtain ⟨U, hU, V, hV, h2⟩ := eventually_prod_iff.1 (h y hy)
    exact eventually_prod_iff.2 ⟨U, hU, _, eventually_nhdsWithin_iff.1 hV,
      fun {i} hi {y'} hy' hy'' => h2 hi (hy' hy'')⟩
  exact (Eventually.curry h1).mono fun i hi y hy => hi.self_of_nhdsSet y hy (hB hy)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {o : Manifold.Orientation (𝓡 3) M}
  {ι κ : Type*} {l : Filter ι} {G : ι → ExactField o} {d : M → Fin 3 → ℝ} {Φ : ℂ × S → ℝ × M}
  {x : ℝ} {J : Set ℝ} {K : Set S} {N : ℝ → S → ℕ} {z : ι → ℝ → MonopoleFloer.Field M}

/-- The points are followed along every map that tends to the filter. -/
theorem comp (h : FollowsPoints l G d Φ x J K N z) {m : Filter κ} {φ : κ → ι}
    (hφ : Tendsto φ m l) : FollowsPoints m (G ∘ φ) d Φ x J K N (z ∘ φ) where
  eventually_isSmoothFamily := hφ.eventually h.eventually_isSmoothFamily
  eventually_notMem t ht p hp h0 :=
    (hφ.prodMap tendsto_id).eventually (h.eventually_notMem t ht p hp h0)
  exists_form := by
    obtain ⟨τ, h1, h2⟩ := h.exists_form
    exact ⟨τ ∘ φ, hφ.eventually h1, fun t ht p r hr h3 h4 h5 =>
      hφ.eventually (h2 t ht p r hr h3 h4 h5)⟩

/-- **Limits of followed points.** -/
theorem curry [CompactSpace S] [T2Space S] {m : Filter κ} {G : κ × ι → ExactField o}
    {z : κ × ι → ℝ → MonopoleFloer.Field M} {N' : κ → ℝ → S → ℕ} (hJ : IsClosed J) (hK : IsClosed K)
    (h : ∀ᶠ k in m, FollowsPoints l (fun i => G (k, i)) d Φ x J K (N' k) fun i => z (k, i))
    (h0 : ∀ t ∈ J, ∀ p ∈ K, N t p = 0 → ∀ᶠ y in m ×ˢ 𝓝[J ×ˢ K] (t, p), N' y.1 y.2.1 y.2.2 = 0)
    (hN : ∀ t ∈ J, ∀ (p : S) (r : ℝ), 0 < r →
      closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target →
      (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r ⊆ K →
      (∀ w ∈ sphere (chartAt ℂ p p) r, N t ((chartAt ℂ p).symm w) = 0) → ∀ᶠ k in m,
        ∑ᶠ w ∈ ball (chartAt ℂ p p) r, N' k t ((chartAt ℂ p).symm w) =
          ∑ᶠ w ∈ ball (chartAt ℂ p p) r, N t ((chartAt ℂ p).symm w)) :
    FollowsPoints (m.curry l) G d Φ x J K N z where
  eventually_isSmoothFamily := eventually_curry_iff.2 (h.mono fun k hk =>
    hk.eventually_isSmoothFamily)
  eventually_notMem t ht p hp hp0 := by
    obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.1 (h0 t ht p hp hp0)
    obtain ⟨V', hV', hVV'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
    obtain ⟨C, hC, hCV, hCc⟩ := local_compact_nhds hV'
    refine eventually_prod_iff.2 ⟨fun i => ∀ y ∈ C ∩ J ×ˢ K, Φ (x + y.1 * I, y.2) ∉
      smallSet (G i).isFrame (fun y' => (G i).vector (d y') y') (G i).field (z i), ?_,
      fun y => y ∈ C ∩ J ×ˢ K, inter_mem (mem_nhdsWithin_of_mem_nhds hC) self_mem_nhdsWithin,
      fun {i} hi {y} hy => hi y hy⟩
    refine eventually_curry_iff.2 ((h.and hU).mono fun k hk => ?_)
    exact eventually_forall (hCc.inter_right (hJ.prod hK)) inter_subset_right fun y hy =>
      hk.1.eventually_notMem y.1 hy.2.1 y.2 hy.2.2 (hUV hk.2 (hVV' ⟨hCV hy.1, hy.2⟩))
  exists_form := by
    choose! τ hτ using fun k (hk : FollowsPoints l (fun i => G (k, i)) d Φ x J K (N' k)
      fun i => z (k, i)) => hk.exists_form
    refine ⟨fun i => τ i.1 i.2, eventually_curry_iff.2 (h.mono fun k hk => (hτ k hk).1),
      fun t ht p r hr h1 h2 h3 => eventually_curry_iff.2 ?_⟩
    have h4 := eventually_forall (l := m) (B := J ×ˢ K) (p := fun k y => N' k y.1 y.2 = 0)
      (C := {t} ×ˢ ((chartAt ℂ p).symm '' sphere (chartAt ℂ p p) r))
      (isCompact_singleton.prod ((isCompact_sphere _ r).image_of_continuousOn
        ((chartAt ℂ p).continuousOn_symm.mono (sphere_subset_closedBall.trans h1))))
      (prod_mono (singleton_subset_iff.2 ht) ((image_mono sphere_subset_closedBall).trans h2)) (by
        rintro ⟨t', _⟩ ⟨rfl, w, hw, rfl⟩
        exact h0 t' ht _ (h2 ⟨w, sphere_subset_closedBall hw, rfl⟩) (h3 w hw))
    filter_upwards [h, hN t ht p r hr h1 h2 h3, h4] with k hk h5 h4
    exact ((hτ k hk).2 t ht p r hr h1 h2 fun w hw => h4 (t, _) ⟨rfl, w, hw, rfl⟩).mono fun i hi =>
      hi.trans (by rw [h5])

omit [ChartedSpace ℂ S] in
open Classical in
/-- The number of points of a tuple in a disc. -/
private theorem finsum_count_eq {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}
    (hc : closedBall c r ⊆ φ.target) (s : Multiset S) : ∑ᶠ w ∈ ball c r, s.count (φ.symm w) =
      s.countP fun p => p ∈ φ.source ∧ ‖φ p - c‖ < r := by
  have h1 : φ.symm '' ball c r = {p | p ∈ φ.source ∧ ‖φ p - c‖ < r} := by
    ext p
    refine ⟨?_, fun hp => ⟨φ p, by rw [mem_ball, dist_eq_norm]; exact hp.2, φ.left_inv hp.1⟩⟩
    rintro ⟨w, hw, rfl⟩
    have hw' := hc (ball_subset_closedBall hw)
    refine ⟨φ.map_target hw', ?_⟩
    rw [φ.right_inv hw', ← dist_eq_norm]
    exact hw
  rw [← finsum_mem_image (f := fun p => s.count p) (φ.symm.injOn.mono
    (ball_subset_closedBall.trans hc)), h1, Multiset.countP_eq_card_filter,
    finsum_mem_eq_sum_of_inter_support_eq (t := (s.filter fun p =>
      p ∈ φ.source ∧ ‖φ p - c‖ < r).toFinset), ← Multiset.toFinset_sum_count_eq]
  · refine Finset.sum_congr rfl fun p hp => (Multiset.count_filter_of_pos ?_).symm
    exact (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hp)).2
  · ext p
    simp only [mem_inter_iff, mem_ofPred_eq, Function.mem_support, Finset.mem_coe,
      Multiset.mem_toFinset, Multiset.mem_filter, Multiset.count_ne_zero]
    tauto

open Classical in
/-- If tuples of points tend to given ones, and families of paths follow them, then these follow the
limits. -/
theorem curry_points [CompactSpace S] [T2Space S] {m : Filter κ} {G : κ × ι → ExactField o}
    {z : κ × ι → ℝ → MonopoleFloer.Field M} {g : ℕ} {v : κ → ℝ → SymmetricProductSpace S g}
    {v' : ℝ → SymmetricProductSpace S g} (hJ : IsClosed J) (hK : IsClosed K)
    (hv : ∀ t ∈ J, Tendsto (fun y : κ × ℝ => v y.1 y.2) (m ×ˢ 𝓝 t) (𝓝 (v' t)))
    (h : ∀ᶠ k in m, FollowsPoints l (fun i => G (k, i)) d Φ x J K
      (fun t p => (points (v k t)).count p) fun i => z (k, i)) :
    FollowsPoints (m.curry l) G d Φ x J K (fun t p => (points (v' t)).count p) z := by
  refine curry hJ hK h (fun t ht p hp h0 => ?_) fun t ht p r hr h1 h2 h3 => ?_
  · have h1 : Tendsto (fun y : κ × ℝ × S => (y.1, y.2.1)) (m ×ˢ 𝓝[J ×ˢ K] (t, p)) (m ×ˢ 𝓝 t) :=
      tendsto_fst.prodMk (((continuous_fst.tendsto (t, p)).mono_left nhdsWithin_le_nhds).comp
        tendsto_snd)
    have h2 : Tendsto (fun y : κ × ℝ × S => y.2.2) (m ×ˢ 𝓝[J ×ˢ K] (t, p)) (𝓝 p) :=
      ((continuous_snd.tendsto (t, p)).mono_left nhdsWithin_le_nhds).comp tendsto_snd
    filter_upwards [(((hv t ht).comp h1).prodMk_nhds h2).eventually
      (isClosed_setOf_snd_mem_points.isOpen_compl.mem_nhds (Multiset.count_eq_zero.1 h0))] with y hy
    exact Multiset.count_eq_zero.2 hy
  · have h4 : Tendsto (fun k => v k t) m (𝓝 (v' t)) :=
      (hv t ht).comp (tendsto_id.prodMk tendsto_const_nhds)
    refine (h4.eventually (eventually_countP_eq h1
      fun q hq hqs hqr => ?_)).mono fun k hk => ?_
    · have h5 := h3 (chartAt ℂ p q) (by rw [mem_sphere, dist_eq_norm, hqr])
      rw [(chartAt ℂ p).left_inv hqs] at h5
      exact Multiset.count_eq_zero.1 h5 hq
    · rw [finsum_count_eq h1, finsum_count_eq h1, hk.2]

end SeibergWitten.HeegaardPlug.FollowsPoints
