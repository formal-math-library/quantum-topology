/-
Complex functions without zeros on three-manifolds, with given values near a set.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionLog

/-!
# The extension of phases

A complex function without zeros near a star-shaped set of a chart is there the exponential of a
function, which can be cut off. In a tube about a closed orbit it is such an exponential times a
phase that turns along the orbit.

## Main results

* `SeibergWitten.VortexSurface.exists_mul_eq_one_near`: functions near star-shaped sets.
* `SeibergWitten.VortexSurface.exists_mul_eq_exp_in_tube`: functions in tubes.
-/

open Complex Filter Manifold Metric Set Topology
open SeibergWitten.HeegaardPlug SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Phases near one star-shaped set. -/
private theorem exists_mul_eq_one_of_starConvex
    {f : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) Y} (hf : IsSmoothChart (𝓡 3) (𝓡 3) f)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hs : StarConvex ℝ 0 K)
    (hKf : K ⊆ f.source) {O : Set Y} (hO : IsOpen O) (hKO : f '' K ⊆ O) {φ : Y → ℂ}
    (hφ : ∀ p ∈ K, ∀ᶠ y in 𝓝 (f p), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ y ∧ φ y ≠ 0) :
    ∃ (h : Y → ℂ) (C : Set Y), IsClosed C ∧ C ⊆ O ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h ∧ (∀ y, h y ≠ 0) ∧
      (∀ y ∉ C, h y = 1) ∧ ∀ p ∈ K, ∀ᶠ y in 𝓝 (f p), h y * φ y = 1 := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, ∅, isClosed_empty, empty_subset O, contMDiff_const, by simp, by simp, by simp⟩
  have h1 : IsOpen ({y | ∀ᶠ y in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ y ∧ φ y ≠ 0} ∩ O) :=
    isOpen_setOfPred_eventually_nhds.inter hO
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open (f.isOpen_inter_preimage h1)
    fun p hp => ⟨hKf hp, hφ p hp, hKO ⟨p, hp, rfl⟩⟩
  have hU : IsOpen (thickening δ K) := isOpen_thickening
  -- the logarithm
  obtain ⟨L, hL, hLφ⟩ := exists_log_of_starConvex hU (a := 0) (by
    rw [← add_ball_zero]
    simpa using hs.add ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) δ).starConvex
      (mem_ball_self hδ))) (hne.mono (self_subset_thickening hδ K)) (g := φ ∘ f) (fun p hp => by
        obtain ⟨h2, h3, -⟩ := hδK hp
        exact (contMDiffAt_iff_contDiffAt.1 (h3.self_of_nhds.1.comp p
          (hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds h2)))).contDiffWithinAt) fun p hp =>
            (hδK hp).2.1.self_of_nhds.2
  -- the cut-off function
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU (self_subset_thickening hδ K)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡 3) (n := (⊤ : ℕ∞)) hK.isClosed hKK'
  have h2 : ContDiff ℝ ∞ fun p => exp (-(χ p • L p)) := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ thickening δ K
    · exact (χ.contMDiff.contDiff.contDiffAt.smul (hL.contDiffAt (hU.mem_nhds hp))).neg.cexp
    · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds fun h => hp (hK'U h)] with q hq
      rw [hχ0 q hq, zero_smul, neg_zero, exp_zero]
  have h3 : f '' K' ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hδK (hK'U hp)).2.2
  have h4 : IsClosed (f '' K') :=
    (hK'.image_of_continuousOn (f.continuousOn.mono fun p hp => (hδK (hK'U hp)).1)).isClosed
  set h : Y → ℂ := fun y =>
    if y ∈ f.target then exp (-(χ (f.symm y) • L (f.symm y))) else 1 with hh
  have h5 (y : Y) (hy : y ∉ f '' K') : h y = 1 := by
    by_cases hyt : y ∈ f.target
    · simp only [hh, if_pos hyt]
      rw [hχ0 _ fun h => hy ⟨_, h, f.right_inv hyt⟩, zero_smul, neg_zero, exp_zero]
    · exact if_neg hyt
  refine ⟨h, f '' K', h4, h3, fun y => ?_, fun y => ?_, h5, fun p hp => ?_⟩
  · by_cases hy : y ∈ f.target
    · refine (h2.contMDiff.contMDiffAt.comp y
        (hf.contMDiffOn_symm.contMDiffAt (f.open_target.mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [f.open_target.mem_nhds hy] with z hz using if_pos hz
    · refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h4.isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ =>
        hy (h ▸ f.map_source (hδK (hK'U hp)).1)] with z hz using h5 z hz
  · simp only [hh]
    split_ifs
    exacts [exp_ne_zero _, one_ne_zero]
  · have hp' := hKf hp
    have h6 : ∀ᶠ y in 𝓝 (f p), χ (f.symm y) = 1 ∧ f.symm y ∈ thickening δ K := by
      have h6 := f.continuousAt_symm (f.map_source hp')
      rw [ContinuousAt, f.left_inv hp'] at h6
      exact h6.eventually ((eventually_nhdsSet_iff_forall.1 hχ1 p hp).and
        (hU.mem_nhds (self_subset_thickening hδ K hp)))
    filter_upwards [h6, f.open_target.mem_nhds (f.map_source hp')] with y hy hyt
    simp only [hh, if_pos hyt, hy.1, one_smul]
    rw [exp_neg, hLφ _ hy.2, Function.comp_apply, f.right_inv hyt, inv_mul_cancel₀]
    rw [← f.right_inv hyt]
    exact (hδK hy.2).2.1.self_of_nhds.2

/-- **Phases near star-shaped sets** extend. -/
theorem exists_mul_eq_one_near {J : Type*} [Finite J]
    {f : J → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) Y}
    (hf : ∀ j, IsSmoothChart (𝓡 3) (𝓡 3) (f j)) {K : J → Set (EuclideanSpace ℝ (Fin 3))}
    (hK : ∀ j, IsCompact (K j) ∧ StarConvex ℝ 0 (K j) ∧ K j ⊆ (f j).source)
    (hd : Pairwise fun i j => Disjoint (f i '' K i) (f j '' K j)) {O : Set Y} (hO : IsOpen O)
    (hKO : ∀ j, f j '' K j ⊆ O) {φ : Y → ℂ} (hφ : ∀ j, ∀ p ∈ K j, ∀ᶠ y in 𝓝 (f j p),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ y ∧ φ y ≠ 0) :
    ∃ h : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h ∧ (∀ y, h y ≠ 0) ∧ (∀ y ∉ O, h y = 1) ∧
      ∀ j, ∀ p ∈ K j, ∀ᶠ y in 𝓝 (f j p), h y * φ y = 1 := by
  have := Fintype.ofFinite J
  have h1 (j : J) : IsClosed (f j '' K j) :=
    ((hK j).1.image_of_continuousOn ((f j).continuousOn.mono (hK j).2.2)).isClosed
  choose h C hC hCO h2 h3 h4 h5 using fun j => exists_mul_eq_one_of_starConvex (hf j) (hK j).1
    (hK j).2.1 (hK j).2.2 (O := O ∩ ⋂ i, ⋂ _ : i ≠ j, (f i '' K i)ᶜ)
    (hO.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      (h1 i).isOpen_compl)) (fun y hy => ⟨hKO j hy, mem_iInter₂.2 fun i hi h =>
        disjoint_left.1 (hd hi) h hy⟩) (hφ j)
  refine ⟨fun y => ∏ j, h j y, (contDiff_prod fun j _ => contDiff_apply ℝ ℂ j).comp_contMDiff
    (contMDiff_pi_space.2 h2), fun y => Finset.prod_ne_zero_iff.2 fun j _ => h3 j y,
    fun y hy => Finset.prod_eq_one fun j _ => h4 j y fun h => hy (hCO j h).1, fun j p hp => ?_⟩
  have h6 : ∀ᶠ y in 𝓝 (f j p), ∀ i, i ≠ j → h i y = 1 := eventually_all.2 fun i =>
    eventually_imp_distrib_left.2 fun hi => by
      filter_upwards [(hC i).isOpen_compl.mem_nhds fun h =>
        mem_iInter₂.1 (hCO i h).2 j hi.symm ⟨p, hp, rfl⟩] with y hy using h4 i y hy
  filter_upwards [h5 j p hp, h6] with y hy hy'
  rw [Finset.prod_eq_single j (fun i _ hi => hy' i hi) fun h => absurd (Finset.mem_univ j) h, hy]

/-- **Phases in tubes** about closed orbits can be made linear. -/
theorem exists_mul_eq_exp_in_tube [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (T : LinearTube e) {r : ℝ}
    (hr : r < T.radius) {φ : Y → ℂ}
    (hφ : ∀ y ∈ T.image T.radius, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ y ∧ φ y ≠ 0) :
    ∃ (h : Y → ℂ) (n : ℤ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h ∧ (∀ y, h y ≠ 0) ∧
      (∀ y ∉ T.image T.radius, h y = 1) ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < r →
        h (T p) * φ (T p) = exp (2 * Real.pi * I * n * p.1 / T.period) := by
  have hR := T.radius_pos
  obtain ⟨r', hr1, hr2⟩ : ∃ r', max r (T.radius / 2) < r' ∧ r' < T.radius :=
    exists_between (max_lt hr (half_lt_self hR))
  have hr0 : 0 < max r (T.radius / 2) := (half_pos hR).trans_le (le_max_right _ _)
  have h1 (p : ℝ × ℂ) (hp : ‖p.2‖ < r') : ContDiffAt ℝ ∞ (T.pull φ) p ∧ T.pull φ p ≠ 0 := by
    have hp' : ‖p.2‖ < T.radius := hp.trans hr2
    obtain ⟨h1, h2⟩ := hφ _ ⟨p, hp', rfl⟩
    refine ⟨(contMDiffAt_iff_contDiffAt.1 (h1.comp p
      (LinearTube.contMDiffAt hp'))).congr_of_eventuallyEq ?_, (T.pull_apply hp').trans_ne h2⟩
    filter_upwards [LinearTube.eventually_lt hp'] with p hp using T.pull_apply hp
  obtain ⟨n, f, hf, hfg⟩ := exists_log_path he T (a := 2) (a' := 1) (by norm_num) ⟨hr0, hr1⟩ hr2.le
    (g := fun x => T.pull φ x.2)
    (fun x hx => ((h1 x.2 hx.2).1.comp x contDiffAt_snd).contDiffWithinAt)
    (fun x _ hx => (h1 x.2 hx).2) fun s t z => T.pull_add_period φ t z
  set ψ : ContDiffBump (0 : ℂ) := ⟨max r (T.radius / 2), r', hr0, hr1⟩
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (T.extend fun p => ψ p.2) :=
    T.contMDiff_extend he (ψ.contDiff.comp contDiff_snd) (fun t z => rfl) hr2 fun p hp =>
      ψ.zero_of_le_dist (by rwa [dist_zero_right])
  refine ⟨fun y => exp (-(T.extend (fun p => ψ p.2) y • f 0 y)), n,
    (contDiff_neg.cexp).comp_contMDiff (h2.smul (hf.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id))), fun y => exp_ne_zero _, fun y hy => ?_,
    fun p hp => ?_⟩
  · beta_reduce
    rw [T.extend_eq_zero hy, zero_smul, neg_zero, exp_zero]
  · have h3 := hfg 0 p (by simp) (hp.le.trans (le_max_left _ _))
    rw [T.pull_apply (hp.trans hr)] at h3
    beta_reduce
    rw [T.extend_apply (fun t z => rfl) (hp.trans hr), ψ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 (hp.le.trans (le_max_left _ _))), one_smul, h3, exp_neg,
      inv_mul_cancel_left₀ (exp_ne_zero _)]

end SeibergWitten.VortexSurface
