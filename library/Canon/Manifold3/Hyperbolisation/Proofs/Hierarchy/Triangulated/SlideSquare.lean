/-
Germs of segment sets and generic levels.
-/
import Canon.Lemmas.Jordan.Arc
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Germs of segment sets and generic levels

Near a point a finite union of segments runs along rays from it, and off finitely many levels it
crosses the spheres about the origin.  In a set which is locally a line an arc fills a
neighbourhood of each of its inner points, and beside each end the set has one further branch.

## Main results

* `Manifold3.Hyperbolisation.exists_ray`, `Manifold3.Hyperbolisation.exists_badLevels`.
* `Manifold3.Hyperbolisation.exists_nhds_subset_arc`, `Manifold3.Hyperbolisation.exists_branch`.
-/

open Set Function Topology Filter Metric

namespace Manifold3.Hyperbolisation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near a point a connected set in finitely many segments, missing the point, is on one ray. -/
theorem exists_ray (S : Finset (F × F)) (a : F) :
    ∃ ε > 0, ∀ C : Set F, IsPreconnected C →
      C ⊆ (⋃ p ∈ S, segment ℝ p.1 p.2) ∩ (ball a ε \ {a}) → C.Nonempty →
        ∃ v : F, v ≠ 0 ∧ ∀ y ∈ C, ∃ t : ℝ, 0 < t ∧ y = a + t • v := by
  classical
  set far := ⋃ p ∈ S.filter fun p => a ∉ segment ℝ p.1 p.2, segment ℝ p.1 p.2
  have hcl : IsClosed far := (Finset.finite_toSet _).isClosed_biUnion fun p _ =>
    (by rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop) :
      IsCompact (segment ℝ p.1 p.2)).isClosed
  have ha : a ∉ far := by simp [far]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl a ha
  refine ⟨ε, hε, fun C hC hCS ⟨y₀, hy₀⟩ => ?_⟩
  set n : F → F := fun y => ‖y - a‖⁻¹ • (y - a)
  set D : Set F := ⋃ p ∈ (S : Set (F × F)),
    ({‖p.2 - p.1‖⁻¹ • (p.2 - p.1), -(‖p.2 - p.1‖⁻¹ • (p.2 - p.1))} : Set F)
  have hD : D.Finite := S.finite_toSet.biUnion fun p _ => toFinite _
  have hne : ∀ y ∈ C, y - a ≠ 0 := fun y hy => sub_ne_zero.2 (hCS hy).2.2
  have hnD : MapsTo n C D := fun y hy => by
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hCS hy).1
    have hap : a ∈ segment ℝ p.1 p.2 := by
      by_contra hap
      exact hball (hCS hy).2.1 (mem_biUnion (Finset.mem_filter.2 ⟨hp, hap⟩) hyp)
    rw [segment_eq_image'] at hap hyp
    obtain ⟨θ, -, hθ⟩ := hap
    obtain ⟨θ', -, hθ'⟩ := hyp
    have hyd : y - a = (θ' - θ) • (p.2 - p.1) := by
      dsimp only at hθ hθ'
      rw [← hθ, ← hθ']; module
    have h0 : θ' - θ ≠ 0 := fun h => hne y hy (by rw [hyd, h, zero_smul])
    refine mem_biUnion (Finset.mem_coe.2 hp) ?_
    show n y = _ ∨ n y = _
    simp only [n, hyd, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul]
    rcases lt_or_gt_of_ne h0 with h | h
    · refine .inr ?_
      rw [← neg_smul, abs_of_neg h]
      congr 1
      field_simp
    · refine .inl ?_
      rw [abs_of_pos h]
      congr 1
      field_simp
  have hconst : ∀ y ∈ C, n y = n y₀ := fun y hy =>
    hC.constant_of_mapsTo hD.isDiscrete
      (((continuousOn_id.sub continuousOn_const).norm.inv₀ fun z hz =>
        norm_ne_zero_iff.2 (hne z hz)).smul (continuousOn_id.sub continuousOn_const)) hnD hy hy₀
  refine ⟨n y₀, ?_, fun y hy => ⟨‖y - a‖, norm_pos_iff.2 (hne y hy), ?_⟩⟩
  · simp [n, hne y₀ hy₀]
  · rw [← hconst y hy]
    simp only [n, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne y hy)), one_smul]
    abel

/-- Off finitely many levels finitely many segments cross the spheres about the origin. -/
theorem exists_badLevels (S : Finset (F × F)) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ z ∈ ⋃ p ∈ S, segment ℝ p.1 p.2, ‖z‖ ∉ B →
      z ∈ closure ((⋃ p ∈ S, segment ℝ p.1 p.2) ∩ {y | ‖y‖ < ‖z‖}) ∧
      z ∈ closure ((⋃ p ∈ S, segment ℝ p.1 p.2) ∩ {y | ‖z‖ < ‖y‖}) := by
  refine ⟨⋃ p ∈ (S : Set (F × F)), {‖p.1‖, ‖p.2‖, sInf (norm '' segment ℝ p.1 p.2)},
    S.finite_toSet.biUnion fun p _ => toFinite _, fun z hz hzB => ?_⟩
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
  simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff, exists_prop, Finset.mem_coe, not_exists,
    not_and, not_or] at hzB
  obtain ⟨h₁, h₂, hmin⟩ := hzB p hp
  have hbdd : BddBelow (norm '' segment ℝ p.1 p.2) :=
    ⟨0, by rintro _ ⟨y, -, rfl⟩; exact norm_nonneg y⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hwz⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem _ hzp⟩
    (lt_of_le_of_ne (csInf_le hbdd (mem_image_of_mem _ hzp)) (Ne.symm hmin))
  have hsub : ∀ {y}, y ∈ segment ℝ p.1 p.2 → y ∈ ⋃ q ∈ S, segment ℝ q.1 q.2 := fun hy =>
    mem_biUnion hp hy
  have hconv : ∀ u v : F, ∀ μ ∈ Icc (0 : ℝ) 1,
      ‖u + μ • (v - u)‖ ≤ (1 - μ) * ‖u‖ + μ * ‖v‖ := fun u v μ hμ => by
    rw [show u + μ • (v - u) = (1 - μ) • u + μ • v by rw [smul_sub, sub_smul, one_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hμ.2]), Real.norm_of_nonneg hμ.1]
  have happroach : ∀ y, (∀ μ ∈ Ioo (0 : ℝ) 1, z + μ • (y - z) ∈
      (⋃ q ∈ S, segment ℝ q.1 q.2) ∩ {u | ‖u‖ < ‖z‖}) →
      z ∈ closure ((⋃ q ∈ S, segment ℝ q.1 q.2) ∩ {u | ‖u‖ < ‖z‖}) := fun y hy => by
    have h : Tendsto (fun μ : ℝ => z + μ • (y - z)) (𝓝[>] 0) (𝓝 z) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 z
        (by simp)).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h
      (eventually_nhdsWithin_iff.2 (by
        filter_upwards [Iio_mem_nhds one_pos] with μ hμ hμ0 using hy μ ⟨hμ0, hμ⟩))
  refine ⟨happroach w fun μ hμ => ⟨hsub ((convex_segment _ _).add_smul_sub_mem hzp hw
    ⟨hμ.1.le, hμ.2.le⟩), lt_of_le_of_lt (hconv z w μ ⟨hμ.1.le, hμ.2.le⟩) ?_⟩, ?_⟩
  · nlinarith [hμ.1, norm_nonneg z]
  -- the end of the segment beyond the point
  obtain ⟨e, he, κ, hκ, hzκ⟩ : ∃ e, (e = p.1 ∨ e = p.2) ∧
      ∃ κ ∈ Ioo (0 : ℝ) 1, z = w + κ • (e - w) := by
    rw [segment_eq_image'] at hzp hw
    obtain ⟨θ, hθ, rfl⟩ := hzp
    obtain ⟨θ', hθ', rfl⟩ := hw
    have hne : θ' ≠ θ := fun h => by rw [h] at hwz; exact lt_irrefl _ hwz
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hθ1 : θ < 1 := lt_of_le_of_ne hθ.2 fun h => h₂ (by simp [h])
      refine ⟨p.2, .inr rfl, (θ - θ') / (1 - θ'), ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
      rw [show p.2 - (p.1 + θ' • (p.2 - p.1)) = (1 - θ') • (p.2 - p.1) by
        rw [sub_smul, one_smul]; abel, smul_smul, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - θ' ≠ 0)]
      module
    · have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 fun h => h₁ (by simp [← h])
      refine ⟨p.1, .inl rfl, (θ' - θ) / θ', ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
      rw [show p.1 - (p.1 + θ' • (p.2 - p.1)) = (-θ') • (p.2 - p.1) by rw [neg_smul]; abel,
        smul_smul, mul_neg, div_mul_cancel₀ _ (by linarith : θ' ≠ 0)]
      module
  have heseg : e ∈ segment ℝ p.1 p.2 := by
    rcases he with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have h : Tendsto (fun μ : ℝ => z + μ • (e - z)) (𝓝[>] 0) (𝓝 z) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 z
      (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [Iio_mem_nhds one_pos] with μ hμ hμ0
  refine ⟨hsub ((convex_segment _ _).add_smul_sub_mem hzp heseg ⟨le_of_lt hμ0, le_of_lt hμ⟩), ?_⟩
  show ‖z‖ < ‖z + μ • (e - z)‖
  have hez : e - z = (1 - κ) • (e - w) := by rw [hzκ, sub_smul, one_smul]; abel
  have hpos : 0 < κ + μ * (1 - κ) := by nlinarith [hκ.1, hκ.2, show (0 : ℝ) < μ from hμ0]
  set ν := κ / (κ + μ * (1 - κ))
  have hν : ν ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hκ.1 hpos,
    (div_lt_one hpos).2 (by nlinarith [hκ.2, show (0 : ℝ) < μ from hμ0])⟩
  have hzy : z = w + ν • (z + μ • (e - z) - w) := by
    rw [show z + μ • (e - z) - w = (κ + μ * (1 - κ)) • (e - w) by
      rw [hez, hzκ, smul_smul, add_smul]; abel, smul_smul, div_mul_cancel₀ _ hpos.ne', ← hzκ]
  have := hconv w (z + μ • (e - z)) ν ⟨hν.1.le, hν.2.le⟩
  rw [← hzy] at this
  nlinarith [hν.1, hν.2]

/-- A continuous injection of a segment has an interval as image, ends to ends. -/
theorem image_Icc_eq_uIcc {f : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r) (hf : ContinuousOn f (Icc l r))
    (hi : InjOn f (Icc l r)) : f '' Icc l r = uIcc (f l) (f r) := by
  refine Subset.antisymm ?_ ((intermediate_value_uIcc (by rwa [uIcc_of_le hlr])).trans
    (by rw [uIcc_of_le hlr]))
  rintro _ ⟨t, ht, rfl⟩
  rcases hf.strictMonoOn_of_injOn_Icc' hlr hi with h | h
  · exact Icc_subset_uIcc ⟨h.monotoneOn (left_mem_Icc.2 hlr) ht ht.1,
      h.monotoneOn ht (right_mem_Icc.2 hlr) ht.2⟩
  · exact Icc_subset_uIcc' ⟨h.antitoneOn ht (right_mem_Icc.2 hlr) ht.2,
      h.antitoneOn (left_mem_Icc.2 hlr) ht ht.1⟩

variable {X : Type*} [MetricSpace X] {T : Set X} {α : Set X} {a b : X}

/-- The coordinate of an arc in a line near one of its points. -/
theorem exists_coordinate {γ ψ : ℝ → X} (hψ : ContinuousOn ψ (Icc 0 1)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hev : ∀ᶠ y in 𝓝[T] (γ 0), y ∈ γ '' Ioo (-1) 1) (hψT : ψ '' Icc 0 1 ⊆ T)
    (h0 : ψ s₀ = γ 0) :
    ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| ≤ η →
      ψ s ∈ γ '' Icc (-1) 1 := by
  have h : ∀ᶠ s in 𝓝[Icc 0 1] s₀, ψ s ∈ γ '' Icc (-1) 1 := by
    have ht : Tendsto ψ (𝓝[Icc 0 1] s₀) (𝓝[T] (γ 0)) := tendsto_nhdsWithin_iff.2
      ⟨h0 ▸ hψ s₀ hs₀, eventually_nhdsWithin_of_forall fun s hs => hψT (mem_image_of_mem ψ hs)⟩
    filter_upwards [ht.eventually hev] with s hs using image_mono Ioo_subset_Icc_self hs
  obtain ⟨η, hη, hη'⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 h
  exact ⟨η / 2, half_pos hη, fun s hs hd => hη' ⟨by rw [mem_ball, Real.dist_eq]; linarith, hs⟩⟩

/-- Near a point a locally line-like set is a short piece of the line through it. -/
theorem exists_nhds_short {γ : ℝ → X} (hγ : ContinuousOn γ (Icc (-1) 1))
    (hγi : InjOn γ (Icc (-1) 1)) (hev : ∀ᶠ y in 𝓝[T] (γ 0), y ∈ γ '' Ioo (-1) 1) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ y in 𝓝[T] (γ 0), y ∈ γ '' (Icc (-1) 1 ∩ Ioo (-η) η) := by
  have hK : IsCompact (γ '' (Icc (-1) 1 \ Ioo (-η) η)) :=
    (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hγ.mono sdiff_subset)
  have h0 : γ 0 ∉ γ '' (Icc (-1) 1 \ Ioo (-η) η) := by
    rintro ⟨t, ht, he⟩
    exact ht.2 (hγi ht.1 (by simp) he ▸ by simp [hη])
  filter_upwards [hev, mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds h0)]
    with y hy hy'
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨t, ⟨Ioo_subset_Icc_self ht, by_contra fun h =>
    hy' ⟨t, ⟨Ioo_subset_Icc_self ht, h⟩, rfl⟩⟩, rfl⟩

/-- **An arc fills a line about its inner points.** -/
theorem exists_nhds_subset_arc (hα : Jordan.IsArc α a b) (hαT : α ⊆ T) {x : X} (hx : x ∈ α)
    (hxa : x ≠ a) (hxb : x ≠ b) {γ : ℝ → X} (hγ : ContinuousOn γ (Icc (-1) 1))
    (hγi : InjOn γ (Icc (-1) 1)) (hγ0 : γ 0 = x)
    (hev : ∀ᶠ y in 𝓝[T] x, y ∈ γ '' Ioo (-1) 1) : ∀ᶠ y in 𝓝[T] x, y ∈ α := by
  obtain ⟨ψ, hψ, hψi, rfl, rfl, rfl⟩ := hα
  obtain ⟨s₀, hs₀, rfl⟩ := hx
  have h0 : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h => hxa (by rw [← h])
  have h1 : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h => hxb (by rw [h])
  obtain ⟨η₀, hη₀, hη₀'⟩ := exists_coordinate hψ hs₀ (hγ0.symm ▸ hev) hαT hγ0.symm
  set η := min η₀ (min s₀ (1 - s₀))
  have hη : 0 < η := lt_min hη₀ (lt_min h0 (by linarith))
  have hI : Icc (s₀ - η) (s₀ + η) ⊆ Icc 0 1 := Icc_subset_Icc
    (by linarith [(min_le_right η₀ (min s₀ (1 - s₀))).trans (min_le_left _ _)])
    (by linarith [(min_le_right η₀ (min s₀ (1 - s₀))).trans (min_le_right _ _)])
  have hin : ∀ s ∈ Icc (s₀ - η) (s₀ + η), ψ s ∈ γ '' Icc (-1) 1 := fun s hs =>
    hη₀' s (hI hs) ((abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (min_le_left _ _))
  set g := fun s => invFunOn γ (Icc (-1) 1) (ψ s)
  have hg : ContinuousOn g (Icc (s₀ - η) (s₀ + η)) :=
    (Jordan.continuousOn_invFunOn isCompact_Icc hγ hγi).comp (hψ.mono hI) hin
  have hgi : InjOn g (Icc (s₀ - η) (s₀ + η)) := fun s hs t ht e => hψi (hI hs) (hI ht) (by
    rw [← invFunOn_eq (hin s hs), ← invFunOn_eq (hin t ht)]
    exact congrArg γ e)
  have hg0 : g s₀ = 0 := by
    show invFunOn γ _ _ = _
    rw [← hγ0]
    exact hγi.leftInvOn_invFunOn (by simp)
  have hs : s₀ ∈ Icc (s₀ - η) (s₀ + η) := ⟨by linarith, by linarith⟩
  have himg := image_Icc_eq_uIcc (by linarith : s₀ - η ≤ s₀ + η) hg hgi
  obtain ⟨c, hc, hcsub⟩ : ∃ c > 0, Ioo (-c) c ⊆ g '' Icc (s₀ - η) (s₀ + η) := by
    have hne : ∀ s ∈ Icc (s₀ - η) (s₀ + η), s ≠ s₀ → g s ≠ 0 := fun s hs' hne e =>
      hne (hgi hs' hs (e.trans hg0.symm))
    have hl := hne _ (left_mem_Icc.2 (by linarith)) (by linarith)
    have hr := hne _ (right_mem_Icc.2 (by linarith)) (by linarith)
    have h0mem : (0 : ℝ) ∈ uIcc (g (s₀ - η)) (g (s₀ + η)) := himg ▸ ⟨s₀, hs, hg0⟩
    rw [himg, uIcc]
    rcases h0mem with ⟨h₁, h₂⟩
    have h₁' : min (g (s₀ - η)) (g (s₀ + η)) < 0 := lt_of_le_of_ne h₁ fun h =>
      (min_choice _ _).elim (fun e => hl (e.symm.trans h)) fun e => hr (e.symm.trans h)
    have h₂' : 0 < max (g (s₀ - η)) (g (s₀ + η)) := lt_of_le_of_ne h₂ fun h =>
      (max_choice _ _).elim (fun e => hl (e.symm.trans h.symm)) fun e => hr (e.symm.trans h.symm)
    refine ⟨_, lt_min (neg_pos.2 h₁') h₂', fun t ht => ?_⟩
    have hl' := min_le_left (-min (g (s₀ - η)) (g (s₀ + η))) (max (g (s₀ - η)) (g (s₀ + η)))
    have hr' := min_le_right (-min (g (s₀ - η)) (g (s₀ + η))) (max (g (s₀ - η)) (g (s₀ + η)))
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hshort := exists_nhds_short hγ hγi (hγ0.symm ▸ hev) hc
  rw [hγ0] at hshort
  filter_upwards [hshort] with y hy
  obtain ⟨t, ⟨ht, htc⟩, rfl⟩ := hy
  obtain ⟨s, hs', rfl⟩ := hcsub htc
  exact ⟨s, hI hs', (invFunOn_eq (hin s hs')).symm⟩

/-- **A branch beside the end of an arc.** In a set which is a line near the end, the points off
the arc near the end lie in a small connected set off the arc. -/
theorem exists_branch (hα : Jordan.IsArc α a b) (hαT : α ⊆ T) {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc (-1) 1)) (hγi : InjOn γ (Icc (-1) 1)) (hγ0 : γ 0 = a)
    (hγT : γ '' Icc (-1) 1 ⊆ T) (hev : ∀ᶠ y in 𝓝[T] a, y ∈ γ '' Ioo (-1) 1) {O : Set X}
    (hO : O ∈ 𝓝 a) :
    ∃ C : Set X, IsPreconnected C ∧ C.Nonempty ∧ C ⊆ (T \ α) ∩ O ∧
      ∀ᶠ y in 𝓝[T] a, y ∈ α ∨ y ∈ C := by
  obtain ⟨ψ, hψ, hψi, rfl, rfl, rfl⟩ := hα
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨η₀, hη₀, hη₀'⟩ := exists_coordinate hψ h00 (hγ0.symm ▸ hev) hαT hγ0.symm
  set η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ one_pos
  have hI : Icc 0 η ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (min_le_right _ _)
  have hin : ∀ s ∈ Icc 0 η, ψ s ∈ γ '' Icc (-1) 1 := fun s hs => hη₀' s (hI hs) (by
    rw [sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans (min_le_left _ _))
  set g := fun s => invFunOn γ (Icc (-1) 1) (ψ s)
  have hg : ContinuousOn g (Icc 0 η) :=
    (Jordan.continuousOn_invFunOn isCompact_Icc hγ hγi).comp (hψ.mono hI) hin
  have hgi : InjOn g (Icc 0 η) := fun s hs t ht e => hψi (hI hs) (hI ht) (by
    rw [← invFunOn_eq (hin s hs), ← invFunOn_eq (hin t ht)]
    exact congrArg γ e)
  have hg0 : g 0 = 0 := by
    show invFunOn γ _ _ = _
    rw [← hγ0]
    exact hγi.leftInvOn_invFunOn (by simp)
  have himg := image_Icc_eq_uIcc hη.le hg hgi
  rw [hg0] at himg
  have hc : g η ≠ 0 := fun e => hη.ne' (hgi (right_mem_Icc.2 hη.le) (left_mem_Icc.2 hη.le)
    (e.trans hg0.symm))
  -- the far part of the arc
  have hK : IsCompact (ψ '' Icc η 1) := isCompact_Icc.image_of_continuousOn
    (hψ.mono (Icc_subset_Icc_left hη.le))
  have hKa : ψ 0 ∉ ψ '' Icc η 1 := fun ⟨s, hs, e⟩ =>
    (hη.trans_le hs.1).ne' (hψi ⟨hη.le.trans hs.1, hs.2⟩ h00 e)
  have hnear : ∀ᶠ t in 𝓝[Icc (-1) 1] (0 : ℝ), γ t ∈ O ∩ (ψ '' Icc η 1)ᶜ := by
    have := (hγ 0 (by simp)).eventually (show O ∩ (ψ '' Icc η 1)ᶜ ∈ 𝓝 (γ 0) from
      hγ0.symm ▸ inter_mem hO (hK.isClosed.isOpen_compl.mem_nhds hKa))
    exact this
  obtain ⟨ε₀, hε₀, hε₀'⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 hnear
  set ε := min (min ε₀ 1) |g η|
  have hε : 0 < ε := lt_min (lt_min hε₀ one_pos) (abs_pos.2 hc)
  set I : Set ℝ := if 0 < g η then Ioo (-ε) 0 else Ioo 0 ε
  have hIsub : ∀ t ∈ I, t ∈ Icc (-1 : ℝ) 1 ∧ |t| < ε ∧ t ∉ uIcc 0 (g η) := by
    intro t ht
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    simp only [I] at ht
    split_ifs at ht with h
    · refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, abs_lt.2 ⟨ht.1, by linarith [ht.2]⟩,
        fun hu => ?_⟩
      rw [uIcc_of_le h.le] at hu
      linarith [hu.1, ht.2]
    · refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, abs_lt.2 ⟨by linarith [ht.1], ht.2⟩,
        fun hu => ?_⟩
      rw [uIcc_of_ge (not_lt.1 h)] at hu
      linarith [hu.2, ht.1]
  have hmem : ∀ t ∈ I, γ t ∈ O ∧ γ t ∉ ψ '' Icc 0 1 := by
    intro t ht
    obtain ⟨ht1, ht2, ht3⟩ := hIsub t ht
    obtain ⟨hO', hfar⟩ := hε₀' ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero]
      exact ht2.trans_le ((min_le_left _ _).trans (min_le_left _ _)), ht1⟩
    refine ⟨hO', fun ⟨s, hs, e⟩ => ?_⟩
    rcases le_total s η with h | h
    · refine ht3 (himg ▸ ⟨s, ⟨hs.1, h⟩, ?_⟩)
      show invFunOn γ _ _ = _
      rw [e]
      exact hγi.leftInvOn_invFunOn ht1
    · exact hfar ⟨s, ⟨h, hs.2⟩, e⟩
  refine ⟨γ '' I, IsPreconnected.image (by simp only [I]; split_ifs <;> exact isPreconnected_Ioo)
    γ (hγ.mono fun t ht => (hIsub t ht).1), Set.Nonempty.image _ (by
      simp only [I]; split_ifs <;> exact nonempty_Ioo.2 (by linarith)), ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨hγT (mem_image_of_mem γ (hIsub t ht).1), (hmem t ht).2⟩, (hmem t ht).1⟩
  · have hshort := exists_nhds_short hγ hγi (hγ0.symm ▸ hev) hε
    rw [hγ0] at hshort
    filter_upwards [hshort] with y hy
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hy
    by_cases htu : t ∈ uIcc 0 (g η)
    · obtain ⟨s, hs, rfl⟩ := himg.ge htu
      exact .inl ⟨s, hI hs, (invFunOn_eq (hin s hs)).symm⟩
    · refine .inr ⟨t, ?_, rfl⟩
      have hεc : ε ≤ |g η| := min_le_right _ _
      simp only [I]
      split_ifs with h
      · refine ⟨ht2.1, ?_⟩
        by_contra hn
        rw [abs_of_pos h] at hεc
        exact htu (by rw [uIcc_of_le h.le]; exact ⟨not_lt.1 hn, by linarith [ht2.2]⟩)
      · refine ⟨?_, ht2.2⟩
        by_contra hn
        rw [abs_of_nonpos (not_lt.1 h)] at hεc
        exact htu (by
          rw [uIcc_of_ge (not_lt.1 h)]; exact ⟨by linarith [ht2.1], not_lt.1 hn⟩)

end Manifold3.Hyperbolisation
