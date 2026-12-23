/-
Limits of integrals over configurations near a flat seam, stratum by stratum.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.LimitInduction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The strata of configurations at a flat seam

Configurations are tuples `z` of points of a space `X` with a height `l` and further parameters;
the seam is `l = 0`, and points may collapse only within their class `cls`.  The stratum of `z` has
the same points on the seam and the same collapsed pairs.  Relative to it a configuration has the
differences of these points to the point below the root of their block; they are the image of a
projection whose kernel is the stratum.  So, by induction on the codimension, integrals converge
near the seam when they do off it and their mass near every stratum, seen in these relative
coordinates, is negligible.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.seamSet`: the points on the seam.
* `QuantisationTheory.BVBFV.ClusterLimit.collapsedPairs`: the pairs of them that have collapsed.
* `QuantisationTheory.BVBFV.ClusterLimit.stratumRel`: the projection to the relative part.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.stratumRel_eq_zero_iff`: its kernel is the stratum.
* `QuantisationTheory.BVBFV.ClusterLimit.isLimitOn_of_seamStrata`: the induction over the strata.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Function
open scoped Topology

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {X E V Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Fintype V] {l : X →L[ℝ] ℝ} {e : X} {cls : V → Q}
  {z : (V → X) × E} {u v : V}

open Classical in
/-- The points of a configuration on the seam. -/
def seamSet (l : X →L[ℝ] ℝ) (z : (V → X) × E) : Finset V :=
  Finset.univ.filter fun v => l (z.1 v) = 0

open Classical in
/-- The pairs of distinct points on the seam of one class at one place. -/
def collapsedPairs (l : X →L[ℝ] ℝ) (cls : V → Q) (z : (V → X) × E) : Finset (V × V) :=
  Finset.univ.filter fun p =>
    p.1 ≠ p.2 ∧ l (z.1 p.1) = 0 ∧ l (z.1 p.2) = 0 ∧ cls p.1 = cls p.2 ∧ z.1 p.1 = z.1 p.2

/-- The root of the block of a point. -/
def blockRoot (cls : V → Q) (z : (V → X) × E) (v : V) : V :=
  Classical.choose (⟨v, rfl⟩ : ∃ u, (cls u, z.1 u) = (cls v, z.1 v))

open Classical in
/-- The part of a configuration relative to the stratum of `z`, the direction `e` having height
one. -/
def stratumRel (l : X →L[ℝ] ℝ) (e : X) (cls : V → Q) (z : (V → X) × E) :
    (V → X) × E →L[ℝ] (V → X) × E :=
  (ContinuousLinearMap.inl ℝ (V → X) E).comp
    ((ContinuousLinearMap.pi fun v => if v ∈ seamSet l z then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => X) v -
          (ContinuousLinearMap.id ℝ X - l.smulRight e).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => X) (blockRoot cls z v))
        else 0).comp
      (ContinuousLinearMap.fst ℝ (V → X) E))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_seamSet : v ∈ seamSet l z ↔ l (z.1 v) = 0 := by
  simp [seamSet]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_collapsedPairs {p : V × V} : p ∈ collapsedPairs l cls z ↔
    p.1 ≠ p.2 ∧ p.1 ∈ seamSet l z ∧ p.2 ∈ seamSet l z ∧ cls p.1 = cls p.2 ∧
      z.1 p.1 = z.1 p.2 := by
  simp [collapsedPairs, seamSet]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype V] in
theorem cls_blockRoot (v : V) :
    cls (blockRoot cls z v) = cls v ∧ z.1 (blockRoot cls z v) = z.1 v :=
  Prod.ext_iff.1 (Classical.choose_spec (⟨v, rfl⟩ : ∃ u, (cls u, z.1 u) = (cls v, z.1 v)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype V] in
/-- Points of one block have one root. -/
theorem blockRoot_congr (hc : cls u = cls v) (hp : z.1 u = z.1 v) :
    blockRoot cls z u = blockRoot cls z v := by
  simp only [blockRoot, hc, hp]

theorem stratumRel_apply (y : (V → X) × E) (v : V) [Decidable (v ∈ seamSet l z)] :
    (stratumRel l e cls z y).1 v = if v ∈ seamSet l z then
      y.1 v - (y.1 (blockRoot cls z v) - l (y.1 (blockRoot cls z v)) • e) else 0 := by
  split_ifs with h <;> simp [stratumRel, h]

theorem stratumRel_snd (y : (V → X) × E) : (stratumRel l e cls z y).2 = 0 := by
  simp [stratumRel]

theorem stratumRel_of_notMem (y : (V → X) × E) (hv : v ∉ seamSet l z) :
    (stratumRel l e cls z y).1 v = 0 := by
  classical
  rw [stratumRel_apply, if_neg hv]

/-- Heights of the points on the seam are relative. -/
theorem height_stratumRel (he : l e = 1) (y : (V → X) × E) (hv : v ∈ seamSet l z) :
    l ((stratumRel l e cls z y).1 v) = l (y.1 v) := by
  classical
  simp [stratumRel_apply, hv, he]

/-- Differences of collapsed points are relative. -/
theorem sub_stratumRel (y : (V → X) × E) (h : (u, v) ∈ collapsedPairs l cls z) :
    (stratumRel l e cls z y).1 u - (stratumRel l e cls z y).1 v = y.1 u - y.1 v := by
  classical
  obtain ⟨-, hu, hv, hc, hp⟩ := mem_collapsedPairs.1 h
  simp [stratumRel_apply, hu, hv, blockRoot_congr hc hp]

/-- The relative part is a projection. -/
theorem stratumRel_stratumRel (he : l e = 1) (y : (V → X) × E) :
    stratumRel l e cls z (stratumRel l e cls z y) = stratumRel l e cls z y := by
  classical
  refine Prod.ext (funext fun v => ?_) (by simp only [stratumRel_snd])
  rw [stratumRel_apply]
  split_ifs with hv
  · obtain ⟨hc, hp⟩ := cls_blockRoot (cls := cls) (z := z) v
    have hr : blockRoot cls z v ∈ seamSet l z := mem_seamSet.2 (hp ▸ mem_seamSet.1 hv)
    rw [height_stratumRel he y hr, stratumRel_apply y (blockRoot cls z v), if_pos hr,
      blockRoot_congr hc hp]
    abel
  · exact (stratumRel_of_notMem y hv).symm

/-- **The kernel is the stratum.** -/
theorem stratumRel_eq_zero_iff (he : l e = 1) (y : (V → X) × E) :
    stratumRel l e cls z y = 0 ↔ (∀ v ∈ seamSet l z, l (y.1 v) = 0) ∧
      ∀ p ∈ collapsedPairs l cls z, y.1 p.1 = y.1 p.2 := by
  classical
  refine ⟨fun h => ⟨fun v hv => ?_, fun p hp => ?_⟩,
    fun ⟨h1, h2⟩ => Prod.ext (funext fun v => ?_) (stratumRel_snd y)⟩
  · rw [← height_stratumRel he y hv, h]
    exact map_zero l
  · rw [← sub_eq_zero, ← sub_stratumRel (e := e) y hp, h]
    exact sub_self 0
  · rw [stratumRel_apply]
    split_ifs with hv
    · obtain ⟨hc, hp⟩ := cls_blockRoot (cls := cls) (z := z) v
      have hr : blockRoot cls z v ∈ seamSet l z := mem_seamSet.2 (hp ▸ mem_seamSet.1 hv)
      rw [h1 _ hr, zero_smul, sub_zero]
      rcases eq_or_ne (blockRoot cls z v) v with hrv | hrv
      · rw [hrv, sub_self]
        rfl
      · have h : y.1 (blockRoot cls z v) = y.1 v :=
          h2 (blockRoot cls z v, v) (mem_collapsedPairs.2 ⟨hrv, hr, hv, hc, hp⟩)
        rw [h, sub_self]
        rfl
    · rfl

/-- The height of a point on the seam is not zero on the relative parts. -/
theorem exists_height_stratumRel_ne_zero (he : l e = 1) (hv : v ∈ seamSet l z) :
    ∃ y, l ((stratumRel l e cls z y).1 v) ≠ 0 := by
  classical
  exact ⟨(Pi.single v e, 0), by simp [height_stratumRel he _ hv, he]⟩

omit [NormedSpace ℝ E] in
/-- Near a configuration there are no further points on the seam and no further collapsed
pairs. -/
theorem eventually_strata_subset (z : (V → X) × E) :
    ∀ᶠ w in 𝓝 z, seamSet l w ⊆ seamSet l z ∧ collapsedPairs l cls w ⊆ collapsedPairs l cls z := by
  have hl : ∀ v, Continuous fun w : (V → X) × E => l (w.1 v) := fun v =>
    l.continuous.comp ((continuous_apply v).comp continuous_fst)
  have h1 : ∀ v, ∀ᶠ w in 𝓝 z, v ∈ seamSet l w → v ∈ seamSet l z := fun v => by
    by_cases hv : v ∈ seamSet l z
    · exact Eventually.of_forall fun _ _ => hv
    · filter_upwards [(hl v).continuousAt.eventually_ne (mt mem_seamSet.2 hv)] with w hw h
      exact absurd (mem_seamSet.1 h) hw
  have h2 : ∀ p : V × V, ∀ᶠ w in 𝓝 z, cls p.1 = cls p.2 → w.1 p.1 = w.1 p.2 →
      z.1 p.1 = z.1 p.2 := fun p => by
    by_cases hp : z.1 p.1 = z.1 p.2
    · exact Eventually.of_forall fun _ _ _ => hp
    · have hd : Continuous fun w : (V → X) × E => w.1 p.1 - w.1 p.2 :=
        ((continuous_apply p.1).comp continuous_fst).sub
          ((continuous_apply p.2).comp continuous_fst)
      filter_upwards [hd.continuousAt.eventually_ne (sub_ne_zero.2 hp)] with w hw _ h
      exact absurd (sub_eq_zero.2 h) hw
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with w hs hp
  refine ⟨fun v hv => hs v hv, fun p hm => ?_⟩
  obtain ⟨hne, hu, hv, hc, he⟩ := mem_collapsedPairs.1 hm
  exact mem_collapsedPairs.2 ⟨hne, hs _ hu, hs _ hv, hc, hp p hc he⟩

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The induction over the strata.**  Limits of integrals hold on an open set `U` if they hold
off the seam and if near every stratum at the seam, seen at small radius in the relative
coordinates, the mass of the approximations is negligible. -/
theorem isLimitOn_of_seamStrata (μ : Measure ((V → X) × E)) [μ.IsAddHaarMeasure]
    (he : l e = 1) (cls : V → Q) {f : ℝ → (V → X) × E → ℝ} {f₀ : (V → X) × E → ℝ}
    (hf : ∀ᶠ h in 𝓝[>] 0, LocallyIntegrable (f h) μ) (hf₀ : LocallyIntegrable f₀ μ)
    {U : Set ((V → X) × E)} (hU : IsOpen U)
    (hoff : IsLimitOn μ f f₀ {z ∈ U | ∀ v, l (z.1 v) ≠ 0})
    (hneg : ∀ z ∈ U, (seamSet l z).Nonempty → ∃ Uz, IsOpen Uz ∧ z ∈ Uz ∧
      ∀ χ : (V → X) × E → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ Uz →
      ∀ θ : (V → X) × E → ℝ, Continuous θ → (∀ y, |θ y| ≤ 1) → (∀ y, 1 < ‖y‖ → θ y = 0) →
      ∀ ε, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
        |∫ w, χ w * θ (r⁻¹ • stratumRel l e cls z w) * f h w ∂μ| ≤ ε) :
    IsLimitOn μ f f₀ U := by
  set rank := fun z : (V → X) × E => (seamSet l z).card + (collapsedPairs l cls z).card
  have hopen : ∀ k, IsOpen {z | rank z ≤ k} := fun k => isOpen_iff_eventually.2 fun z hz =>
    (eventually_strata_subset z).mono fun w hw => le_trans
      (add_le_add (Finset.card_le_card hw.1) (Finset.card_le_card hw.2)) hz
  have hrank : ∀ z, rank z = 0 ↔ ∀ v, l (z.1 v) ≠ 0 := fun z => by
    constructor
    · intro h v hv
      exact Finset.notMem_empty v (Finset.card_eq_zero.1 (Nat.eq_zero_of_add_eq_zero_right h) ▸
        mem_seamSet.2 hv)
    · intro h
      have hs : seamSet l z = ∅ := Finset.eq_empty_of_forall_notMem fun v hv =>
        h v (mem_seamSet.1 hv)
      have hp : collapsedPairs l cls z = ∅ := Finset.eq_empty_of_forall_notMem fun p hp =>
        h p.1 (mem_seamSet.1 (mem_collapsedPairs.1 hp).2.1)
      simp [rank, hs, hp]
  refine isLimitOn_of_strata hf hf₀ hU rank hopen ?_ fun k z hz hk => ?_
  · convert hoff using 2
    ext w
    simp [hrank]
  have hne : (seamSet l z).Nonempty := by
    by_contra h
    refine Nat.succ_ne_zero k (hk.symm.trans ((hrank z).2 fun v hv => h ⟨v, mem_seamSet.2 hv⟩))
  obtain ⟨Uz, hUzo, hzUz, hUz⟩ := hneg z hz hne
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1
    (eventually_strata_subset (l := l) (cls := cls) z)
  refine ⟨Uz ∩ O, hUzo.inter hOo, ⟨hzUz, hzO⟩, fun χ hχ hc hsub ε hε => ?_⟩
  set R := stratumRel l e cls z
  set θ := fun y : (V → X) × E => max 0 (min 1 (2 - 2 * ‖y‖))
  have hθ : Continuous θ := by fun_prop
  have hθ1 : ∀ y, |θ y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hθ0 : ∀ y, 1 < ‖y‖ → θ y = 0 := fun y hy =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hθr : ∀ r : ℝ, Continuous fun w => θ (r⁻¹ • R w) := fun r =>
    hθ.comp ((R.continuous).const_smul r⁻¹)
  -- the limit has no mass at the stratum, a null set
  have hnull : ∀ᵐ w ∂μ, R w ≠ 0 := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨y, hy⟩ := exists_height_stratumRel_ne_zero (cls := cls) he hv
    have hker : LinearMap.ker (R : (V → X) × E →ₗ[ℝ] (V → X) × E) ≠ ⊤ := fun h => hy (by
      have h0 : R y = 0 := DFunLike.congr_fun (LinearMap.ker_eq_top.1 h) y
      simp [R, h0])
    rw [ae_iff]
    exact le_antisymm ((measure_mono fun w hw => by simpa using hw).trans_eq
      (Measure.addHaar_submodule μ _ hker)) bot_le
  have hlim : Tendsto (fun r : ℝ => ∫ w, χ w * θ (r⁻¹ • R w) * f₀ w ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have hi := integrable_mul_of_hasCompactSupport hf₀ hχ hc
    suffices h : Tendsto (fun r : ℝ => ∫ w, χ w * θ (r⁻¹ • R w) * f₀ w ∂μ) (𝓝[>] 0)
        (𝓝 (∫ _ : (V → X) × E, (0 : ℝ) ∂μ)) by simpa using h
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖χ w * f₀ w‖)
      (Eventually.of_forall fun r => (integrable_mul_of_hasCompactSupport hf₀
        (hχ.mul (hθr r)) hc.mul_right).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall fun w => ?_) hi.norm ?_
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hθ1 _)
    · filter_upwards [hnull] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 hw)] with r hr
      rw [hθ0 _ (by rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.1.le]
                    exact (one_lt_inv_mul₀ hr.1).2 hr.2), mul_zero, zero_mul]
  obtain ⟨r, ⟨hr, hr₀⟩, hrh⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (hlim.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hε)) |>.and
      (hUz χ hχ hc (hsub.trans inter_subset_left) θ hθ hθ1 hθ0 ε hε)).exists
  refine ⟨fun w => θ (r⁻¹ • R w), hθr r, fun w ⟨hwk, hwc⟩ => ?_,
    by simpa [Real.norm_eq_abs] using hr₀, hrh⟩
  obtain ⟨hs, hp⟩ := hO w (hsub hwc).2
  have hcard : (seamSet l w).card + (collapsedPairs l cls w).card =
      (seamSet l z).card + (collapsedPairs l cls z).card := hwk.trans hk.symm
  have hs' : seamSet l w = seamSet l z := Finset.eq_of_subset_of_card_le hs
    (by have := Finset.card_le_card hp; omega)
  have hp' : collapsedPairs l cls w = collapsedPairs l cls z := Finset.eq_of_subset_of_card_le hp
    (by have := Finset.card_le_card hs; omega)
  have h0 : R w = 0 := (stratumRel_eq_zero_iff he w).2
    ⟨fun v hv => mem_seamSet.1 (hs' ▸ hv), fun p hpp =>
      (mem_collapsedPairs.1 (hp' ▸ hpp)).2.2.2.2⟩
  have hcont : Continuous fun x => r⁻¹ • R x := R.continuous.const_smul r⁻¹
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    (show Metric.ball (0 : (V → X) × E) (1 / 2) ∈ 𝓝 (r⁻¹ • R w) by
      rw [h0, smul_zero]; exact Metric.ball_mem_nhds _ (by norm_num))] with x hx
  rw [mem_preimage, mem_ball_zero_iff] at hx
  simp only [θ]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

end QuantisationTheory.BVBFV.ClusterLimit

end
