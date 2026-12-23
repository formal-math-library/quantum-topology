/-
A flow across the boundary of a domain near a part where it is smooth.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Flows across a smooth part of a boundary

Near a closed set of points at which a set `P` is a smooth half-space its frontier has a regular
equation, which is positive inside of `P`.  It is a sum of the first coordinates of charts, weighted
by a partition of unity, and no differentials cancel since all charts agree about the sides.  Near a
compact set of such points a flow raises the equation at unit speed.

## Main definitions and results

* `Manifold.IsSmoothSideAt n P x`: the set `P` is a smooth half-space near `x`.
* `Manifold.exists_side_equation`: the equation.
* `Manifold.exists_flow_across_side`: the flow.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Near the point `x` the set `P` is a smooth half-space, with `x` on its boundary. -/
def IsSmoothSideAt (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (P : Set M) (x : M) : Prop :=
  ∃ φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, x ∈ φ.source ∧ φ x 0 = 0 ∧
    φ.IsImage P {v | 0 ≤ v 0}

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {P R : Set M}

/-- A closed set of points at which a set is a smooth half-space has an equation of the boundary
near it, positive inside of the set. -/
theorem exists_side_equation (hR : IsClosed R) (h : ∀ x ∈ R, IsSmoothSideAt n P x) :
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x ∈ R, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, (y ∈ P ↔ 0 ≤ f y) ∧ (y ∈ frontier P ↔ f y = 0) := by
  choose φ hφ hxφ h0 hP using fun x : R => h x x.2
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) hR (fun x => (φ x).source)
    (fun x => (φ x).open_source) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxφ _⟩
  have hs : ∀ i y, ρ i y ≠ 0 → y ∈ (φ i).source := fun i y hy => hρ i (subset_tsupport _ hy)
  have hfr : ∀ i, ∀ y ∈ (φ i).source, y ∈ frontier P ↔ φ i y 0 = 0 := fun i y hy => by
    have := (hP i).frontier hy
    rw [frontier_halfSpace] at this
    exact this.symm.trans (by simp [eq_comm])
  let f : M → ℝ := fun y => ∑ᶠ i, ρ i y • φ i y 0
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := by
    refine ρ.contMDiff_finsum_smul fun i y hy => ?_
    have h1 := contMDiffAt_of_mem_maximalAtlas (hφ i) (hρ i hy)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff.contMDiff.contMDiffAt.comp y h1
  have hfin : ∀ y, (Function.support fun i => ρ i y • φ i y 0).Finite := fun y =>
    (ρ.locallyFinite.point_finite y).subset fun i hi hi' => hi (by simp [hi'])
  -- a lower bound inside of the set, an upper bound outside of it
  have hle : ∀ i y, y ∈ P → ρ i y * φ i y 0 ≤ f y := fun i y hy => by
    refine single_le_finsum (f := fun i => ρ i y • φ i y 0) i (hfin y) fun j => ?_
    by_cases hj : ρ j y = 0
    · simp [hj]
    · exact mul_nonneg (ρ.nonneg j y) ((hP j (hs j y hj)).2 hy)
  have hge : ∀ i y, y ∉ P → f y ≤ ρ i y * φ i y 0 := fun i y hy => by
    have := single_le_finsum (f := fun i => -(ρ i y • φ i y 0)) i
      ((hfin y).subset fun j hj hj' => hj (neg_eq_zero.2 hj')) fun j => ?_
    · simp only [finsum_neg_distrib] at this
      exact neg_le_neg_iff.1 this
    · by_cases hj : ρ j y = 0
      · simp [hj]
      · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg j y)
          (not_le.1 fun h' => hy ((hP j (hs j y hj)).1 h')).le)
  have hzero : ∀ y ∈ frontier P, f y = 0 := fun y hy => finsum_eq_zero_of_forall_eq_zero fun i => by
    by_cases hi : ρ i y = 0
    · simp [hi]
    · simp [(hfr i y (hs i y hi)).1 hy]
  refine ⟨f, hf, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem hx
  have hxi := hs i x hi.ne'
  have hpos : ∀ᶠ y in 𝓝 x, 0 < ρ i y :=
    (ρ i).2.continuous.continuousAt.eventually (lt_mem_nhds hi)
  refine ⟨fun hd => ?_, ?_⟩
  · -- along the chart line the equation grows at a positive speed
    have hx0 : φ i x 0 = 0 := (hfr i x hxi).1 ((hfr ⟨x, hx⟩ x (hxφ _)).2 (h0 ⟨x, hx⟩))
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => φ i x + t • EuclideanSpace.single 0 1
    have hγ0 : γ 0 = φ i x := by simp [γ]
    have hγ : HasDerivAt γ (EuclideanSpace.single 0 1) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin n) (1 : ℝ))).const_add (φ i x)
      rwa [one_smul] at this
    have hg : HasFDerivAt (f ∘ (φ i).symm) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (γ 0) := by
      rw [hγ0]
      have h1 := contMDiffAt_symm_of_mem_maximalAtlas (hφ i) ((φ i).map_source hxi)
      have h2 := (hf ((φ i).symm (φ i x))).mdifferentiableAt (by simp)
      have h3 := h2.hasMFDerivAt.comp (φ i x) (h1.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [(φ i).left_inv hxi, hd] at h3
      exact hasMFDerivAt_iff_hasFDerivAt.1 (h3.congr_mfderiv (ContinuousLinearMap.zero_comp _))
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hg.comp_hasDerivAt (0 : ℝ) hγ).hasDerivWithinAt
    have hx' : (φ i).symm (γ 0) = x := by rw [hγ0, (φ i).left_inv hxi]
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ρ i x / 2 ≤ slope ((f ∘ (φ i).symm) ∘ γ) 0 t := by
      have hc : ContinuousAt (fun t => (φ i).symm (γ t)) 0 :=
        ContinuousAt.comp (by rw [hγ0]; exact (φ i).continuousAt_symm ((φ i).map_source hxi))
          hγ.continuousAt
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ρ i x / 2 < ρ i ((φ i).symm (γ t)) :=
        ((ρ i).2.continuous.continuousAt.comp hc).eventually
          (lt_mem_nhds (by rw [Function.comp_apply, hx']; exact half_lt_self hi))
      have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ (φ i).target :=
        hγ.continuousAt.eventually ((φ i).open_target.mem_nhds (by
          rw [hγ0]; exact (φ i).map_source hxi))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2]
        with t ht h1 h2
      have hγt : γ t 0 = t := by simp [γ, hx0]
      have h3 := (φ i).right_inv h2
      have hP' : (φ i).symm (γ t) ∈ P := (hP i ((φ i).map_target h2)).1 (by
        rw [h3]; exact (le_of_lt ht).trans_eq hγt.symm)
      have h4 := hle i _ hP'
      rw [h3, hγt] at h4
      have h5 : f ((φ i).symm (γ 0)) = 0 := by rw [hx']; exact hzero x ((hfr i x hxi).2 hx0)
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, Function.comp_apply,
        Function.comp_apply, h5, sub_zero, sub_zero, le_div_iff₀ ht]
      exact (mul_le_mul_of_nonneg_right h1.le (le_of_lt ht)).trans h4
    have := ge_of_tendsto hslope hev
    rw [zero_apply] at this
    linarith
  · filter_upwards [hpos, (φ i).open_source.mem_nhds hxi] with y hy hyi
    have h1 := hP i hyi
    have h2 := hfr i y hyi
    by_cases hyP : y ∈ P
    · refine ⟨iff_of_true hyP (le_trans (mul_nonneg hy.le (h1.2 hyP)) (hle i y hyP)),
        hzero y, fun h' => h2.2 ?_⟩
      have h3 := hle i y hyP
      rw [h'] at h3
      exact le_antisymm (nonpos_of_mul_nonpos_right h3 hy) (h1.2 hyP)
    · have h3 : f y < 0 := (hge i y hyP).trans_lt
        (mul_neg_of_pos_of_neg hy (not_le.1 fun h' => hyP (h1.1 h')))
      exact ⟨iff_of_false hyP h3.not_ge, hzero y, fun h' => absurd h' h3.ne⟩

/-- **The flow across a smooth side.**  Near a compact set of points at which a set is a smooth
half-space a flow raises an equation of the boundary at unit speed. -/
theorem exists_flow_across_side (hR : IsCompact R) (h : ∀ x ∈ R, IsSmoothSideAt n P x) :
    ∃ (f : M → ℝ) (Θ : ℝ → M → M) (O : Set M) (ε : ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ IsOpen O ∧ R ⊆ O ∧ 0 < ε ∧
      ∀ x ∈ O, ∀ s, |s| < ε → f (Θ s x) = f x + s ∧ (Θ s x ∈ P ↔ 0 ≤ f x + s) ∧
        (Θ s x ∈ frontier P ↔ f x + s = 0) := by
  obtain ⟨f, hf, hfR⟩ := exists_side_equation hR.isClosed h
  have : LocallyCompactSpace M := locallyCompact_of_finiteDimensional (𝓡 n)
  set W : Set M := {x | mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0} ∩
    {x | ∀ᶠ y in 𝓝 x, (y ∈ P ↔ 0 ≤ f y) ∧ (y ∈ frontier P ↔ f y = 0)} with hW
  have hWo : IsOpen W := (isOpen_setOf_mfderiv_ne_zero hf).inter isOpen_setOfPred_eventually_nhds
  obtain ⟨N, hN, hRN, hNW⟩ := exists_compact_between hR hWo hfR
  obtain ⟨N', hN', hRN', hNN'⟩ := exists_compact_between hR isOpen_interior hRN
  obtain ⟨Y, hY, hY1⟩ := exists_field_mfderiv_eq_one hf hN.isClosed fun x hx => (hNW hx).1
  obtain ⟨L, hL, hNL, -⟩ := exists_compact_between hN isOpen_univ (subset_univ N)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 n) (n := ⊤)
    isOpen_interior.isClosed_compl hN.isClosed (disjoint_compl_left_iff_subset.2 hNL)
  have hχL : ∀ x, x ∉ L → χ x • Y x = 0 := fun x hx => by
    rw [hχ0 fun hx' => hx (interior_subset hx'), Pi.zero_apply, zero_smul]
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -⟩ := exists_contMDiff_flow (χ.contMDiff.smul_section hY) hL
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hχL
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    hN' (isOpen_interior.preimage hΘ.continuous) (n := (fun p : ℝ × M => Θ p.1 p.2) ⁻¹' interior N)
    (by
      rintro ⟨t, x⟩ ⟨rfl, hx⟩
      show Θ 0 x ∈ interior N
      rw [hΘ0]
      exact hNN' hx)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
  have hin : ∀ x ∈ interior N', ∀ s, |s| < ε → Θ s x ∈ interior N := fun x hx s hs =>
    huv (show (s, x) ∈ u ×ˢ v from ⟨hεu (by simpa using hs), hv (interior_subset hx)⟩)
  refine ⟨f, Θ, interior N', ε, hf, hΘ, hΘ0, hΘadd, isOpen_interior, hRN', hε, fun x hx s hs => ?_⟩
  have hfs : f (Θ s x) = f x + s := by
    have hd : ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun t => f (Θ t x) - t) 0 t := fun t ht => by
      have h1 := hasDerivAt_comp_of_hasMFDerivAt ((hf _).mdifferentiableAt (by simp)) (hΘc x t)
      have h2 := interior_subset (hin x hx t (abs_lt.2 ht))
      have h3 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (Θ t x) (χ (Θ t x) • Y (Θ t x)) = (1 : ℝ) := by
        rw [hχ1 h2, Pi.one_apply, one_smul]
        exact hY1 _ h2
      exact ((h1.congr_deriv h3).sub (hasDerivAt_id t)).congr_deriv (sub_self _)
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) (abs_lt.1 hs) (abs_lt.1 (by rwa [abs_zero] : |(0 : ℝ)| < ε))
    simp only [hΘ0] at this
    linarith
  have hsW := (hNW (interior_subset (hin x hx s hs))).2.self_of_nhds
  rw [hfs] at hsW
  exact ⟨hfs, hsW⟩

end Manifold
