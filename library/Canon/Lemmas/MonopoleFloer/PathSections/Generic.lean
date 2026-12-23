/-
Generic sections over the slice with the zeros of a section over paths.
-/
import Canon.Lemmas.MonopoleFloer.Ball.PullBack
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.PathSections.Transverse
import Canon.Lemmas.MonopoleFloer.PathSections.Window
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Generic sections with the zeros of a section over paths

Let a section of the line bundle of a basepoint over the paths be transverse to zero on all moduli
spaces of trajectories.  Then there is a generic section over the slice at time zero which vanishes
on the same trajectories, as long as these lie in moduli spaces of dimension at most two.

The sections near the given one on the trajectories with a bounded rate are glued, and then changed
away from the zeros such that they are transverse on the moduli spaces of higher dimension too.

## Main result

* `MonopoleFloer.exists_isGenericSection_of_isPathSection`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Function

noncomputable section

namespace MonopoleFloer

section Glue

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (f : SmoothPartitionOfUnity ι 𝓘(ℝ, ℝ) ℝ univ)

/-- Smooth functions glued by a partition of unity of the values of a function. -/
private theorem contDiff_finsum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → ℝ} (hr : ContDiff ℝ ∞ r) {g : ι → E → V} (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    ContDiff ℝ ∞ fun x => ∑ᶠ i, f i (r x) • g i x := by
  refine contMDiff_iff_contDiff.1 (contMDiff_finsum (fun i => ?_) ?_)
  · exact (((f i).contMDiff.contDiff.comp hr).smul (hg i)).contMDiff
  · exact (f.locallyFinite.preimage_continuous hr.continuous).subset fun i x hx =>
      left_ne_zero_of_smul hx

/-- The derivative of functions glued by a partition of unity. -/
private theorem hasDerivAt_finsum_smul {U : ι → Set ℝ} (hU : ∀ i, IsOpen (U i))
    (hf : f.IsSubordinate U) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {g : ι → ℝ → V} {d : V}
    (hg : ∀ i, r 0 ∈ U i → g i 0 = 0 ∧ HasDerivAt (g i) d 0) :
    HasDerivAt (fun s => ∑ᶠ i, f i (r s) • g i s) d 0 := by
  obtain ⟨I, n, hn, hI, hsupp⟩ := f.locallyFinite.exists_finset_nhds_support_subset hf hU (r 0)
  have hr0 := mem_of_mem_nhds hn
  have h1 : (fun s => ∑ᶠ i, f i (r s) • g i s) =ᶠ[𝓝 0] fun s => ∑ i ∈ I, f i (r s) • g i s := by
    filter_upwards [hr.continuous.continuousAt.preimage_mem_nhds hn] with s hs
    exact finsum_eq_sum_of_support_subset _ fun i hi => hsupp _ hs (left_ne_zero_of_smul hi)
  have h2 : ∑ i ∈ I, f i (r 0) = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ (hsupp _ hr0)]
    exact f.sum_eq_one (mem_univ _)
  have h3 (i) (hi : i ∈ I) : HasDerivAt (fun s => f i (r s) • g i s) (f i (r 0) • d) 0 := by
    obtain ⟨h4, h5⟩ := hg i (mem_iInter₂.1 (hI hr0) i hi)
    refine HasDerivAt.congr_deriv (f := fun s => f i (r s) • g i s)
      ((((f i).contMDiff.contDiff.comp hr).differentiable (by simp) 0).hasDerivAt.smul h5) ?_
    simp [h4]
  refine ((HasDerivAt.fun_sum h3).congr_of_eventuallyEq h1).congr_deriv ?_
  rw [← Finset.sum_smul, h2, one_smul]

end Glue

open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot
  (isSmoothFamily_add isSmoothFamily_const isSmoothFamily_smul move_zero)

/-- Smooth functions of the points are smooth along lines. -/
private theorem contDiff_move {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : BlownUp Y → V}
    (hf : ∀ (k : ℕ) (F : (Fin k → ℝ) → BlownUp Y), IsSmoothPointFamily F →
      ContDiff ℝ ∞ fun x => f (F x)) {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor))
    {v : Tangent Y} (hv : IsSmoothField (v.1, v.2.2)) : ContDiff ℝ ∞ fun s : ℝ => f (c.move s v) :=
  (hf 1 (fun x => c.move (x 0) v) ⟨isSmoothFamily_add (isSmoothFamily_const hc) (isSmoothFamily_smul
    (isSmoothFamily_const hv) (contDiff_apply ℝ ℝ 0)), contDiff_const.add
      ((contDiff_apply ℝ ℝ 0).mul contDiff_const)⟩).comp (contDiff_pi.2 fun _ => contDiff_id)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) {U : Set (ℝ → BlownUp Y)} {p : Y}
  {S : (ℝ → BlownUp Y) → ℂ} (hS : IsPathSection he u U p S)
  (hU : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → γ ∈ U)
  (ht : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ →
    IsTransverseFunction he u q S γ)

include hu hu0 hq ha hS hU ht

/-- **A section over the slice near a section over paths**, on all trajectories in moduli spaces of
dimension at most two. -/
private theorem exists_isNearSection : ∃ n H, IsNearSection he u q p S univ n H := by
  choose n H hn using fun k : ℕ => exists_isNearSection_of_rate_le hu hu0 hq ha hS hU ht k
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ) isClosed_univ
    (fun k : ℕ => Ioo (-k : ℝ) k) (fun _ => isOpen_Ioo) fun x _ => by
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      exact mem_iUnion.2 ⟨k, abs_lt.1 hk⟩
  have hr {γ : ℝ → BlownUp Y} {k : ℕ} (h : f k (rate he u q (γ 0)) ≠ 0) :
      γ ∈ {γ | |rate he u q (γ 0)| ≤ k} := (abs_lt.2 (hf k (subset_tsupport _ h))).le
  refine ⟨fun c => ∑ᶠ k, f k (rate he u q c) • n k c, fun c => ∑ᶠ k, f k (rate he u q c) • H k c,
    (isBasepointSection_direction_iff he u).2 ⟨fun c g hg hc => ?_, fun k F hF => ?_⟩,
    fun {c g} hc hg => ?_, fun k F hF => ?_, fun hc => finsum_nonneg fun k =>
      smul_nonneg (f.nonneg _ _) ((hn k).nonneg hc), fun {c} hc h => ?_, fun {γ T} hT _ => ?_,
    fun {γ T} hT _ => ?_, fun {γ T v} hT _ h0 hv => ?_⟩
  · simp only [rate_gauge hu hu0 hq hg hc, (hn _).isBasepointSection.apply_gauge hg hc]
    rw [← smul_eq_mul, smul_finsum]
    exact finsum_congr fun k => (mul_smul_comm _ _ _).symm
  · exact contDiff_finsum_smul f (contDiff_rate_family hu hu0 hq hF.1 hF.2) fun i =>
      (hn i).isBasepointSection.2 k F hF
  · simp only [rate_gauge hu hu0 hq hg hc, (hn _).apply_gauge hc hg]
  · exact contDiff_finsum_smul f (contDiff_rate_family hu hu0 hq hF.1 hF.2) fun i =>
      (hn i).contDiff k F hF
  · by_contra hcon
    exact (f.finsum_smul_mem_convex (mem_univ (rate he u q c)) (g := fun k _ => H k c) (t := Ioi 0)
      (fun k _ => ((hn k).nonneg hc).lt_of_ne' fun h => hcon ((hn k).exists_of_eq_zero hc h))
      (convex_Ioi 0)).ne' h
  · exact mem_closedBall_iff_norm.1 (f.finsum_smul_mem_convex (mem_univ (rate he u q (γ 0)))
      (g := fun k _ => n k (γ 0)) (fun k hk =>
        mem_closedBall_iff_norm.2 ((hn k).norm_sub_le hT (hr hk))) (convex_closedBall _ _))
  · exact f.finsum_smul_mem_convex (mem_univ (rate he u q (γ 0))) (g := fun k _ => H k (γ 0))
      (t := Iic ‖S γ‖) (fun k hk => (hn k).le_norm hT (hr hk)) (convex_Iic _)
  · obtain ⟨a, b, h⟩ := hT.1
    have hc := (h.2.1 0).1
    refine (hasDerivAt_finsum_smul f (fun _ => isOpen_Ioo) hf (contDiff_move (fun k F hF =>
      contDiff_rate_family hu hu0 hq hF.1 hF.2) hc (hv.2.1.1.2 0).1) (fun k hk => ?_)).deriv
    simp only [move_zero, mem_Ioo] at hk
    have h2 := (hn k).norm_sub_le hT (abs_lt.2 hk).le
    rw [h0, norm_zero, zero_div, sub_zero, norm_le_zero_iff] at h2
    exact ⟨by rwa [move_zero], ((contDiff_move (hn k).isBasepointSection.2 hc
      (hv.2.1.1.2 0).1).differentiable (by simp) 0).hasDerivAt.congr_deriv
        ((hn k).sectionDeriv_eq hT (abs_lt.2 hk).le h0 hv)⟩

/-- **A generic section with the zeros of a section over paths** on the moduli spaces of dimension
at most two. -/
theorem exists_isGenericSection_of_isPathSection : ∃ σ, IsGenericSection he u q p σ ∧
    ∀ γ T, IsLowWithin he u q T γ → (σ (γ 0) = 0 ↔ S γ = 0) := by
  obtain ⟨n, H, hn⟩ := exists_isNearSection hu hu0 hq ha hS hU ht
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  obtain ⟨L, hL, hLc, C, hC⟩ := FurtherProofs.MonopoleKnot.SliceDatum.exists_surjective_sections
    ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩ p
  let h (c : BlownUp Y) : ℝ := H c ^ 2 / (1 + H c ^ 2)
  have h0 (c) : 0 < 1 + H c ^ 2 := by positivity
  have hs (κ) : IsBasepointSection e (direction he u) p fun c => n c + (h c • L c) κ := by
    refine (isBasepointSection_direction_iff he u).2 ⟨fun c g hg hc => ?_, fun k F hF => ?_⟩
    · have h1 := (hL κ).apply_gauge hg hc
      simp only [h, hn.apply_gauge hc hg, hn.isBasepointSection.apply_gauge hg hc, smul_apply, h1]
      rw [mul_add, mul_smul_comm]
    · have h1 := (hn.contDiff k F hF).pow 2
      exact (hn.isBasepointSection.2 k F hF).add
        ((h1.div (contDiff_const.add h1) fun _ => (h0 _).ne').smul ((hL κ).2 k F hF))
  obtain ⟨κ, hκ, hκt⟩ := exists_isTransverseFunction hu hu0 hq ha (S := fun γ => n (γ 0))
    (L := fun γ => h (γ 0) • L (γ 0)) (fun κ => (hs κ).isPathSection) (fun _ _ _ _ => mem_univ _)
    (ε := 1 / (2 * (|C| + 1))) (by positivity)
  refine ⟨_, ⟨hs κ, fun a b γ hγ' => ?_⟩, fun γ T hT => ?_⟩
  · by_cases hz : H (γ 0) = 0
    swap
    · exact hκt a b γ hγ' fun z => (hLc _ (hγ'.2.1 0) ((h (γ 0))⁻¹ • z)).imp fun κ hκ => by
        rw [smul_apply, hκ, smul_inv_smul₀ (div_ne_zero (pow_ne_zero 2 hz) (h0 _).ne')]
    obtain ⟨γ₁, T, hT, hS1, g, hg, hg1⟩ := hn.exists_of_eq_zero (hγ'.2.1 0) hz
    obtain ⟨a', b', hγ₁⟩ := hT.1
    obtain rfl := hγ'.eq_of_apply_zero_eq hu hu0 hq (hγ₁.gauge hu hu0 hq hg) hg1
    refine (hs κ).isPathSection.isTransverseFunction_gauge hu hu0 hq hγ₁ hg fun _ => ?_
    have key {A : Set (ℝ → Tangent Y)} (hAT : A ⊆ T) (hAS : IsTransverseFunctionAt he u q S A γ₁) :
        IsTransverseFunctionAt he u q (fun γ => n (γ 0) + (h (γ 0) • L (γ 0)) κ) A γ₁ := by
      intro z
      obtain ⟨v, hvA, hv, hv0, rfl⟩ := hAS z
      have h2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : BlownUp Y → V}
          (hf : ∀ (k : ℕ) (F : (Fin k → ℝ) → BlownUp Y), IsSmoothPointFamily F →
            ContDiff ℝ ∞ fun x => f (F x)) :=
        ((contDiff_move hf (hγ₁.2.1 0).1 (hv.1.2 0).1).differentiable (by simp) 0).hasDerivAt
      have h3 : H (γ₁ 0) = 0 := by
        have h4 := hn.le_norm hT (mem_univ γ₁)
        rw [hS1, norm_zero] at h4
        exact h4.antisymm (hn.nonneg (hγ₁.2.1 0))
      have h4 := (h2 hn.contDiff).pow 2
      have h5 := (h4.div (h4.const_add 1) (h0 _).ne').smul (h2 (f := fun c => L c κ) (hL κ).2)
      refine ⟨v, hvA, hv, hv0, ((h2 hn.isBasepointSection.2).add h5).deriv.trans ?_⟩
      simpa [move_zero, h3, sectionDeriv] using
        hn.sectionDeriv_eq hT (mem_univ γ₁) hS1 ⟨hAT hvA, hv, hv0⟩
    obtain ⟨h2, h3⟩ := ht a' b' γ₁ hγ₁ hS1
    obtain rfl | ⟨rfl, hr⟩ := hT.2.1
    · exact ⟨key subset_rfl h2, fun hr => key (subset_univ _) (h3 hr)⟩
    · have h4 := key subset_rfl (h3 hr)
      exact ⟨fun z => (h4 z).imp fun v hv => ⟨mem_univ _, hv.2⟩, fun _ => h4⟩
  · obtain ⟨a, b, hγ'⟩ := hT.1
    have hc := hγ'.2.1 0
    have h1 := hn.norm_sub_le hT (mem_univ γ)
    have h2 := hn.le_norm hT (mem_univ γ)
    have h3 : ‖(h (γ 0) • L (γ 0)) κ‖ ≤ ‖S γ‖ / 4 := by
      have h4 : h (γ 0) ≤ ‖S γ‖ / 2 := by
        rw [div_le_iff₀ (h0 _)]
        nlinarith [mul_nonneg (hn.nonneg hc) (sq_nonneg (H (γ 0) - 1)), sq_nonneg (H (γ 0))]
      rw [lt_div_iff₀ (by positivity)] at hκ
      have h5 : ‖L (γ 0) κ‖ ≤ 1 / 2 := ((L (γ 0)).le_of_opNorm_le ((hC _ hc).trans (le_abs_self C))
        κ).trans (by linarith [norm_nonneg κ])
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (h0 _).le)]
      linarith [mul_le_mul h4 h5 (norm_nonneg _) (by positivity)]
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · have h5 : S γ = -(n (γ 0) - S γ) - (h (γ 0) • L (γ 0)) κ := by linear_combination h4
      have h6 := (congrArg norm h5).trans_le (norm_sub_le _ _)
      rw [norm_neg] at h6
      exact norm_le_zero_iff.1 (by linarith)
    · simp only [h4, norm_zero, zero_div, sub_zero, norm_le_zero_iff] at h1 h3
      exact (congrArg₂ (· + ·) h1 h3).trans (add_zero 0)

end MonopoleFloer
