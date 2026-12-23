/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.ClosedPicture
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Analysis.PeriodicExtension

/-!
# The closed picture of a family which moves in one fibre chart

A smooth family of core systems which moves only over a disc of the base chart of a fibre chart
is shown, over a larger disc, by a smooth family of systems of closed plane curves: over the
larger disc the plane curves are the shadows of the cores read in the chart, the other
parameters are mapped outside this disc, the stationary parameters have a picture which does not
depend on the time, and at the time `0` the picture is in general position outside the smaller
disc.

## Main results

* `Skein.Fibred.IsLocalCoreFamily.isRegularOver_compl`: a family which moves only over a disc
  and has regular shadows over the complement of the disc at one time has them at every time;
* `Skein.Fibred.IsLocalCoreFamily.exists_closedPicture_of_static`: a closed picture of the
  system at the time `0` extends to a closed picture of the family;
* `Skein.Fibred.IsLocalCoreFamily.exists_closedPicture`: the closed picture of the family.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-! ## The parameters outside the disc are stationary -/

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A parameter whose point does not lie over the disc at some time is stationary. -/
theorem IsLocalCoreFamily.eq_of_notMem {r : ℝ} {n : ℕ} {C : ℝ → Fin n → ℝ → M}
    (hloc : IsLocalCoreFamily p e r C) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {i : Fin n} {s : ℝ}
    (h : p (C v i s) ∉ e.symm '' closedBall 0 r) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    C w i s = C v i s := by
  rcases hloc i s with h1 | h2
  · rw [h1 w hw, h1 v hv]
  · exact absurd (h2 v hv) h

/-- Near a parameter whose point does not lie over the disc at some time the curves of all times
agree. -/
theorem IsLocalCoreFamily.eventuallyEq_of_notMem [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ} {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C)
    (hloc : IsLocalCoreFamily p e r C) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {i : Fin n} {s : ℝ}
    (h : p (C v i s) ∉ e.symm '' closedBall 0 r) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    C w i =ᶠ[𝓝 s] C v i := by
  have hcl : IsClosed (e.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    (hψ.isCompact_symm_image (isCompact_closedBall 0 r)).isClosed
  have hcont : Continuous fun s => p (C v i s) :=
    hp.continuous_comp ((hC.2 v hv).1 i).continuous ((hC.2 v hv).2.2.2.2 i)
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds h)] with s' hs'
  exact hloc.eq_of_notMem hv hs' hw

/-- **A family which moves only over a disc has regular shadows outside it at all times, if it
has them at one time.** -/
theorem IsLocalCoreFamily.isRegularOver_compl [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ} {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C)
    (hloc : IsLocalCoreFamily p e r C) {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (hreg : IsRegularOver o p (C u) (e.symm '' closedBall 0 r)ᶜ) :
    IsRegularOver o p (C u') (e.symm '' closedBall 0 r)ᶜ := by
  have hst : ∀ i s, p (C u' i s) ∈ (e.symm '' closedBall 0 r)ᶜ → C u i s = C u' i s :=
    fun i s h => hloc.eq_of_notMem hu' h hu
  have hd : ∀ (e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) i s,
      p (C u' i s) ∈ (e.symm '' closedBall 0 r)ᶜ →
      deriv (fun s => e' (p (C u i s))) s = deriv (fun s => e' (p (C u' i s))) s := by
    intro e' i s h
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hloc.eventuallyEq_of_notMem hp hψ hC hu' h hu] with s' hs'
    rw [hs']
  refine ⟨fun e' ψ' h' i s hQ hsrc => ?_, fun e' ψ' h' i j s s' hQ hsrc heq hne => ?_,
    fun i j k s s' s'' hQ h1 h2 => ?_⟩
  · rw [← hd e' i s hQ]
    have e1 := hst i s hQ
    exact hreg.1 e' ψ' h' i s (by rw [e1]; exact hQ) (by rw [e1]; exact hsrc)
  · have hQ' : p (C u' j s') ∈ (e.symm '' closedBall 0 r)ᶜ := by rw [← heq]; exact hQ
    rw [← hd e' i s hQ, ← hd e' j s' hQ']
    have e1 := hst i s hQ
    have e2 := hst j s' hQ'
    exact hreg.2.1 e' ψ' h' i j s s' (by rw [e1]; exact hQ) (by rw [e1]; exact hsrc)
      (by rw [e1, e2]; exact heq) hne
  · have hQ' : p (C u' j s') ∈ (e.symm '' closedBall 0 r)ᶜ := by rw [← h1]; exact hQ
    have hQ'' : p (C u' k s'') ∈ (e.symm '' closedBall 0 r)ᶜ := by rw [← h2]; exact hQ'
    have e1 := hst i s hQ
    have e2 := hst j s' hQ'
    have e3 := hst k s'' hQ''
    exact hreg.2.2 i j k s s' s'' (by rw [e1]; exact hQ) (by rw [e1, e2]; exact h1)
      (by rw [e2, e3]; exact h2)

/-! ## One component -/

/-- **The closed picture of one moving curve.**  Let `c u`, `0 ≤ u ≤ 1`, be a smooth family of
closed curves of period `1` in the interior of `M`, every parameter of which is stationary or
has its point over the closed disc of radius `r ≥ 0` of the base chart of a fibre chart at all
times, and let `σ` be a smooth closed plane curve of period `1` which is the shadow of `c 0`,
read in the chart, at the parameters whose point lies over the closed disc of radius `ρ > r`,
and is outside this disc at the other parameters.  Then there is a smooth function `k (u, s)` of
period `1` in `s` such that for `0 ≤ u ≤ 1` the curve `k (u, ·)` has the same two properties for
the curve `c u`, agrees with `σ` at the stationary parameters, and `k (0, ·) = σ`. -/
theorem IsFibreChart.exists_closedPicture_curve (hψ : IsFibreChart o p e ψ) {c : ℝ → ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => c q.1 q.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, c u (s + 1) = c u s)
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, I.IsInteriorPoint (c u s)) {r ρ : ℝ}
    (hloc : ∀ s, (∀ u ∈ Icc (0 : ℝ) 1, c u s = c 0 s) ∨
      ∀ u ∈ Icc (0 : ℝ) 1, p (c u s) ∈ e.symm '' closedBall 0 r)
    (h0r : 0 ≤ r) (hρ : r < ρ) {σ : ℝ → EuclideanSpace ℝ (Fin 2)} (hσs : ContDiff ℝ ∞ σ)
    (hσp : ∀ s, σ (s + 1) = σ s)
    (hσin : ∀ s, p (c 0 s) ∈ e.symm '' closedBall 0 ρ → σ s = e (p (c 0 s)))
    (hσout : ∀ s, p (c 0 s) ∉ e.symm '' closedBall 0 ρ → ρ < ‖σ s‖) :
    ∃ k : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ k ∧
      (∀ u s, k (u, s + 1) = k (u, s)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s, p (c u s) ∈ e.symm '' closedBall 0 ρ →
        k (u, s) = e (p (c u s))) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s, p (c u s) ∉ e.symm '' closedBall 0 ρ → ρ < ‖k (u, s)‖) ∧
      (∀ s, (∀ v ∈ Icc (0 : ℝ) 1, c v s = c 0 s) → ∀ u ∈ Icc (0 : ℝ) 1, k (u, s) = σ s) ∧
      ∀ s, k (0, s) = σ s := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- two radii between `r` and `ρ`
  set d : ℝ := (ρ - r) / 4 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set r₁ : ℝ := r + d with hr₁
  set r₂ : ℝ := r + 2 * d with hr₂
  have h12 : r₁ < r₂ := by rw [hr₁, hr₂]; linarith
  have h1pos : 0 < r₁ := by rw [hr₁]; linarith
  have h2ρ : r₂ < ρ := by rw [hr₂, hd]; linarith
  have hsq : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  -- the weight of the moving part, a function of the static picture
  set ν : ℝ → ℝ := fun s => Real.smoothTransition ((r₂ ^ 2 - ‖σ s‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))
    with hν
  have hνs : ContDiff ℝ ∞ ν :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (hσs.norm_sq ℝ)).div_const _)
  have hν1 : ∀ s, ‖σ s‖ ≤ r₁ → ν s = 1 := by
    intro s hs
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ hsq]
    nlinarith [norm_nonneg (σ s)]
  have hν0 : ∀ s, r₂ ≤ ‖σ s‖ → ν s = 0 := by
    intro s hs
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hsq.le)
    nlinarith [norm_nonneg (σ s)]
  have hνp : ∀ s, ν (s + 1) = ν s := fun s => by simp only [hν, hσp s]
  -- the shadows read in the chart, where the curves are in the chart
  set Ω : Set (ℝ × ℝ) := {q | c q.1 q.2 ∈ range ψ} with hΩ
  have hΩo : IsOpen Ω := hψ.isOpen_range.preimage hc.continuous
  set Rr : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun q => Reidemeister.shadowL (fibreInv ψ (c q.1 q.2)) with hRr
  have hRrs : ∀ q ∈ Ω, ContDiffAt ℝ ∞ Rr q := by
    intro q hq
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun q : ℝ × ℝ => fibreInv ψ (c q.1 q.2)) q :=
      (hψ.contMDiffAt_fibreInv hq).comp q (hc q)
    exact Reidemeister.shadowL.contDiff.contDiffAt.comp q (contMDiffAt_iff_contDiffAt.1 h1)
  have hsrc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, p (c 0 s) ∈ e.source → p (c u s) ∈ e.source := by
    intro u hu s hs
    rcases hloc s with h1 | h2
    · rw [h1 u hu]; exact hs
    · exact (hψ.mem_symm_image_iff.1 (h2 u hu)).1
  have hkey : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, ‖σ s‖ ≤ r₂ →
      p (c 0 s) ∈ e.symm '' closedBall 0 ρ ∧ (u, s) ∈ Ω ∧ Rr (u, s) = e (p (c u s)) := by
    intro u hu s hs
    have h1 : p (c 0 s) ∈ e.symm '' closedBall 0 ρ := by
      by_contra hcon
      linarith [hσout s hcon]
    have h2 : c u s ∈ range ψ :=
      hψ.mem_range _ (hint u hu s) (hsrc u hu s (hψ.mem_symm_image_iff.1 h1).1)
    exact ⟨h1, h2, (hψ.chart_proj_fibreInv h2).symm⟩
  -- a neighbourhood of the times `[0, 1]` on which the moving part is defined
  set Z : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ ({s | ‖σ s‖ ≤ r₂} ∩ Icc (-1 : ℝ) 2) with hZ
  have hcl : IsClosed {s | ‖σ s‖ ≤ r₂} := isClosed_le hσs.continuous.norm continuous_const
  have hZc : IsCompact Z := isCompact_Icc.prod (isCompact_Icc.inter_left hcl)
  have hZΩ : Z ⊆ Ω := fun q hq => (hkey q.1 hq.1 q.2 hq.2.1).2.1
  obtain ⟨ε, hε, hthick⟩ := hZc.exists_thickening_subset_open hΩo hZΩ
  set ζ : ℝ → ℝ := fun u => Real.smoothTransition ((2 * u + ε) / ε) *
    Real.smoothTransition ((2 * (1 - u) + ε) / ε) with hζ
  have hζs : ContDiff ℝ ∞ ζ :=
    (Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).add
      contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp (((contDiff_const.mul
      (contDiff_const.sub contDiff_id)).add contDiff_const).div_const _))
  have hζ1 : ∀ u ∈ Icc (0 : ℝ) 1, ζ u = 1 := by
    intro u hu
    have e1 : Real.smoothTransition ((2 * u + ε) / ε) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith [hu.1])
    have e2 : Real.smoothTransition ((2 * (1 - u) + ε) / ε) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith [hu.2])
    simp only [hζ, e1, e2, mul_one]
  have hζ0 : ∀ u, ζ u ≠ 0 → u ∈ Icc (-(ε / 2)) (1 + ε / 2) := by
    intro u hu
    constructor
    · by_contra hcon
      refine hu ?_
      have e1 : Real.smoothTransition ((2 * u + ε) / ε) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 hcon]) hε.le)
      simp only [hζ, e1, zero_mul]
    · by_contra hcon
      refine hu ?_
      have e2 : Real.smoothTransition ((2 * (1 - u) + ε) / ε) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 hcon]) hε.le)
      simp only [hζ, e2, mul_zero]
  set T : Set (ℝ × ℝ) := Icc (-(ε / 2)) (1 + ε / 2) ×ˢ {s | ‖σ s‖ ≤ r₂} with hT
  have hTcl : IsClosed T := isClosed_Icc.prod hcl
  have hTΩ : ∀ u s, s ∈ Ioo (-1 : ℝ) 2 → (u, s) ∈ T → (u, s) ∈ Ω := by
    intro u s hs hq
    refine hthick (Metric.mem_thickening_iff.2 ⟨(max 0 (min u 1), s), ⟨⟨le_max_left _ _,
      max_le zero_le_one (min_le_right _ _)⟩, hq.2, ⟨hs.1.le, hs.2.le⟩⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    have h1 : -(ε / 2) ≤ u := hq.1.1
    have h2 : u ≤ 1 + ε / 2 := hq.1.2
    rcases le_total u 0 with h3 | h3
    · rw [min_eq_left (h3.trans zero_le_one), max_eq_left h3, abs_lt]
      constructor <;> linarith
    · rcases le_total u 1 with h4 | h4
      · rw [min_eq_left h4, max_eq_right h3, sub_self, abs_zero]
        exact hε
      · rw [min_eq_right h4, max_eq_right zero_le_one, abs_lt]
        constructor <;> linarith
  -- the blended function
  set kraw : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun q => σ q.2 + (ζ q.1 * ν q.2) • (Rr q - σ q.2) with hkraw
  have hσ2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.2 := hσs.comp contDiff_snd
  have hsm : ∀ u s, s ∈ Ioo (-1 : ℝ) 2 → ContDiffAt ℝ ∞ kraw (u, s) := by
    intro u s hs
    by_cases hq : (u, s) ∈ T
    · exact hσ2.contDiffAt.add (((hζs.comp contDiff_fst).mul
        (hνs.comp contDiff_snd)).contDiffAt.smul
        ((hRrs _ (hTΩ u s hs hq)).sub hσ2.contDiffAt))
    · have hev : kraw =ᶠ[𝓝 (u, s)] fun q => σ q.2 := by
        filter_upwards [hTcl.isOpen_compl.mem_nhds hq] with q hq'
        have h0 : ζ q.1 * ν q.2 = 0 := by
          by_contra hne
          refine hq' ⟨hζ0 q.1 (left_ne_zero_of_mul hne), ?_⟩
          by_contra hcon
          exact right_ne_zero_of_mul hne (hν0 q.2 (not_le.1 hcon).le)
        simp only [hkraw, h0, zero_smul, add_zero]
      exact hσ2.contDiffAt.congr_of_eventuallyEq hev
  obtain ⟨k, hks, hkp, hkeq⟩ := PeriodicExtension.exists_contDiff_periodic hsm
  -- at the times of `[0, 1]` the blended function is periodic
  have hk : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, k (u, s) = σ s + ν s • (Rr (u, s) - σ s) := by
    intro u hu s
    have hperraw : ∀ s, kraw (u, s + 1) = kraw (u, s) := by
      intro s
      have e1 : Rr (u, s + 1) = Rr (u, s) := by simp only [hRr, hper u hu s]
      simp only [hkraw, hσp s, hνp s, e1]
    rw [hkeq u hperraw s]
    simp only [hkraw, hζ1 u hu, one_mul]
  -- the picture at the parameters in the disc of radius `r₂`, and at the stationary ones
  have hstat : ∀ s, (∀ v ∈ Icc (0 : ℝ) 1, c v s = c 0 s) → ∀ u ∈ Icc (0 : ℝ) 1,
      k (u, s) = σ s := by
    intro s hs u hu
    rw [hk u hu s]
    rcases le_or_gt (‖σ s‖) r₂ with h1 | h1
    · obtain ⟨k1, -, k3⟩ := hkey u hu s h1
      rw [k3, hs u hu, ← hσin s k1, sub_self, smul_zero, add_zero]
    · rw [hν0 s h1.le, zero_smul, add_zero]
  refine ⟨k, hks, hkp, fun u hu s hs => ?_, fun u hu s hs => ?_, hstat,
    fun s => ?_⟩
  · rcases hloc s with h1 | h2
    · rw [hstat s h1 u hu, h1 u hu]
      exact hσin s (by rw [← h1 u hu]; exact hs)
    · have k1 : p (c 0 s) ∈ e.symm '' closedBall 0 ρ :=
        image_mono (closedBall_subset_closedBall hρ.le) (h2 0 h01)
      have k2 : ‖σ s‖ ≤ r₁ := by
        rw [hσin s k1]
        have k3 := mem_closedBall_zero_iff.1 (hψ.mem_symm_image_iff.1 (h2 0 h01)).2
        rw [hr₁]
        linarith
      rw [hk u hu s, hν1 s k2, one_smul, add_sub_cancel, (hkey u hu s (k2.trans h12.le)).2.2]
  · rcases hloc s with h1 | h2
    · rw [hstat s h1 u hu]
      exact hσout s (by rw [← h1 u hu]; exact hs)
    · exact absurd (image_mono (closedBall_subset_closedBall hρ.le) (h2 u hu)) hs
  · rw [hk 0 h01 s]
    rcases le_or_gt (‖σ s‖) r₂ with h1 | h1
    · obtain ⟨k1, -, k3⟩ := hkey 0 h01 s h1
      rw [k3, ← hσin s k1, sub_self, smul_zero, add_zero]
    · rw [hν0 s h1.le, zero_smul, add_zero]

/-! ## The family -/

/-- **A closed picture of the system at the time `0` extends to a closed picture of a family
which moves in one fibre chart.**  Let a smooth family of core systems move only over the disc of
radius `r` of the base chart `e` of a fibre chart, let `r < ρ`, and let `σ i` be smooth closed
plane curves of period `2π` which are the shadows of the cores at the time `0`, read in the
chart and with the parameter rescaled, at all parameters whose shadow lies over the closed disc
of radius `ρ`, and stay outside this disc at all other parameters.  Then there is a jointly
smooth family `K u` of systems of closed plane curves of period `2π` with `K 0 = σ` such that
for all times `u` of `[0, 1]` the curves `K u i` have the same two properties for the cores at
the time `u` and agree with the curves `σ i` at the stationary parameters. -/
theorem IsLocalCoreFamily.exists_closedPicture_of_static (hψ : IsFibreChart o p e ψ) {r : ℝ}
    {n : ℕ} {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) (hloc : IsLocalCoreFamily p e r C)
    {ρ : ℝ} (hρ : r < ρ) {σ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσs : ∀ i, ContDiff ℝ ∞ (σ i)) (hσp : ∀ i, Function.Periodic (σ i) (2 * Real.pi))
    (hσin : ∀ i s, p (C 0 i s) ∈ e.symm '' closedBall 0 ρ →
      σ i (2 * Real.pi * s) = e (p (C 0 i s)))
    (hσout : ∀ i s, p (C 0 i s) ∉ e.symm '' closedBall 0 ρ → ρ < ‖σ i (2 * Real.pi * s)‖) :
    ∃ K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 i q.2) ∧
      (∀ u i, Function.Periodic (K u i) (2 * Real.pi)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, p (C u i s) ∈ e.symm '' closedBall 0 ρ →
        K u i (2 * Real.pi * s) = e (p (C u i s))) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, p (C u i s) ∉ e.symm '' closedBall 0 ρ →
        ρ < ‖K u i (2 * Real.pi * s)‖) ∧
      (∀ i s, (∀ v ∈ Icc (0 : ℝ) 1, C v i s = C 0 i s) → ∀ u ∈ Icc (0 : ℝ) 1,
        K u i (2 * Real.pi * s) = σ i (2 * Real.pi * s)) ∧
      K 0 = σ := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rcases lt_or_ge r 0 with hr | hr
  · -- an empty disc: every parameter is stationary
    have hst : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, C u i s = C 0 i s := by
      intro u hu i s
      rcases hloc i s with h1 | h2
      · exact h1 u hu
      · rw [closedBall_eq_empty.2 hr, image_empty] at h2
        exact absurd (h2 u hu) (notMem_empty _)
    refine ⟨fun _ => σ, fun i => (hσs i).comp contDiff_snd, fun _ i => hσp i,
      fun u hu i s hs => ?_, fun u hu i s hs => ?_, fun i s _ u _ => rfl, rfl⟩
    · rw [hst u hu i s] at hs ⊢
      exact hσin i s hs
    · rw [hst u hu i s] at hs
      exact hσout i s hs
  · have haux := fun i => hψ.exists_closedPicture_curve (c := fun u s => C u i s) (hC.1 i)
      (fun u hu s => (hC.2 u hu).2.1 i s) (fun u hu s => (hC.2 u hu).2.2.2.2 i s) (hloc i) hr hρ
      (σ := fun s => σ i (2 * Real.pi * s)) ((hσs i).comp (contDiff_const.mul contDiff_id))
      (fun s => by
        show σ i (2 * Real.pi * (s + 1)) = σ i (2 * Real.pi * s)
        rw [mul_add, mul_one]
        exact hσp i _)
      (hσin i) (hσout i)
    choose k hks hkp hkin hkout hkstat hk0 using haux
    have hK : ∀ u i s, k i (u, 2 * Real.pi * s / (2 * Real.pi)) = k i (u, s) := by
      intro u i s
      rw [mul_div_cancel_left₀ s hpi]
    refine ⟨fun u i t => k i (u, t / (2 * Real.pi)),
      fun i => (hks i).comp (contDiff_fst.prodMk (contDiff_snd.div_const _)),
      fun u i t => ?_, fun u hu i s hs => ?_, fun u hu i s hs => ?_, fun i s hs u hu => ?_, ?_⟩
    · show k i (u, (t + 2 * Real.pi) / (2 * Real.pi)) = k i (u, t / (2 * Real.pi))
      rw [add_div, div_self hpi]
      exact hkp i u _
    · show k i (u, 2 * Real.pi * s / (2 * Real.pi)) = e (p (C u i s))
      rw [hK]
      exact hkin i u hu s hs
    · show ρ < ‖k i (u, 2 * Real.pi * s / (2 * Real.pi))‖
      rw [hK]
      exact hkout i u hu s hs
    · show k i (u, 2 * Real.pi * s / (2 * Real.pi)) = σ i (2 * Real.pi * s)
      rw [hK]
      exact hkstat i s hs u hu
    · funext i t
      show k i (0, t / (2 * Real.pi)) = σ i t
      rw [hk0 i, mul_div_cancel₀ t hpi]

/-- **The closed picture of a family which moves in one fibre chart.**  Let a smooth family of
core systems move only over the disc of radius `r` of the base chart `e` of a fibre chart, let
its shadows at one time `u₀` be regular over the complement of this disc, and let `r < ρ`.  Then
there is a jointly smooth family `K u` of systems of closed plane curves of period `2π` such
that for all times `u` of `[0, 1]`: the curves `K u i` are the shadows of the cores, read in the
chart and with the parameter rescaled, at all parameters whose shadow lies over the closed disc
of radius `ρ`; they stay outside this disc at all other parameters; they do not depend on `u` at
the stationary parameters; and the curves `K 0 i` are in general position at the parameters
where they are outside the closed disc of radius `r`. -/
theorem IsLocalCoreFamily.exists_closedPicture [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ} {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C)
    (hloc : IsLocalCoreFamily p e r C) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hreg : IsRegularOver o p (C u₀) (e.symm '' closedBall 0 r)ᶜ) {ρ : ℝ} (hρ : r < ρ) :
    ∃ K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 i q.2) ∧
      (∀ u i, Function.Periodic (K u i) (2 * Real.pi)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, p (C u i s) ∈ e.symm '' closedBall 0 ρ →
        K u i (2 * Real.pi * s) = e (p (C u i s))) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, p (C u i s) ∉ e.symm '' closedBall 0 ρ →
        ρ < ‖K u i (2 * Real.pi * s)‖) ∧
      (∀ i s, (∀ v ∈ Icc (0 : ℝ) 1, C v i s = C 0 i s) → ∀ u ∈ Icc (0 : ℝ) 1,
        K u i (2 * Real.pi * s) = K 0 i (2 * Real.pi * s)) ∧
      Reidemeister.IsGenericOn (2 * Real.pi) (K 0) fun i => {t | r < ‖K 0 i t‖} := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨σ, hσs, hσp, hσin, hσout, hσgen⟩ := exists_closedPicture_static hp hψ (hC.2 0 h01) hρ
    (hloc.isRegularOver_compl hp hψ hC hu₀ h01 hreg)
  obtain ⟨K, hKs, hKp, hKin, hKout, hKstat, hK0⟩ :=
    hloc.exists_closedPicture_of_static hψ hC hρ hσs hσp hσin hσout
  refine ⟨K, hKs, hKp, hKin, hKout, fun i s hs u hu => ?_, ?_⟩
  · rw [hKstat i s hs u hu, hK0]
  · rw [hK0]
    exact hσgen

end Skein.Fibred
