/-
Band germs along a family of core systems, locally in time.
-/
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.Fibred.Shadow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.UnitInterval

/-!
# Band germs along a family of cores

A single system of core curves of a three-manifold is framed
(`Skein.Fibred.IsCoreSystem.exists_isBandFamily`): the framing is built window by window, adding
in a chart a generic vector times the coordinate across the band.  For a one-parameter family of
core systems the vector would have to be generic for a two-parameter family of directions, and
the dimension count fails; there may be no band germ along the whole family that is built in
this way.  There is one locally in time, and this is all that the proofs following a family of
cores need: the unit interval is cut into finitely many pieces, each with a smooth family of
band germs along the cores, and at the junctions only the cores agree.

The construction at a time `u₀` is the one for a single curve, run for the curve of the time
`u₀` and applied to all times at once: a step adds, in a chart `e` onto `ℝ³`, the generic vector
times the coordinate across the band, times the window function of the parameter along the
curve, times a cutoff of the chart at the point.  The cutoff makes the step smooth at all times,
also at those, outside the unit interval, at which the curves of the family are not closed.  At
the time `u₀` the differential along the cores becomes injective, and this is an open condition,
so that it holds at the times near `u₀`.

## Main definitions and results

* `Skein.CoreFraming.famStep`, `Skein.CoreFraming.exists_famStep`: one step of the construction
  with a time parameter.
* `Skein.CoreFraming.exists_contMDiff_injective_mfderiv_axis_near`: a family of curves is the
  restriction to the axis of a family of maps of the plane which are immersed along the axis at
  the times near a given one.
* `Skein.Fibred.IsCoreFamily.exists_isBandGerm_near`: band germs along a family of core systems
  near a given time.
* `Skein.Fibred.IsCoreFamily.exists_chain_isGermFamily`: a family of core systems is covered by
  a chain of families of band germs.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.CoreFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### One step with a time parameter -/

/-- One step of the construction of a framing along a family of curves: the map `g` of the time
and the plane is changed, where its values lie in the domain of the chart `e`, by adding in the
chart the vector `v` times the second coordinate of the plane, the window function of the first
coordinate, and the value at the point of the function `β` of the chart. -/
def famStep (β : V → ℝ) (e : OpenPartialHomeomorph M V) (g : ℝ × ℝ × ℝ → M) (v : V) (s₀ δ : ℝ)
    (q : ℝ × ℝ × ℝ) : M :=
  open Classical in
  if g q ∈ e.source then
    e.symm (e (g q) + (β (e (g q)) * CoreTube.windowBump s₀ δ q.2.1 * q.2.2) • v)
  else g q

section FamStep

variable {β : V → ℝ} {e : OpenPartialHomeomorph M V} {g : ℝ × ℝ × ℝ → M} {v : V} {s₀ δ : ℝ}

omit [ChartedSpace H M] in
/-- The step at a point which `g` sends into the domain of the chart. -/
theorem famStep_of_mem (β : V → ℝ) (v : V) (s₀ δ : ℝ) {q : ℝ × ℝ × ℝ} (hq : g q ∈ e.source) :
    famStep β e g v s₀ δ q =
      e.symm (e (g q) + (β (e (g q)) * CoreTube.windowBump s₀ δ q.2.1 * q.2.2) • v) :=
  if_pos hq

omit [ChartedSpace H M] in
/-- Where the coefficient of the vector vanishes the step changes nothing. -/
theorem famStep_of_eq_zero (v : V) {q : ℝ × ℝ × ℝ}
    (h : β (e (g q)) * CoreTube.windowBump s₀ δ q.2.1 * q.2.2 = 0) :
    famStep β e g v s₀ δ q = g q := by
  unfold famStep
  split_ifs with hq
  · rw [h, zero_smul, add_zero, e.left_inv hq]
  · rfl

omit [ChartedSpace H M] in
/-- A step does not move the points of the axis. -/
theorem famStep_axis (β : V → ℝ) (v : V) (s₀ δ u s : ℝ) :
    famStep β e g v s₀ δ (u, s, 0) = g (u, s, 0) :=
  famStep_of_eq_zero v (mul_zero _)

omit [ChartedSpace H M] in
/-- A step keeps the period at the times at which `g` has period `1`. -/
theorem famStep_add_one (β : V → ℝ) (v : V) (s₀ δ : ℝ) {u : ℝ}
    (hper : ∀ s t, g (u, s + 1, t) = g (u, s, t)) (s t : ℝ) :
    famStep β e g v s₀ δ (u, s + 1, t) = famStep β e g v s₀ δ (u, s, t) := by
  have hw : CoreTube.windowBump s₀ δ (s + 1) = CoreTube.windowBump s₀ δ s :=
    CoreTube.windowBump_add_one s₀ δ s
  unfold famStep
  dsimp only
  rw [hper, hw]

omit [ChartedSpace H M] in
/-- Near a point which `g` does not send into the domain of the chart, a step changes nothing,
when the function `β` vanishes outside a ball: the part of the domain of the chart over the
closed ball is compact, so closed, and the values of `g` nearby lie outside it. -/
theorem famStep_eventuallyEq_of_notMem [T2Space M] [FiniteDimensional ℝ V]
    (hes : Continuous e.symm) (het : e.target = univ) (hg : Continuous g) {ρ : ℝ}
    (hβ : ∀ y, ρ ≤ ‖y‖ → β y = 0) (v : V) (s₀ δ : ℝ) {q : ℝ × ℝ × ℝ} (hq : g q ∉ e.source) :
    famStep β e g v s₀ δ =ᶠ[𝓝 q] g := by
  have hK : IsClosed (e.symm '' Metric.closedBall 0 ρ) :=
    ((isCompact_closedBall 0 ρ).image hes).isClosed
  have hKs : e.symm '' Metric.closedBall 0 ρ ⊆ e.source := by
    rintro _ ⟨y, -, rfl⟩
    exact e.map_target (by rw [het]; exact mem_univ y)
  have hqK : g q ∈ (e.symm '' Metric.closedBall 0 ρ)ᶜ := fun h => hq (hKs h)
  filter_upwards [hg.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hqK)] with q' hq'
  by_cases hs : g q' ∈ e.source
  · refine famStep_of_eq_zero v ?_
    have hn : ρ ≤ ‖e (g q')‖ := by
      by_contra hn
      refine hq' ⟨e (g q'), ?_, e.left_inv hs⟩
      rw [mem_closedBall_zero_iff]
      exact (not_le.1 hn).le
    rw [hβ _ hn, zero_mul, zero_mul]
  · exact if_neg hs

omit [IsManifold I ∞ M] in
/-- A step is smooth, when the function `β` is smooth and vanishes outside a ball. -/
theorem contMDiff_famStep [T2Space M] [FiniteDimensional ℝ V]
    (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source) (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm)
    (het : e.target = univ) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g) (hβ : ContDiff ℝ ∞ β)
    {ρ : ℝ} (hβ0 : ∀ y, ρ ≤ ‖y‖ → β y = 0) (v : V) (s₀ δ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (famStep β e g v s₀ δ) := by
  intro q
  by_cases hq : g q ∈ e.source
  · have hκ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, V) ∞ (fun q => e (g q)) q :=
      (he.contMDiffAt (e.open_source.mem_nhds hq)).comp q hg.contMDiffAt
    have hκ' : ContDiffAt ℝ ∞ (fun q => e (g q)) q := contMDiffAt_iff_contDiffAt.1 hκ
    have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
        (β (e (g q)) * CoreTube.windowBump s₀ δ q.2.1 * q.2.2) • v) q :=
      (((hβ.contDiffAt.comp q hκ').mul
        ((CoreTube.contDiff_windowBump s₀ δ).comp (contDiff_fst.comp contDiff_snd)).contDiffAt).mul
        (contDiff_snd.comp contDiff_snd).contDiffAt).smul contDiffAt_const
    have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q =>
        e.symm (e (g q) + (β (e (g q)) * CoreTube.windowBump s₀ δ q.2.1 * q.2.2) • v)) q :=
      hes.contMDiffAt.comp q (hκ.add hw.contMDiffAt)
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [(e.open_source.preimage hg.continuous).mem_nhds hq] with q' hq'
    exact famStep_of_mem β v s₀ δ hq'
  · exact hg.contMDiffAt.congr_of_eventuallyEq
      (famStep_eventuallyEq_of_notMem hes.continuous het hg.continuous hβ0 v s₀ δ hq)

omit [IsManifold I ∞ M] in
/-- The derivative of a step at a fixed time, read in the chart, at a point of the axis which
`g` sends into the domain of the chart: the second basis vector gets the additional image
`μ • v`, where `μ` is the value of `β` at the point times the value of the window function. -/
theorem fderiv_chart_comp_famStep (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (het : e.target = univ) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g) (hβ : ContDiff ℝ ∞ β) (v : V)
    (s₀ δ : ℝ) {u s : ℝ} (hs : g (u, s, 0) ∈ e.source) :
    fderiv ℝ (e ∘ fun q : ℝ × ℝ => famStep β e g v s₀ δ (u, q)) (s, 0) =
      fderiv ℝ (e ∘ fun q : ℝ × ℝ => g (u, q)) (s, 0) +
        ((β (e (g (u, s, 0))) * CoreTube.windowBump s₀ δ s) •
          ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v := by
  have hgu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => g (u, q) := Skein.contMDiff_slice hg u
  have hd : DifferentiableAt ℝ (e ∘ fun q : ℝ × ℝ => g (u, q)) (s, 0) :=
    (contDiffAt_chart_comp he hgu.contMDiffAt hs).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => β (e (g (u, q))) * CoreTube.windowBump s₀ δ q.1) (s, 0) :=
    ((hβ.differentiable (by simp)).differentiableAt.comp _ hd).mul
      (((CoreTube.contDiff_windowBump s₀ δ).differentiable (by simp)).differentiableAt.comp _
        differentiableAt_fst)
  have hw : HasFDerivAt
      (fun q : ℝ × ℝ => β (e (g (u, q))) * CoreTube.windowBump s₀ δ q.1 * q.2)
      ((β (e (g (u, s, 0))) * CoreTube.windowBump s₀ δ s) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (s, 0) := by
    have h1 := hb.hasFDerivAt.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ)))
    simp only [zero_smul, add_zero] at h1
    exact h1
  have hsum : HasFDerivAt (fun q : ℝ × ℝ => (e ∘ fun q : ℝ × ℝ => g (u, q)) q +
        (β (e (g (u, q))) * CoreTube.windowBump s₀ δ q.1 * q.2) • v)
      (fderiv ℝ (e ∘ fun q : ℝ × ℝ => g (u, q)) (s, 0) +
        ((β (e (g (u, s, 0))) * CoreTube.windowBump s₀ δ s) •
          ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) (s, 0) :=
    hd.hasFDerivAt.add (hw.smul_const v)
  rw [← hsum.fderiv]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(e.open_source.preimage hgu.continuous).mem_nhds hs] with q hq
  rw [Function.comp_apply, famStep_of_mem β v s₀ δ hq]
  exact e.right_inv (by rw [het]; exact mem_univ _)

end FamStep

omit [IsManifold I ∞ M] in
/-- **One step of the construction of a framing along a family of curves.**  Let `g` be a smooth
map of the time and the plane into `M` which, at the times in `S`, has period `1` in the first
variable of the plane, and whose restriction to the first axis at the time `u₀` is an immersed
curve; let `e` be a smooth chart onto a vector space of dimension at least three whose domain
contains this curve over a periodic window, with bounded image.  Then there is a map `g'` with
the same properties and the same values on the first axis at all times, whose differential in
the directions of the plane at the time `u₀` is injective at the points of the first axis over
the interior of the window, and wherever the differential of `g` was. -/
theorem exists_famStep [T2Space M] [FiniteDimensional ℝ V] (hV : 2 < Module.finrank ℝ V)
    {e : OpenPartialHomeomorph M V} (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm) (het : e.target = univ) {g : ℝ × ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g) {S : Set ℝ}
    (hper : ∀ u ∈ S, ∀ s t, g (u, s + 1, t) = g (u, s, t)) {u₀ : ℝ}
    (himm : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => g (u₀, s, 0)) s))
    (s₀ δ : ℝ) {R : ℝ}
    (hwin : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      g (u₀, s, 0) ∈ e.source ∧ ‖e (g (u₀, s, 0))‖ ≤ R) :
    ∃ g' : ℝ × ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g' ∧
      (∀ u ∈ S, ∀ s t, g' (u, s + 1, t) = g' (u, s, t)) ∧
      (∀ u s, g' (u, s, 0) = g (u, s, 0)) ∧
      (∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => g (u₀, q)) (s, 0)) →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => g' (u₀, q)) (s, 0))) ∧
      ∀ s, Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀)) →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => g' (u₀, q)) (s, 0)) := by
  -- the cutoff of the chart: `1` on the ball of radius `R`, `0` far away
  set f : ContDiffBump (0 : V) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  have hβ : ContDiff ℝ ∞ (f : V → ℝ) := f.contDiff
  have hβ0 : ∀ y : V, max R 1 + 1 ≤ ‖y‖ → f y = 0 := fun y hy =>
    f.zero_of_le_dist (by rwa [dist_zero_right])
  have hβ1 : ∀ y : V, ‖y‖ ≤ R → f y = 1 := fun y hy =>
    f.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact hy.trans (le_max_left _ _))
  -- the map at the time `u₀`
  set g₀ : ℝ × ℝ → M := fun q => g (u₀, q)
  have hg₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g₀ := Skein.contMDiff_slice hg u₀
  have hO : IsOpen (g₀ ⁻¹' e.source) := e.open_source.preimage hg₀.continuous
  have haxis : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := continuous_id.prodMk continuous_const
  have haxisd : ContDiff ℝ ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => g₀ (s, 0) := hg₀.comp haxisd.contMDiff
  -- the fields read in the chart
  set W : Set ℝ := {s | g₀ (s, 0) ∈ e.source}
  have hgO : ContDiffOn ℝ ∞ (e ∘ g₀) (g₀ ⁻¹' e.source) := fun q hq =>
    (contDiffAt_chart_comp he hg₀.contMDiffAt hq).contDiffWithinAt
  have hD : ContDiffOn ℝ 1 (fun s : ℝ => fderiv ℝ (e ∘ g₀) (s, 0)) W :=
    (hgO.fderiv_of_isOpen hO (m := 1) (by norm_cast)).comp
      (haxisd.of_le (by simp)).contDiffOn fun s hs => hs
  set ν : ℝ → V := fun s => fderiv ℝ (e ∘ g₀) (s, 0) (0, 1)
  set T : ℝ → V := fun s => fderiv ℝ (e ∘ g₀) (s, 0) (1, 0)
  set W₀ : Set ℝ := {s | Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀))}
  have hW₀o : IsOpen W₀ := isOpen_lt continuous_const (by fun_prop)
  have hW₀W : W₀ ⊆ W := fun s hs => (hwin s (le_of_lt hs)).1
  obtain ⟨v, hv⟩ := exists_forall_add_smul_ne hV hW₀o (ν := ν) (T := T)
    (lam := CoreTube.windowBump s₀ δ) ((hD.clm_apply contDiffOn_const).mono hW₀W)
    ((hD.clm_apply contDiffOn_const).mono hW₀W)
    ((CoreTube.contDiff_windowBump s₀ δ).of_le (by simp)).contDiffOn
    (fun s hs => (CoreTube.windowBump_pos hs).ne')
  -- the velocity of the curve in the chart does not vanish
  have hTne : ∀ s ∈ W, T s ≠ 0 := by
    intro s hs h0
    have hd : DifferentiableAt ℝ (e ∘ g₀) (s, 0) :=
      (contDiffAt_chart_comp he hg₀.contMDiffAt hs).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun s : ℝ => (e ∘ g₀) (s, 0))
        ((fderiv ℝ (e ∘ g₀) (s, 0)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) s :=
      HasFDerivAt.comp (g := e ∘ g₀) (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) s hd.hasFDerivAt
        ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s))
    have h3 : fderiv ℝ (e ∘ fun s : ℝ => g₀ (s, 0)) s 1 = 0 := by
      have h2 : (e ∘ fun s : ℝ => g₀ (s, 0)) = fun s : ℝ => (e ∘ g₀) (s, 0) := rfl
      rw [h2, h1.fderiv]
      exact h0
    have h4 := (fderiv_chart_comp_eq_zero_iff he hes hc.contMDiffAt hs).1 h3
    have h5 : (1 : ℝ) = 0 := himm s (h4.trans (map_zero _).symm)
    exact one_ne_zero h5
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (famStep f e g v s₀ δ) :=
    contMDiff_famStep he hes het hg hβ hβ0 v s₀ δ
  have hsm₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => famStep f e g v s₀ δ (u₀, q) :=
    Skein.contMDiff_slice hsm u₀
  -- the derivative of the new map in the chart
  have hsplit : ∀ (L : ℝ × ℝ →L[ℝ] V) (a b : ℝ), L (a, b) = a • L (1, 0) + b • L (0, 1) := by
    intro L a b
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hinj : ∀ s ∈ W,
      Function.Injective (fderiv ℝ (e ∘ fun q : ℝ × ℝ => famStep f e g v s₀ δ (u₀, q)) (s, 0)) →
      Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => famStep f e g v s₀ δ (u₀, q)) (s, 0)) := by
    intro s hs h
    refine (injective_fderiv_chart_comp_iff he hes hsm₀.contMDiffAt ?_).1 h
    rw [famStep_axis]
    exact hs
  have hgain : ∀ s ∈ W₀, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => famStep f e g v s₀ δ (u₀, q)) (s, 0)) := by
    intro s hs
    refine hinj s (hW₀W hs) ((injective_iff_map_eq_zero _).2 ?_)
    rintro ⟨a, b⟩ hab
    rw [fderiv_chart_comp_famStep he het hg hβ v s₀ δ (hW₀W hs),
      hβ1 _ (hwin s (le_of_lt hs)).2, one_mul] at hab
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul] at hab
    rw [hsplit] at hab
    have hb : b = 0 := by
      by_contra hb
      refine hv s hs (-(a / b)) ?_
      have h1 : b • (ν s + CoreTube.windowBump s₀ δ s • v) = b • (-(a / b)) • T s := by
        rw [smul_smul, mul_neg, mul_div_cancel₀ a hb, smul_add, smul_smul, neg_smul,
          eq_neg_iff_add_eq_zero, ← hab, mul_comm b]
        abel
      exact smul_right_injective V hb h1
    subst hb
    simp only [zero_smul, add_zero, mul_zero] at hab
    have ha : a = 0 := by
      rcases smul_eq_zero.1 hab with h | h
      · exact h
      · exact absurd h (hTne s (hW₀W hs))
    rw [ha]
    rfl
  refine ⟨famStep f e g v s₀ δ, hsm, fun u hu s t => famStep_add_one f v s₀ δ (hper u hu) s t,
    fun u s => famStep_axis f v s₀ δ u s, fun s hs => ?_, hgain⟩
  by_cases hsW₀ : s ∈ W₀
  · exact hgain s hsW₀
  · have hlam : CoreTube.windowBump s₀ δ s = 0 := CoreTube.windowBump_eq_zero (not_lt.1 hsW₀)
    by_cases hsW : s ∈ W
    · refine hinj s hsW ?_
      rw [fderiv_chart_comp_famStep he het hg hβ v s₀ δ hsW, hlam, mul_zero, zero_smul,
        ContinuousLinearMap.zero_smulRight, add_zero]
      exact (injective_fderiv_chart_comp_iff he hes hg₀.contMDiffAt hsW).2 hs
    · have heq := famStep_eventuallyEq_of_notMem (β := f) hes.continuous het hg.continuous hβ0 v
        s₀ δ (q := (u₀, s, 0)) hsW
      have hcont : Continuous fun q : ℝ × ℝ => ((u₀, q) : ℝ × ℝ × ℝ) :=
        continuous_const.prodMk continuous_id
      have heq' : (fun q : ℝ × ℝ => famStep f e g v s₀ δ (u₀, q)) =ᶠ[𝓝 (s, 0)] g₀ :=
        (hcont.tendsto (s, 0)).eventually heq
      rw [heq'.mfderiv_eq]
      exact hs

/-! ### The germ along a family of curves near a time -/

omit [IsManifold I ∞ M] [ChartedSpace H M] [NormedSpace ℝ V] in
/-- The image in a chart of a closed curve over a periodic window is bounded, when the curve
over the window lies in the domain of the chart. -/
theorem exists_forall_norm_le_of_window {e : OpenPartialHomeomorph M V} {c : ℝ → M}
    (hc : Continuous c) (hper : ∀ s, c (s + 1) = c s) {s₀ δ : ℝ}
    (hwin : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      c s ∈ e.source) :
    ∃ R : ℝ, ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      ‖e (c s)‖ ≤ R := by
  set W : Set ℝ := {s | Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀))} with hW
  have hWc : IsClosed W := isClosed_le continuous_const (by fun_prop)
  have hcont : ContinuousOn (fun s => e (c s)) (W ∩ Icc 0 1) :=
    e.continuousOn.comp hc.continuousOn fun s hs => hwin s hs.1
  obtain ⟨R, hR⟩ := (isCompact_Icc.inter_left hWc).exists_bound_of_continuousOn hcont
  refine ⟨R, fun s hs => ?_⟩
  have hW' : Int.fract s ∈ W := by
    rw [hW, mem_ofPred_eq, Int.fract,
      show 2 * Real.pi * (s - ⌊s⌋ - s₀) = 2 * Real.pi * (s - s₀) - ⌊s⌋ * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
    exact hs
  have hp : Function.Periodic c 1 := hper
  have hval : c s = c (Int.fract s) := by
    have h := (hp.int_mul ⌊s⌋) (Int.fract s)
    rwa [mul_one, Int.fract_add_floor] at h
  rw [hval]
  exact hR _ ⟨hW', Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

/-- **A family of closed curves of a three-manifold is framed near a time.**  Let `c` be a
smooth family of curves of a three-manifold which are closed, of period `1`, at the times in
`S`, and let the curve of the time `u₀` in `S` be immersed in the interior of the manifold.
Then the family is the restriction to the first axis of a smooth family of maps of the plane,
of period `1` in the first variable at the times in `S`, whose differentials are injective at
the points of the first axis at the times in `S` near `u₀`. -/
theorem exists_contMDiff_injective_mfderiv_axis_near [T2Space M] (hE : Module.finrank ℝ E = 3)
    {c : ℝ × ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ c) {S : Set ℝ}
    (hper : ∀ u ∈ S, ∀ s, c (u, s + 1) = c (u, s)) {u₀ : ℝ} (hu₀ : u₀ ∈ S)
    (himm : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (u₀, s)) s))
    (hint : ∀ s, I.IsInteriorPoint (c (u₀, s))) :
    ∃ (d : ℝ) (g : ℝ × ℝ × ℝ → M), 0 < d ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g ∧
      (∀ u ∈ S, ∀ s t, g (u, s + 1, t) = g (u, s, t)) ∧ (∀ u s, g (u, s, 0) = c (u, s)) ∧
      ∀ u ∈ S, |u - u₀| < d → ∀ s,
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => g (u, q)) (s, 0)) := by
  have hc₀ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => c (u₀, s) := Skein.contMDiff_slice hc u₀
  choose e δ he hes het hδ hδ' hwin using
    exists_window hE hc₀.continuous (hper u₀ hu₀) hint
  choose R hR using fun s₀ =>
    exists_forall_norm_le_of_window hc₀.continuous (hper u₀ hu₀) (hwin s₀)
  set U : ℝ → Set ℝ := fun s₀ =>
    {s | Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (s - s₀))}
  have hUo : ∀ s₀, IsOpen (U s₀) := fun s₀ => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U hUo
    (fun s (_ : s ∈ Icc (0 : ℝ) 1) =>
      mem_iUnion.2 ⟨s, CoreTube.cos_lt_cos_self (hδ s) (hδ' s) s⟩)
  have hV : 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  -- the steps, one for each window
  have key : ∀ t : Finset ℝ, ∃ g : ℝ × ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g ∧
      (∀ u ∈ S, ∀ s t, g (u, s + 1, t) = g (u, s, t)) ∧ (∀ u s, g (u, s, 0) = c (u, s)) ∧
      ∀ s₀ ∈ t, ∀ s ∈ U s₀,
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => g (u₀, q)) (s, 0)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨fun q => c (q.1, q.2.1),
        hc.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff,
        fun u hu s t => hper u hu s, fun u s => rfl,
        fun s₀ hs₀ => absurd hs₀ (Finset.notMem_empty _)⟩
    | insert a t _ ih =>
      obtain ⟨g, hg, hgper, hgc, hinj⟩ := ih
      have hgc' : (fun s : ℝ => g (u₀, s, 0)) = fun s : ℝ => c (u₀, s) := funext (hgc u₀)
      obtain ⟨g', hg', hg'per, hg'c, hkeep, hgain⟩ :=
        exists_famStep hV (he a) (hes a) (het a) hg hgper (u₀ := u₀) (by rw [hgc']; exact himm)
          a (δ a) (R := R a) (fun s hs => by
            rw [hgc]
            exact ⟨hwin a s hs, hR a s hs⟩)
      refine ⟨g', hg', hg'per, fun u s => (hg'c u s).trans (hgc u s), fun s₀ hs₀ s hs => ?_⟩
      rcases Finset.mem_insert.1 hs₀ with rfl | h
      · exact hgain s hs
      · exact hkeep s (hinj s₀ h s hs)
  obtain ⟨g, hg, hgper, hgc, hinj⟩ := key t
  -- at the time `u₀` the differential is injective along the whole axis
  have hinj₀ : ∀ s,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => g (u₀, q)) (s, 0)) := by
    intro s
    have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    obtain ⟨s₀, hs₀, hmem⟩ := mem_iUnion₂.1 (ht hfr)
    refine hinj s₀ hs₀ s ?_
    have h1 : Real.cos (2 * Real.pi * (Int.fract s - s₀)) =
        Real.cos (2 * Real.pi * (s - s₀)) := by
      rw [Int.fract, show 2 * Real.pi * (s - ⌊s⌋ - s₀) = 2 * Real.pi * (s - s₀) -
        ⌊s⌋ * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
    have h2 : Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (Int.fract s - s₀)) :=
      hmem
    rw [h1] at h2
    exact h2
  -- injectivity is an open condition, and a period of the axis is compact
  set O : Set (ℝ × ℝ × ℝ) := {x | Function.Injective
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => g (x.1, q)) x.2)}
  set K₀ : Set (ℝ × ℝ × ℝ) := (fun s : ℝ => ((u₀, s, 0) : ℝ × ℝ × ℝ)) '' Icc 0 1
  have hK₀c : IsCompact K₀ := isCompact_Icc.image (by fun_prop)
  have hsub : K₀ ⊆ interior O := by
    rintro _ ⟨s, -, rfl⟩
    exact mem_interior_iff_mem_nhds.2
      (Skein.eventually_injective_mfderiv_slice hg (x₀ := (u₀, s, 0)) (hinj₀ s))
  obtain ⟨d, hd, hthick⟩ := hK₀c.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨d, g, hd, hg, hgper, hgc, fun u hu hud s => ?_⟩
  have hmem : ((u, Int.fract s, 0) : ℝ × ℝ × ℝ) ∈ Metric.thickening d K₀ := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(u₀, Int.fract s, 0),
      ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
    exact hud
  have h1 : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => g (u, q)) (Int.fract s, 0)) :=
    interior_subset (hthick hmem)
  have h2 := Skein.injective_mfderiv_add_int_of_periodic (Skein.contMDiff_slice hg u)
    (hgper u hu) ⌊s⌋ h1
  rwa [Int.fract_add_floor] at h2

end Skein.CoreFraming

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Band germs along a family of cores near a time.**  For a smooth family `C` of core systems
of a three-manifold and a time `u₀` in `[0, 1]` there are smooth maps `G u i` of the plane, for
all times `u`, which restrict to the curves `C u i` on the first axis and are band germs at the
times of `[0, 1]` near `u₀`. -/
theorem IsCoreFamily.exists_isBandGerm_near [T2Space M] (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) :
    ∃ (d : ℝ) (G : ℝ → Fin n → ℝ × ℝ → M), 0 < d ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) ∧
      (∀ u i s, G u i (s, 0) = C u i s) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| < d → IsBandGerm I (G u) := by
  obtain ⟨hsm, hsys⟩ := hC
  choose d g hd hg hgper hgc hginj using fun i =>
    CoreFraming.exists_contMDiff_injective_mfderiv_axis_near hE
      (c := fun q : ℝ × ℝ => C q.1 i q.2) (hsm i) (S := Icc (0 : ℝ) 1)
      (fun u hu => (hsys u hu).2.1 i) hu₀ ((hsys u₀ hu₀).2.2.1 i) ((hsys u₀ hu₀).2.2.2.2 i)
  obtain ⟨d₀, hd₀, hle⟩ : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ i, d₀ ≤ d i := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min d
      exact ⟨d i₀, hd i₀, hi₀⟩
  refine ⟨d₀, fun u i q => g i (u, q), hd₀, fun i => hg i, fun u i s => hgc i u s,
    fun u hu hud => ?_⟩
  obtain ⟨-, -, -, hinj, hint⟩ := hsys u hu
  refine ⟨fun i => Skein.contMDiff_slice (hg i) u, fun i s t => hgper i u hu s t,
    fun i s => hginj i u hu (hud.trans_le (hle i)) s, fun i j s s' h => ?_, fun i s => ?_⟩
  · exact hinj i j s s' ((hgc i u s).symm.trans (h.trans (hgc j u s')))
  · show I.IsInteriorPoint (g i (u, s, 0))
    rw [hgc i u s]
    exact hint i s

/-- **A family of cores is covered by a chain of families of band germs.**  For a smooth family
`C` of core systems of a three-manifold there are times `0 = τ 0 ≤ τ 1 ≤ … ≤ τ N = 1` and, for
each `k < N`, a smooth family `G k` of band germs whose cores are the core systems of the times
between `τ k` and `τ (k + 1)`, run through at constant speed.  At a time `τ k` the two families
of band germs ending and starting there have the same cores; they need not be equal. -/
theorem IsCoreFamily.exists_chain_isGermFamily [T2Space M] (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) :
    ∃ (N : ℕ) (τ : ℕ → ℝ) (G : ℕ → ℝ → Fin n → ℝ × ℝ → M), τ 0 = 0 ∧ τ N = 1 ∧
      (∀ k < N, τ k ≤ τ (k + 1)) ∧
      ∀ k < N, IsGermFamily I (G k) ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s,
        G k u i (s, 0) = C (τ k + u * (τ (k + 1) - τ k)) i s := by
  choose d g hd hg hgc hgerm using fun u₀ : Icc (0 : ℝ) 1 => hC.exists_isBandGerm_near hE u₀.2
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (zero_le_one' ℝ) (c := fun u₀ : Icc (0 : ℝ) 1 => {x : Icc (0 : ℝ) 1 | |(x : ℝ) - u₀| < d u₀})
    (fun u₀ => isOpen_lt (by fun_prop) continuous_const)
    (fun x _ => mem_iUnion.2 ⟨x, by simp [hd x]⟩)
  choose w hw using hcov
  refine ⟨N, fun k => t k, fun k u i q => g (w k) (t k + u * (t (k + 1) - t k)) i q, ht0,
    hN N le_rfl, fun k _ => htm (Nat.le_succ k), fun k _ => ⟨⟨fun i => ?_, fun u hu => ?_⟩,
      fun u hu i s => hgc _ _ _ _⟩⟩
  · have haff : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (((t k : ℝ) + q.1 * (t (k + 1) - t k), q.2) : ℝ × ℝ × ℝ) := by fun_prop
    exact (hg (w k) i).comp haff.contMDiff
  · have hle : (t k : ℝ) ≤ t (k + 1) := htm (Nat.le_succ k)
    have hmem : (t k : ℝ) + u * (t (k + 1) - t k) ∈ Icc (t k : ℝ) (t (k + 1)) := by
      constructor
      · nlinarith [hu.1]
      · nlinarith [hu.2]
    have hI : (t k : ℝ) + u * (t (k + 1) - t k) ∈ Icc (0 : ℝ) 1 :=
      ⟨(t k).2.1.trans hmem.1, hmem.2.trans (t (k + 1)).2.2⟩
    exact hgerm (w k) _ hI (hw k (show (⟨_, hI⟩ : Icc (0 : ℝ) 1) ∈ Icc (t k) (t (k + 1)) from
      ⟨hmem.1, hmem.2⟩))

end Skein.Fibred
