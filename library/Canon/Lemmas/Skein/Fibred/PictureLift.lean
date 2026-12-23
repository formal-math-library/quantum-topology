/-
The lift of a closed picture of a family of curves to a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Reidemeister.Stability

/-!
# The lift of a closed picture to a fibre chart

A closed picture `K` of a family `C` of core systems of a fibred manifold, in the base chart of
a fibre chart `ψ`, consists of closed plane curves which over a disc are the shadows of the
curves of `C`.  This file lifts it to space: there is a smooth family `Γ` of closed space curves
which over a smaller disc are the curves of `C` read in the fibre chart.  The lift is the closed
picture together with the heights of the curves in the fibre chart, cut off by a function of the
closed picture which vanishes outside the disc.  Perturbations of the family `C` in the fibre
chart are perturbations of the closed picture along this lift.

## Main results

* `Skein.Fibred.IsFibreChart.contDiff_mul_chartHeight`: the heights in a fibre chart of a smooth
  map of the plane of parameters, cut off, are smooth.
* `Skein.Fibred.IsFibreChart.deriv_fibreInv_comp_ne_zero`: an immersed curve has nonzero velocity
  in a fibre chart.
* `Skein.Fibred.IsClosedPicture.exists_lift`: the lift of a closed picture.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Skein.Fibred

open Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- A point of space is the lift of its shadow plus the lift of its height. -/
theorem planeLift_shadowL_add_heightLift (q : EuclideanSpace ℝ (Fin 3)) :
    planeLift (shadowL q) + heightLift (q 2) = q :=
  planeLift_add_heightLift q

/-- **Heights in a fibre chart, cut off.**  Let `σ` be a smooth map of the plane of parameters
into `M` and `w` a smooth function on the plane of parameters such that near every parameter
either `σ` takes its values in the image of the fibre chart or `w` vanishes.  Then the height of
`σ` in the chart times `w` is smooth. -/
theorem IsFibreChart.contDiff_mul_chartHeight (hψ : IsFibreChart o p e ψ) {σ : ℝ × ℝ → M}
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ σ) {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hmem : ∀ z, σ z ∈ range ψ ∨ ∀ᶠ z' in 𝓝 z, w z' = 0) :
    ContDiff ℝ ∞ fun z => w z * chartHeight ψ (σ z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases hmem z with hz | hz
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun z' => fibreInv ψ (σ z')) z := (hψ.contMDiffAt_fibreInv hz).comp z (hσ z)
    have h2 : ContDiffAt ℝ ∞ (fun z' => fibreInv ψ (σ z')) z := contMDiffAt_iff_contDiffAt.1 h1
    have h3 : ContDiffAt ℝ ∞ (fun z' => fibreInv ψ (σ z') 2) z :=
      (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).contDiffAt.comp z h2
    have h4 : (fun z' => chartHeight ψ (σ z')) =ᶠ[𝓝 z] fun z' => fibreInv ψ (σ z') 2 := by
      filter_upwards [(hσ z).continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hz)]
        with z' hz'
      exact hψ.chartHeight_eq hz'
    exact hw.contDiffAt.mul (h3.congr_of_eventuallyEq h4)
  · have h5 : (fun z' => w z' * chartHeight ψ (σ z')) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hz] with z' hz'
      rw [hz', zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h5

/-- The velocity of a curve of `M` with injective differential, read in a fibre chart, does not
vanish. -/
theorem IsFibreChart.deriv_fibreInv_comp_ne_zero (hψ : IsFibreChart o p e ψ) {σ : ℝ → M}
    (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ) {s : ℝ}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) I σ s)) (hs : σ s ∈ range ψ) :
    deriv (fun t => fibreInv ψ (σ t)) s ≠ 0 := by
  have h1 := (hψ.deriv_chart_shadow (hσ s) hs).1
  have h2 : DifferentiableAt ℝ (fun t => fibreInv ψ (σ t)) s := h1.differentiableAt (by simp)
  refine (hψ.injective_mfderiv_comp_iff h2).1 ?_
  have h3 : (fun t => ψ (fibreInv ψ (σ t))) =ᶠ[𝓝 s] σ := by
    filter_upwards [(hσ s).continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hs)]
      with t ht
    exact hψ.apply_fibreInv ht
  rw [h3.mfderiv_eq]
  exact hinj

/-- **A closed picture has a lift to the fibre chart.**  Let `K` be a closed picture of radius
`ρ` of a smooth family `C` of core systems and `ρ' < ρ`.  Then there is a smooth family `Γ` of
closed space curves which gives the curves of `C` in the coordinates of the fibre chart at the
parameters where `K` lies in the open disc of radius `ρ'`; there the curves `Γ u i` are immersed
and injective. -/
theorem IsClosedPicture.exists_lift {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {C : ℝ → Fin n → ℝ → M}
    (hCs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hC : ∀ u, IsCoreSystem I (C u)) {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    {ρ ρ' : ℝ} (hρ : ρ' < ρ) (hK : IsClosedPicture p e C K ρ) :
    ∃ Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2) ∧
      (∀ u i, Function.Periodic (Γ u i) (2 * Real.pi)) ∧
      (∀ u i s, ‖K u i (2 * Real.pi * s)‖ < ρ' → ψ (Γ u i (2 * Real.pi * s)) = C u i s) ∧
      (∀ u i t, ‖K u i t‖ < ρ' → deriv (Γ u i) t ≠ 0) ∧
      ∀ u i j s t, ‖K u i s‖ < ρ' → ‖K u j t‖ < ρ' → Γ u i s = Γ u j t →
        SameParam (2 * Real.pi) i j s t := by
  rcases le_or_gt ρ' 0 with hρ0 | hρ0
  · -- no parameter is mapped into the empty disc
    have hno : ∀ u i t, ¬ ‖K u i t‖ < ρ' := fun u i t h =>
      absurd (lt_of_lt_of_le h hρ0) (not_lt.2 (norm_nonneg _))
    exact ⟨fun _ _ _ => 0, fun _ => contDiff_const, fun _ _ _ => rfl,
      fun u i s h => absurd h (hno u i _), fun u i t h => absurd h (hno u i t),
      fun u i j s t h => absurd h (hno u i s)⟩
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hts : ∀ t : ℝ, 2 * Real.pi * (t / (2 * Real.pi)) = t := fun t => by field_simp
  -- the cut-off of the heights
  let g : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨ρ', ρ, hρ0, hρ⟩
  have hg1 : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ ρ' → g x = 1 := fun x hx =>
    g.one_of_mem_closedBall (by rwa [mem_closedBall, dist_zero_right])
  have hg0 : ∀ x : EuclideanSpace ℝ (Fin 2), ρ ≤ ‖x‖ → g x = 0 := fun x hx =>
    g.zero_of_le_dist (by rwa [dist_zero_right])
  have hgs : ContDiff ℝ ∞ (g : EuclideanSpace ℝ (Fin 2) → ℝ) := g.contDiff
  -- the parameter points whose image lies in the disc are over the disc
  have hmem : ∀ u i s, ‖K u i (2 * Real.pi * s)‖ ≤ ρ → C u i s ∈ range ψ ∧
      K u i (2 * Real.pi * s) = shadowL (fibreInv ψ (C u i s)) := by
    intro u i s hle
    have h1 := hK.mem_of_norm_le hle
    have h3 : C u i s ∈ range ψ :=
      hψ.mem_range _ ((hC u).2.2.2.2 i s) (hψ.mem_symm_image_iff.1 h1).1
    exact ⟨h3, by rw [hK.eq_of_mem u i s h1, hψ.chart_proj_fibreInv h3]⟩
  -- the heights and the lift
  set Z : ℝ → Fin n → ℝ → ℝ := fun u i t =>
    g (K u i t) * chartHeight ψ (C u i (t / (2 * Real.pi))) with hZdef
  have hZs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 i q.2 := by
    intro i
    have hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun z : ℝ × ℝ => C z.1 i (z.2 / (2 * Real.pi)) := by
      have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((z.1, z.2 / (2 * Real.pi)) : ℝ × ℝ) :=
        contDiff_fst.prodMk (contDiff_snd.div_const _)
      exact (hCs i).comp h1.contMDiff
    refine hψ.contDiff_mul_chartHeight hσ (hgs.comp (hK.contDiff i)) fun z => ?_
    by_cases hz : ‖K z.1 i z.2‖ ≤ ρ
    · exact Or.inl (hmem z.1 i (z.2 / (2 * Real.pi)) (by rwa [hts])).1
    · right
      have hopen : IsOpen {z' : ℝ × ℝ | ρ < ‖K z'.1 i z'.2‖} :=
        isOpen_lt continuous_const (hK.contDiff i).continuous.norm
      filter_upwards [hopen.mem_nhds (not_le.1 hz)] with z' hz'
      exact hg0 _ (le_of_lt hz')
  have hZper : ∀ u i, Function.Periodic (Z u i) (2 * Real.pi) := by
    intro u i t
    simp only [hZdef]
    rw [hK.periodic u i t, add_div, div_self hpi, (hC u).2.1 i]
  -- in the disc of radius `ρ'` the lift is the curve read in the fibre chart
  have hlift : ∀ u i t, ‖K u i t‖ ≤ ρ' → C u i (t / (2 * Real.pi)) ∈ range ψ ∧
      planeLift (K u i t) + heightLift (Z u i t) = fibreInv ψ (C u i (t / (2 * Real.pi))) := by
    intro u i t hle
    obtain ⟨h1, h2⟩ := hmem u i (t / (2 * Real.pi)) (by rw [hts]; linarith)
    rw [hts] at h2
    have hZ : Z u i t = fibreInv ψ (C u i (t / (2 * Real.pi))) 2 := by
      simp only [hZdef]
      rw [hg1 _ hle, one_mul, hψ.chartHeight_eq h1]
    exact ⟨h1, by rw [hZ, h2, planeLift_shadowL_add_heightLift]⟩
  have hopenr : ∀ u i, IsOpen {t : ℝ | ‖K u i t‖ < ρ'} := fun u i => by
    have hc : Continuous (K u i) :=
      (hK.contDiff i).continuous.comp (continuous_const.prodMk continuous_id)
    exact isOpen_lt hc.norm continuous_const
  refine ⟨fun u i t => planeLift (K u i t) + heightLift (Z u i t), fun i =>
    (planeLift.contDiff.comp (hK.contDiff i)).add (heightLift.contDiff.comp (hZs i)),
    fun u i t => ?_, fun u i s hlt => ?_, fun u i t hlt => ?_, fun u i j s t hs ht heq => ?_⟩
  · simp only
    rw [hK.periodic u i t, hZper u i t]
  · obtain ⟨h1, h2⟩ := hlift u i (2 * Real.pi * s) hlt.le
    have hs' : 2 * Real.pi * s / (2 * Real.pi) = s := by field_simp
    rw [hs'] at h1 h2
    simp only
    rw [h2, hψ.apply_fibreInv h1]
  · have h1 : (fun t' => planeLift (K u i t') + heightLift (Z u i t')) =ᶠ[𝓝 t]
        fun t' => fibreInv ψ (C u i (t' / (2 * Real.pi))) := by
      filter_upwards [(hopenr u i).mem_nhds hlt] with t' ht'
      exact (hlift u i t' (le_of_lt ht')).2
    rw [h1.deriv_eq]
    have hx := (hlift u i t hlt.le).1
    have h2 := hψ.deriv_fibreInv_comp_ne_zero ((hC u).1 i) ((hC u).2.2.1 i _) hx
    have h3 : DifferentiableAt ℝ (fun s => fibreInv ψ (C u i s)) (t / (2 * Real.pi)) :=
      (hψ.deriv_chart_shadow ((hC u).1 i (t / (2 * Real.pi))) hx).1.differentiableAt (by simp)
    have h4 : HasDerivAt (fun t' : ℝ => t' / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      (hasDerivAt_id t).div_const _
    have h5 := HasDerivAt.scomp t h3.hasDerivAt h4
    have h6 : ((fun s => fibreInv ψ (C u i s)) ∘ fun t' : ℝ => t' / (2 * Real.pi)) =
        fun t' => fibreInv ψ (C u i (t' / (2 * Real.pi))) := rfl
    rw [h6] at h5
    rw [h5.deriv]
    exact smul_ne_zero (one_div_ne_zero hpi) h2
  · obtain ⟨h1, h2⟩ := hlift u i s hs.le
    obtain ⟨h1', h2'⟩ := hlift u j t ht.le
    have h3 : C u i (s / (2 * Real.pi)) = C u j (t / (2 * Real.pi)) := by
      rw [← hψ.apply_fibreInv h1, ← hψ.apply_fibreInv h1', ← h2, ← h2']
      exact congrArg ψ heq
    obtain ⟨hij, k, hk⟩ := (hC u).2.2.2.1 i j _ _ h3
    refine ⟨hij, -k, ?_⟩
    have h4 : t = s + k * (2 * Real.pi) := by
      have := congrArg (fun x => 2 * Real.pi * x) hk
      simp only [mul_add, hts] at this
      linarith
    push_cast
    linarith

end Skein.Fibred
