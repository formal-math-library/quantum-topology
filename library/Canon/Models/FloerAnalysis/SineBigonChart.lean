/-
A disc chart of the free bigon of a meridian and a sine wave.
-/
import Canon.Models.FloerAnalysis.JordanDisc
import Canon.Models.FloerAnalysis.SineBigonShape
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded

/-!
# A disc chart of the free bigon

The bigon lifts to a closed Jordan domain of the plane, so the Riemann map gives a disc chart.

## Main results

* `FloerAnalysis.SineBigon.exists_shapeChart`: a disc chart with the shape as parametrisation.
-/

noncomputable section

namespace FloerAnalysis

namespace SineBigon

open Complex Metric Set Filter Topology HeegaardFloer
open scoped Manifold ContDiff Real

/-- The lift of the parametrisation to the plane. -/
def planeShape (z : ℂ) : ℂ := (angle z : ℂ) + (height z : ℂ) * I

/-- The parametrisation is the projection of its lift. -/
theorem proj_planeShape (z : ℂ) : AngleTorus.proj (planeShape z) = shape z := rfl

/-- The lift stays in a square of side less than a turn. -/
theorem planeShape_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (planeShape z).re ∈ Icc 0 π ∧ (planeShape z).im ∈ Icc (0 : ℝ) 1 := by
  simpa [planeShape] using And.intro (angle_mem hz) (height_mem_Icc hz)

/-- The two angles of a point. -/
def angles (q : AngleTorus) : ℂ := ((q.1 : ℂ).arg : ℂ) + ((q.2 : ℂ).arg : ℂ) * I

/-- The angles undo the projection on the square of side less than a turn. -/
theorem angles_proj {w : ℂ} (h₁ : w.re ∈ Ioc (-π) π) (h₂ : w.im ∈ Ioc (-π) π) :
    angles (AngleTorus.proj w) = w := by
  simp only [angles, AngleTorus.proj, AngleTorus.mk]
  rw [Circle.arg_exp h₁.1 h₁.2, Circle.arg_exp h₂.1 h₂.2, Complex.re_add_im]

/-- The projection is holomorphic. -/
theorem mdifferentiableAt_proj (w : ℂ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) AngleTorus.proj w := by
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (AngleTorus.proj w) w (mem_chart_source ℂ _)
  rw [mdifferentiableAt_iff]
  refine ⟨AngleTorus.continuous_proj.continuousAt, ?_⟩
  simpa [writtenInExtChartAt, extChartAt, chartAt_self_eq, Function.comp_def] using
    ((differentiableAt_id.add_const c).congr_of_eventuallyEq hc).differentiableWithinAt

/-- The lift of the open bigon lies in the open square. -/
theorem planeShape_mem_open {z : ℂ} (hz : ‖z‖ < 1) :
    (planeShape z).re ∈ Ioo (-π) π ∧ (planeShape z).im ∈ Ioo (-π) π := by
  obtain ⟨h1, h2⟩ := planeShape_mem hz.le
  have him := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  have hπ := Real.pi_gt_three
  refine ⟨⟨by linarith [h1.1], ?_⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have : angle z < π := by
    unfold angle
    nlinarith [Real.pi_pos]
  simpa [planeShape] using this

/-- **The chart of the bigon.** -/
theorem exists_shapeChart : ∃ C : NICE.DiscChart AngleTorus,
    BijOn C.param (closedBall 0 1) (shape '' closedBall 0 1) ∧
      BijOn C.param (ball 0 1) (shape '' ball 0 1) ∧
      BijOn C.param (sphere 0 1) (shape '' sphere 0 1) := by
  have hK : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hF : frontier (closedBall (0 : ℂ) 1) = sphere 0 1 := frontier_closedBall _ one_ne_zero
  have hopen : IsOpen (planeShape '' ball 0 1) := Brouwer.isOpen_image_of_injOn isOpen_ball
    (continuousOn_planeMap.mono ball_subset_closedBall)
    (injOn_planeMap.mono ball_subset_closedBall)
  obtain ⟨Ψ, Φ, -, hΦc, hΨ, hΦ, hlt, heq, hΨd, hΦd⟩ := exists_riemann_of_convex
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (hK ▸ ⟨0, mem_ball_self one_pos⟩) (γ := planeShape) continuousOn_planeMap injOn_planeMap
    (hK ▸ hopen)
  rw [hK] at hlt hΨd
  rw [hF] at heq
  set r : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hr : ∀ z ∈ closedBall (0 : ℂ) 1, r z = z := fun z hz => by
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 hz)]
  have hrm : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  have hrc : Continuous r := ((continuous_const.max continuous_norm).inv₀
    fun z => (lt_max_of_lt_left (one_pos : (0 : ℝ) < 1)).ne').smul continuous_id
  set G : ℂ → AngleTorus := fun z => AngleTorus.proj (Φ (r z))
  have hGeq : EqOn G (AngleTorus.proj ∘ Φ) (closedBall 0 1) := fun z hz => by
    simp [G, hr z hz]
  have hinv : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ (angles (G z)) = z := fun z hz => by
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ z hz
    obtain ⟨h1, h2⟩ := planeShape_mem (mem_closedBall_zero_iff.1 hx)
    rw [hGeq hz, Function.comp_apply, angles_proj, h] <;> rw [← he]
    · exact ⟨by linarith [h1.1, Real.pi_pos], h1.2⟩
    · exact ⟨by linarith [h2.1, Real.pi_pos], by linarith [h2.2, Real.pi_gt_three]⟩
  have himage : ∀ s ⊆ closedBall (0 : ℂ) 1, ∀ t, t ⊆ closedBall (0 : ℂ) 1 →
      Φ '' s = planeShape '' t → G '' s = shape '' t := fun s hs t _ h => by
    rw [(hGeq.mono hs).image_eq, image_comp, h, image_image]
    rfl
  have hKim : Φ '' closedBall 0 1 = planeShape '' closedBall 0 1 := Subset.antisymm
    (image_subset_iff.2 fun w hw => (hΦ w hw).1)
    fun p hp => ⟨Ψ p, (hΨ p hp).1, (hΨ p hp).2⟩
  have hUim : Φ '' ball 0 1 = planeShape '' ball 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => ?_) fun p hp =>
      ⟨Ψ p, mem_ball_zero_iff.2 (hlt p hp), (hΨ p (image_mono ball_subset_closedBall hp)).2⟩
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ w (ball_subset_closedBall hw)
    refine ⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).lt_of_ne fun hx1 => ?_), he⟩
    have := heq _ ⟨x, mem_sphere_zero_iff_norm.2 hx1, he⟩
    rw [h] at this
    exact (mem_ball_zero_iff.1 hw).ne this
  have hSim : Φ '' sphere 0 1 = planeShape '' sphere 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => ?_) fun p hp =>
      ⟨Ψ p, mem_sphere_zero_iff_norm.2 (heq p hp),
        (hΨ p (image_mono sphere_subset_closedBall hp)).2⟩
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ w (sphere_subset_closedBall hw)
    refine ⟨x, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hx).eq_of_not_lt
      fun hx1 => ?_), he⟩
    have := hlt _ ⟨x, mem_ball_zero_iff.2 hx1, he⟩
    rw [h] at this
    exact this.ne (mem_sphere_zero_iff_norm.1 hw)
  have hball := himage _ ball_subset_closedBall _ ball_subset_closedBall hUim
  have hinj : InjOn G (closedBall 0 1) := fun z hz z' hz' h => by
    rw [← hinv z hz, h, hinv z' hz']
  refine ⟨⟨G, fun q => Ψ (angles q), AngleTorus.continuous_proj.comp
    (hΦc.comp_continuous hrc hrm), ?_, hinv, hball ▸ isOpen_shape_ball, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (AngleTorus.proj ∘ Φ) z :=
      (mdifferentiableAt_proj _).comp z
        (mdifferentiableAt_iff_differentiableAt.2 (hΦd.differentiableAt (isOpen_ball.mem_nhds hz)))
    refine (hd.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hGeq (ball_subset_closedBall hw)
  · intro q hq
    rw [hball] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨h1, h2⟩ := planeShape_mem_open (mem_ball_zero_iff.1 hx)
    rw [← proj_planeShape]
    set p := AngleTorus.proj (planeShape x)
    have ha : angles p = planeShape x := angles_proj ⟨h1.1, h1.2.le⟩ ⟨h2.1, h2.2.le⟩
    refine MDifferentiableAt.mdifferentiableWithinAt ((mdifferentiableAt_iff _ _).2 ⟨?_, ?_⟩)
    · have hc : ContinuousAt angles p := by
        have hs1 : (p.1 : ℂ) ∈ slitPlane := by
          rw [mem_slitPlane_iff_arg]
          exact ⟨by rw [show (p.1 : ℂ).arg = (planeShape x).re from
            Circle.arg_exp h1.1 h1.2.le]; exact h1.2.ne, Circle.coe_ne_zero _⟩
        have hs2 : (p.2 : ℂ) ∈ slitPlane := by
          rw [mem_slitPlane_iff_arg]
          exact ⟨by rw [show (p.2 : ℂ).arg = (planeShape x).im from
            Circle.arg_exp h2.1 h2.2.le]; exact h2.2.ne, Circle.coe_ne_zero _⟩
        have k1 : ContinuousAt (fun q : AngleTorus => (q.1 : ℂ).arg) p :=
          ContinuousAt.comp (g := Complex.arg) (f := fun q : AngleTorus => (q.1 : ℂ))
            (continuousAt_arg hs1)
            (continuous_subtype_val.comp AngleTorus.continuous_fst).continuousAt
        have k2 : ContinuousAt (fun q : AngleTorus => (q.2 : ℂ).arg) p :=
          ContinuousAt.comp (g := Complex.arg) (f := fun q : AngleTorus => (q.2 : ℂ))
            (continuousAt_arg hs2)
            (continuous_subtype_val.comp AngleTorus.continuous_snd).continuousAt
        exact (Complex.continuous_ofReal.continuousAt.comp k1).add
          ((Complex.continuous_ofReal.continuousAt.comp k2).mul continuousAt_const)
      refine ContinuousAt.comp ?_ hc
      rw [ha]
      exact (hΨd.differentiableAt (hopen.mem_nhds ⟨x, hx, rfl⟩)).continuousAt
    · set c₀ : ℂ := ((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * I
      have hc0 : c₀ = planeShape x := ha
      have h0 : chartAt ℂ p p = 0 := by
        rw [show chartAt ℂ p = AngleTorus.chart p from rfl, AngleTorus.chart_apply,
          AngleTorus.angleChart_apply, AngleTorus.angleChart_apply]
        simp
      have hev : (fun z => Ψ (angles ((chartAt ℂ p).symm z))) =ᶠ[𝓝 0] fun z => Ψ (z + c₀) := by
        have hw : ∀ᶠ z in 𝓝 (0 : ℂ), (z + c₀).re ∈ Ioo (-π) π ∧ (z + c₀).im ∈ Ioo (-π) π := by
          refine ((Complex.continuous_re.comp (continuous_add_const c₀)).continuousAt.eventually_mem
            (isOpen_Ioo.mem_nhds (by simpa [hc0] using h1))).and
            ((Complex.continuous_im.comp (continuous_add_const c₀)).continuousAt.eventually_mem
              (isOpen_Ioo.mem_nhds (by simpa [hc0] using h2)))
        filter_upwards [hw] with z hz
        rw [show chartAt ℂ p = AngleTorus.chart p from rfl, AngleTorus.chart_symm_eq_proj,
          angles_proj ⟨hz.1.1, hz.1.2.le⟩ ⟨hz.2.1, hz.2.2.le⟩]
      have hd : DifferentiableAt ℂ (fun z => Ψ (z + c₀)) 0 :=
        DifferentiableAt.comp 0 (by
          rw [zero_add, hc0]
          exact hΨd.differentiableAt (hopen.mem_nhds ⟨x, hx, rfl⟩))
          (differentiableAt_id.add_const c₀)
      simpa [writtenInExtChartAt, extChartAt, chartAt_self_eq, Function.comp_def, h0] using
        (hd.congr_of_eventuallyEq hev).differentiableWithinAt (s := univ)
  · show BijOn G (closedBall 0 1) (shape '' closedBall 0 1)
    rw [← himage _ subset_rfl _ subset_rfl hKim]
    exact hinj.bijOn_image
  · show BijOn G (ball 0 1) (shape '' ball 0 1)
    rw [← hball]
    exact (hinj.mono ball_subset_closedBall).bijOn_image
  · show BijOn G (sphere 0 1) (shape '' sphere 0 1)
    rw [← himage _ sphere_subset_closedBall _ sphere_subset_closedBall hSim]
    exact (hinj.mono sphere_subset_closedBall).bijOn_image

end SineBigon

end FloerAnalysis
