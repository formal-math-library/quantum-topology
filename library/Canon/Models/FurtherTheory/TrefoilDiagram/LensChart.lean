/-
Disc charts of the lenses of the diagram of the trefoil.
-/
import Canon.Models.FurtherTheory.TrefoilDiagram.Lens
import Canon.Models.FloerAnalysis.JordanDisc
import Canon.Models.FloerAnalysis.SineBigonChart
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded

/-!
# A disc chart of each lens

The lift of a lens is a closed Jordan domain in a square of side less than a turn, so the Riemann
map gives a disc chart.

## Main results

* `FurtherTheory.TrefoilDiagram.exists_discChart`: a disc chart of an embedded disc in the square.
* `FurtherTheory.TrefoilDiagram.exists_lensChart`: a disc chart with a lens as parametrisation.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Complex Metric Set Filter Topology HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Real

/-- The point of given centred coordinates, read from a complex number. -/
def centred (w : ℂ) : AngleTorus := pt w.re w.im

/-- The centred coordinates of a point, in `(-π, π]`. -/
def coords (q : AngleTorus) : ℂ :=
  (((q.1 / Circle.exp π : Circle) : ℂ).arg : ℂ) + (((q.2 / Circle.exp π : Circle) : ℂ).arg : ℂ) * I

/-- The point of centred coordinates is a projection. -/
theorem centred_eq_proj (w : ℂ) :
    centred w = AngleTorus.proj (w + ((π : ℂ) + (π : ℂ) * I)) := by
  rw [centred, pt_eq_proj]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- The coordinates undo the point on the square of side a turn. -/
theorem coords_centred {w : ℂ} (h₁ : w.re ∈ Ioc (-π) π) (h₂ : w.im ∈ Ioc (-π) π) :
    coords (centred w) = w := by
  simp only [coords, centred, pt, AngleTorus.mk, Circle.exp_add, mul_div_cancel_left]
  rw [Circle.arg_exp h₁.1 h₁.2, Circle.arg_exp h₂.1 h₂.2, Complex.re_add_im]

/-- The point of centred coordinates is holomorphic. -/
theorem mdifferentiableAt_centred (w : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) centred w := by
  rw [show centred = AngleTorus.proj ∘ fun w => w + ((π : ℂ) + (π : ℂ) * I) from
    funext centred_eq_proj]
  exact (SineBigon.mdifferentiableAt_proj _).comp w
    (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.add_const _))

/-- A chart of the torus is a translation of centred coordinates. -/
theorem chartAt_symm_eq_centred (c z : ℂ) :
    (chartAt ℂ (centred c)).symm z = centred (z + c) := by
  rw [show chartAt ℂ (centred c) = AngleTorus.chart (centred c) from rfl,
    AngleTorus.chart_symm_apply]
  simp only [centred, pt, AngleTorus.mk, Complex.add_re, Complex.add_im, ← Circle.exp_add]
  congr 2 <;> ring

/-- **An embedded closed disc in the square of side less than a turn has a disc chart.** -/
theorem exists_discChart {e : ℂ → ℂ} (hc : ContinuousOn e (closedBall 0 1))
    (hi : InjOn e (closedBall 0 1))
    (hsq : ∀ z ∈ closedBall (0 : ℂ) 1, |(e z).re| < π ∧ |(e z).im| < π) :
    ∃ C : NICE.DiscChart AngleTorus,
      NICE.IsParametrisationOf C (centred ∘ e) ∧
        C.param '' ball 0 1 = (centred ∘ e) '' ball 0 1 := by
  have hK : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hF : frontier (closedBall (0 : ℂ) 1) = sphere 0 1 := frontier_closedBall _ one_ne_zero
  have hcoord : ∀ z ∈ closedBall (0 : ℂ) 1, coords (centred (e z)) = e z := fun z hz =>
    coords_centred ⟨(abs_lt.1 (hsq z hz).1).1, (abs_lt.1 (hsq z hz).1).2.le⟩
      ⟨(abs_lt.1 (hsq z hz).2).1, (abs_lt.1 (hsq z hz).2).2.le⟩
  have hopen : IsOpen (e '' ball 0 1) := Brouwer.isOpen_image_of_injOn isOpen_ball
    (hc.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall)
  have hproj : IsOpenMap centred := by
    rw [show centred = AngleTorus.proj ∘ fun w => w + ((π : ℂ) + (π : ℂ) * I) from
      funext centred_eq_proj]
    exact SineBigon.isOpenMap_proj.comp (isOpenMap_add_right _)
  have hcc : Continuous centred :=
    continuous_pt.comp (Complex.continuous_re.prodMk Complex.continuous_im)
  obtain ⟨Ψ, Φ, -, hΦc, hΨ, hΦ, hlt, heq, hΨd, hΦd⟩ := exists_riemann_of_convex
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (hK ▸ ⟨0, mem_ball_self one_pos⟩) (γ := e) hc hi (hK ▸ hopen)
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
  set G : ℂ → AngleTorus := fun z => centred (Φ (r z))
  have hGeq : EqOn G (centred ∘ Φ) (closedBall 0 1) := fun z hz => by simp [G, hr z hz]
  have hinv : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ (coords (G z)) = z := fun z hz => by
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ z hz
    rw [hGeq hz, Function.comp_apply, ← he, hcoord x hx, he, h]
  have himage : ∀ s ⊆ closedBall (0 : ℂ) 1, ∀ t,
      Φ '' s = e '' t → G '' s = (centred ∘ e) '' t := fun s hs t h => by
    rw [(hGeq.mono hs).image_eq, image_comp, h, image_comp]
  have hKim : Φ '' closedBall 0 1 = e '' closedBall 0 1 := Subset.antisymm
    (image_subset_iff.2 fun w hw => (hΦ w hw).1)
    fun p hp => ⟨Ψ p, (hΨ p hp).1, (hΨ p hp).2⟩
  have hUim : Φ '' ball 0 1 = e '' ball 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => ?_) fun p hp =>
      ⟨Ψ p, mem_ball_zero_iff.2 (hlt p hp), (hΨ p (image_mono ball_subset_closedBall hp)).2⟩
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ w (ball_subset_closedBall hw)
    refine ⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).lt_of_ne fun hx1 => ?_), he⟩
    have := heq _ ⟨x, mem_sphere_zero_iff_norm.2 hx1, he⟩
    rw [h] at this
    exact (mem_ball_zero_iff.1 hw).ne this
  have hSim : Φ '' sphere 0 1 = e '' sphere 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => ?_) fun p hp =>
      ⟨Ψ p, mem_sphere_zero_iff_norm.2 (heq p hp),
        (hΨ p (image_mono sphere_subset_closedBall hp)).2⟩
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ w (sphere_subset_closedBall hw)
    refine ⟨x, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hx).eq_of_not_lt
      fun hx1 => ?_), he⟩
    have := hlt _ ⟨x, mem_ball_zero_iff.2 hx1, he⟩
    rw [h] at this
    exact this.ne (mem_sphere_zero_iff_norm.1 hw)
  have hball := himage _ ball_subset_closedBall _ hUim
  have hballOpen : IsOpen ((centred ∘ e) '' ball 0 1) := by
    rw [image_comp]
    exact hproj _ hopen
  refine ⟨⟨G, fun q => Ψ (coords q), hcc.comp (hΦc.comp_continuous hrc hrm), ?_, hinv,
    hball ▸ hballOpen, ?_⟩, ⟨hcc.comp_continuousOn hc, fun z hz z' hz' h => ?_,
      himage _ subset_rfl _ hKim, himage _ sphere_subset_closedBall _ hSim⟩, hball⟩
  · intro z hz
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (centred ∘ Φ) z := (mdifferentiableAt_centred _).comp z
      (mdifferentiableAt_iff_differentiableAt.2 (hΦd.differentiableAt (isOpen_ball.mem_nhds hz)))
    refine (hd.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hGeq (ball_subset_closedBall hw)
  · intro q hq
    rw [hball] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨h1, h2⟩ := hsq x (ball_subset_closedBall hx)
    rw [abs_lt] at h1 h2
    simp only [Function.comp_apply]
    set p := centred (e x)
    have ha : coords p = e x := hcoord x (ball_subset_closedBall hx)
    refine MDifferentiableAt.mdifferentiableWithinAt ((mdifferentiableAt_iff _ _).2 ⟨?_, ?_⟩)
    · have hslit : ∀ {u : ℝ}, u ∈ Ioo (-π) π →
          ((Circle.exp (π + u) / Circle.exp π : Circle) : ℂ) ∈ slitPlane := fun {u} hu => by
        rw [mem_slitPlane_iff_arg]
        refine ⟨?_, Circle.coe_ne_zero _⟩
        rw [Circle.exp_add, mul_div_cancel_left, Circle.arg_exp hu.1 hu.2.le]
        exact hu.2.ne
      have k1 : ContinuousAt (fun q : AngleTorus => ((q.1 / Circle.exp π : Circle) : ℂ).arg) p :=
        ContinuousAt.comp (g := Complex.arg)
          (f := fun q : AngleTorus => ((q.1 / Circle.exp π : Circle) : ℂ))
          (continuousAt_arg (hslit h1))
          (continuous_subtype_val.comp
            (AngleTorus.continuous_fst.div' continuous_const)).continuousAt
      have k2 : ContinuousAt (fun q : AngleTorus => ((q.2 / Circle.exp π : Circle) : ℂ).arg) p :=
        ContinuousAt.comp (g := Complex.arg)
          (f := fun q : AngleTorus => ((q.2 / Circle.exp π : Circle) : ℂ))
          (continuousAt_arg (hslit h2))
          (continuous_subtype_val.comp
            (AngleTorus.continuous_snd.div' continuous_const)).continuousAt
      have hcont : ContinuousAt coords p := (Complex.continuous_ofReal.continuousAt.comp k1).add
        ((Complex.continuous_ofReal.continuousAt.comp k2).mul continuousAt_const)
      refine ContinuousAt.comp ?_ hcont
      rw [ha]
      exact (hΨd.differentiableAt (hopen.mem_nhds ⟨x, hx, rfl⟩)).continuousAt
    · have h0 : chartAt ℂ p p = 0 := by
        rw [show chartAt ℂ p = AngleTorus.chart p from rfl, AngleTorus.chart_apply,
          AngleTorus.angleChart_apply, AngleTorus.angleChart_apply]
        simp
      have hev : (fun z => Ψ (coords ((chartAt ℂ p).symm z))) =ᶠ[𝓝 0] fun z => Ψ (z + e x) := by
        have hw : ∀ᶠ z in 𝓝 (0 : ℂ), (z + e x).re ∈ Ioo (-π) π ∧ (z + e x).im ∈ Ioo (-π) π := by
          refine ((Complex.continuous_re.comp
              (continuous_add_const (e x))).continuousAt.eventually_mem
            (isOpen_Ioo.mem_nhds (by simpa using h1))).and
            ((Complex.continuous_im.comp (continuous_add_const (e x))).continuousAt.eventually_mem
              (isOpen_Ioo.mem_nhds (by simpa using h2)))
        filter_upwards [hw] with z hz
        rw [chartAt_symm_eq_centred, coords_centred ⟨hz.1.1, hz.1.2.le⟩ ⟨hz.2.1, hz.2.2.le⟩]
      have hd : DifferentiableAt ℂ (fun z => Ψ (z + e x)) 0 :=
        DifferentiableAt.comp 0 (by
          rw [zero_add]
          exact hΨd.differentiableAt (hopen.mem_nhds ⟨x, hx, rfl⟩))
          (differentiableAt_id.add_const (e x))
      simpa [writtenInExtChartAt, extChartAt, chartAt_self_eq, Function.comp_def, h0, p] using
        (hd.congr_of_eventuallyEq hev).differentiableWithinAt (s := univ)
  · exact hi hz hz' (by rw [← hcoord z hz, ← hcoord z' hz', show centred (e z) = _ from h]; rfl)

/-- The lens is the point of its lift. -/
theorem centred_comp_planeLens (s : ℝ) : centred ∘ planeLens s = lens s := by
  funext z
  simp [centred, planeLens, lens]

/-- **The chart of a lens.** -/
theorem exists_lensChart {s : ℝ} (hs : |s| = 1) : ∃ C : NICE.DiscChart AngleTorus,
    NICE.IsParametrisationOf C (lens s) ∧ C.param '' ball 0 1 = lens s '' ball 0 1 := by
  rw [← centred_comp_planeLens]
  refine exists_discChart (continuousOn_planeLens s) (fun z hz z' hz' h => ?_) fun z hz => ?_
  · exact injOn_lens hs hz hz' (by rw [← congrFun (centred_comp_planeLens s) z,
      ← congrFun (centred_comp_planeLens s) z']; exact congrArg centred h)
  · obtain ⟨h1, h2⟩ := planeLens_mem hs (mem_closedBall_zero_iff.1 hz)
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

end FurtherTheory.TrefoilDiagram
