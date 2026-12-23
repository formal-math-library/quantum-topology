/-
The upper bigon of a meridian and a sine wave as an embedded disc, and its multiplicity.
-/
import Canon.Models.FloerAnalysis.SineBigonClass
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Mathlib.LinearAlgebra.Complex.Module

/-!
# The shape of the free bigon

## Main definitions

* `FloerAnalysis.SineBigon.shape`: the parametrisation of the bigon by the closed disc.

## Main results

* `FloerAnalysis.SineBigon.hasMultiplicity_bigonDisk_one`: the bigon covers its centre once,
  positively.
* `FloerAnalysis.SineBigon.exists_domain`: the domain of the bigon is one on it and zero outside.
-/

noncomputable section

namespace FloerAnalysis

namespace SineBigon

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel
open scoped Manifold ContDiff Real

/-- The parametrisation of the bigon over the plane. -/
def shape (z : ℂ) : AngleTorus := AngleTorus.proj ((angle z : ℂ) + (height z : ℂ) * I)

/-- The coordinates of the parametrisation. -/
theorem shape_eq (z : ℂ) :
    shape z = AngleTorus.mk (Circle.exp (angle z)) (Circle.exp (height z)) :=
  AngleTorus.proj_ofReal_add _ _

/-- The bigon disk runs through the shape. -/
theorem bigonDisk_eq (z : closedBall (0 : ℂ) 1) : bigonDisk z = single (shape z) := by
  rw [bigonDisk_apply, shape_eq]

/-- The angle of the bigon lies between `0` and `π`. -/
theorem angle_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : angle z ∈ Icc 0 π := by
  obtain ⟨h1, h2⟩ := im_mem hz
  have hπ := Real.pi_pos
  constructor <;> simp only [angle] <;> nlinarith

/-- The height of the bigon lies between `0` and `1`. -/
theorem height_mem_Icc {z : ℂ} (hz : ‖z‖ ≤ 1) : height z ∈ Icc (0 : ℝ) 1 :=
  ⟨(height_mem hz).1, (height_mem hz).2.trans (Real.sin_le_one _)⟩

/-- The plane map of the bigon is continuous. -/
theorem continuousOn_planeMap :
    ContinuousOn (fun z : ℂ => (angle z : ℂ) + (height z : ℂ) * I) (closedBall 0 1) := by
  have ha : Continuous angle := by unfold angle; fun_prop
  exact (Complex.continuous_ofReal.comp ha).continuousOn.add
    ((Complex.continuous_ofReal.comp_continuousOn continuous_height).mul continuousOn_const)

/-- The parametrisation is continuous on the closed disc. -/
theorem continuousOn_shape : ContinuousOn shape (closedBall 0 1) :=
  AngleTorus.continuous_proj.comp_continuousOn continuousOn_planeMap

/-- The square of the imaginary part is below one inside the disc. -/
theorem im_sq_lt {z : ℂ} (hz : ‖z‖ < 1) : z.re ^ 2 + z.im ^ 2 < 1 := by
  have := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at this
  nlinarith [norm_nonneg z]

/-- The square of the imaginary part is at most one on the closed disc. -/
theorem sq_add_sq_le {z : ℂ} (hz : ‖z‖ ≤ 1) : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  have := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at this
  nlinarith [norm_nonneg z]

/-- Away from the corners the slice coordinate needs no cutting off. -/
theorem height_eq {z : ℂ} (hz : ‖z‖ ≤ 1) (hlt : z.im ^ 2 < 1) :
    height z = Real.cos (π / 2 * z.im) / 2 * (1 - z.re / Real.sqrt (1 - z.im ^ 2)) := by
  have hs : |z.re| ≤ Real.sqrt (1 - z.im ^ 2) :=
    Real.abs_le_sqrt (by linarith [sq_add_sq_le hz])
  have hpos : 0 < Real.sqrt (1 - z.im ^ 2) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [height, min_eq_right ((div_le_one hpos).2 h2), max_eq_right ((le_div_iff₀ hpos).2
    (by linarith))]

/-- The cosine is positive away from the corners. -/
theorem cos_pos {z : ℂ} (hlt : z.im ^ 2 < 1) : 0 < Real.cos (π / 2 * z.im) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |z.im| < 1 from (sq_lt_one_iff_abs_lt_one z.im).1 hlt)
  have hπ := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

/-- The plane map of the bigon is injective. -/
theorem injOn_planeMap :
    InjOn (fun z : ℂ => (angle z : ℂ) + (height z : ℂ) * I) (closedBall 0 1) := by
  intro z hz z' hz' h
  have ha : angle z = angle z' := by simpa using congrArg Complex.re h
  have hh : height z = height z' := by simpa using congrArg Complex.im h
  have him : z.im = z'.im := by
    simp only [angle] at ha
    nlinarith [Real.pi_pos]
  have h1 := sq_add_sq_le (mem_closedBall_zero_iff.1 hz)
  have h1' := sq_add_sq_le (mem_closedBall_zero_iff.1 hz')
  refine Complex.ext ?_ him
  by_cases hlt : z.im ^ 2 < 1
  · rw [height_eq (mem_closedBall_zero_iff.1 hz) hlt,
      height_eq (mem_closedBall_zero_iff.1 hz') (him ▸ hlt), him] at hh
    have hc := cos_pos (him ▸ hlt : z'.im ^ 2 < 1)
    have hp : 0 < Real.sqrt (1 - z'.im ^ 2) := Real.sqrt_pos.2 (by rw [← him]; linarith)
    have h2 := mul_left_cancel₀ (by positivity) hh
    rw [sub_right_inj] at h2
    field_simp at h2
    exact h2
  · rw [← him] at h1'
    rw [show z.re = 0 by nlinarith, show z'.re = 0 by nlinarith]

/-- Angles in `[0, π]` are determined by their points on the circle. -/
theorem eq_of_exp_eq {r r' : ℝ} (hr : r ∈ Icc 0 π) (hr' : r' ∈ Icc 0 π)
    (h : Circle.exp r = Circle.exp r') : r = r' := by
  by_contra hne
  refine GenusOneDiagrams.exp_ne_exp hne ?_ h
  rw [abs_lt]
  constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2, Real.pi_pos]

/-- The parametrisation is injective on the closed disc. -/
theorem injOn_shape : InjOn shape (closedBall 0 1) := by
  intro z hz z' hz' h
  rw [shape_eq, shape_eq] at h
  have h1 := angle_mem (mem_closedBall_zero_iff.1 hz)
  have h1' := angle_mem (mem_closedBall_zero_iff.1 hz')
  have h2 := height_mem_Icc (mem_closedBall_zero_iff.1 hz)
  have h2' := height_mem_Icc (mem_closedBall_zero_iff.1 hz')
  have ha := eq_of_exp_eq h1 h1' (congrArg Prod.fst h)
  have hh := eq_of_exp_eq ⟨h2.1, h2.2.trans (by linarith [Real.pi_gt_three])⟩
    ⟨h2'.1, h2'.2.trans (by linarith [Real.pi_gt_three])⟩ (congrArg Prod.snd h)
  exact injOn_planeMap hz hz' (by simp only [ha, hh])

/-- The projection of the plane onto the torus is open. -/
theorem isOpenMap_proj : IsOpenMap AngleTorus.proj :=
  (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap

/-- The image of the open disc is open. -/
theorem isOpen_shape_ball : IsOpen (shape '' ball 0 1) := by
  have h : shape '' ball 0 1 =
      AngleTorus.proj '' ((fun z : ℂ => (angle z : ℂ) + (height z : ℂ) * I) '' ball 0 1) := by
    rw [image_image]
    rfl
  rw [h]
  exact isOpenMap_proj _ (Brouwer.isOpen_image_of_injOn isOpen_ball
    (continuousOn_planeMap.mono ball_subset_closedBall)
    (injOn_planeMap.mono ball_subset_closedBall))

/-- A point of the bigon is on the meridian only on the first arc. -/
theorem re_nonneg_of_mem_flat {z : ℂ} (hz : ‖z‖ ≤ 1) {k : Fin 1}
    (h : shape z ∈ range (TorusSlopes.flat k)) : ‖z‖ = 1 ∧ 0 ≤ z.re := by
  rw [shape_eq] at h
  have h2 := height_mem_Icc hz
  have hh : height z = 0 := eq_of_exp_eq ⟨h2.1, h2.2.trans (by linarith [Real.pi_gt_three])⟩
    ⟨le_rfl, Real.pi_pos.le⟩ ((mem_range_flat.1 h).trans Circle.exp_zero.symm)
  have hle := sq_add_sq_le hz
  have hn : z.re ^ 2 + z.im ^ 2 = 1 ∧ 0 ≤ z.re := by
    by_cases hlt : z.im ^ 2 < 1
    · rw [height_eq hz hlt] at hh
      have hp : 0 < Real.sqrt (1 - z.im ^ 2) := Real.sqrt_pos.2 (by linarith)
      have h1 := (mul_eq_zero.1 hh).resolve_left (by linarith [cos_pos hlt])
      rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hp.ne'] at h1
      exact ⟨by rw [h1, Real.sq_sqrt (by linarith)]; ring, h1 ▸ hp.le⟩
    · constructor <;> nlinarith
  refine ⟨?_, hn.2⟩
  rw [Complex.norm_def, Complex.normSq_apply,
    show z.re * z.re + z.im * z.im = 1 by nlinarith [hn.1],
    Real.sqrt_one]

/-- A point of the bigon is on the wave only on the second arc. -/
theorem re_nonpos_of_mem_wave {z : ℂ} (hz : ‖z‖ ≤ 1) {k : Fin 1}
    (h : shape z ∈ range (wave 1 k)) : ‖z‖ = 1 ∧ z.re ≤ 0 := by
  rw [shape_eq] at h
  have h' := mem_range_wave.1 h
  simp only [AngleTorus.mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h'
  have h1 := angle_mem hz
  have h2 := height_mem_Icc hz
  have hh : height z = Real.sin (angle z) := eq_of_exp_eq
    ⟨h2.1, h2.2.trans (by linarith [Real.pi_gt_three])⟩
    ⟨Real.sin_nonneg_of_mem_Icc h1, (Real.sin_le_one _).trans (by linarith [Real.pi_gt_three])⟩ h'
  have hle := sq_add_sq_le hz
  have hn : z.re ^ 2 + z.im ^ 2 = 1 ∧ z.re ≤ 0 := by
    by_cases hlt : z.im ^ 2 < 1
    · rw [height_eq hz hlt, sin_angle] at hh
      have hc := cos_pos hlt
      have hp : 0 < Real.sqrt (1 - z.im ^ 2) := Real.sqrt_pos.2 (by linarith)
      have h1 : z.re = -Real.sqrt (1 - z.im ^ 2) := by
        have h3 : (1 - z.re / Real.sqrt (1 - z.im ^ 2)) = 2 :=
          mul_left_cancel₀ (show Real.cos (π / 2 * z.im) / 2 ≠ 0 by positivity) (by linarith)
        have h4 : z.re / Real.sqrt (1 - z.im ^ 2) = -1 := by linarith
        rw [div_eq_iff hp.ne'] at h4
        linarith
      exact ⟨by rw [h1, neg_sq, Real.sq_sqrt (by linarith)]; ring, by linarith⟩
    · constructor <;> nlinarith
  refine ⟨?_, hn.2⟩
  rw [Complex.norm_def, Complex.normSq_apply,
    show z.re * z.re + z.im * z.im = 1 by nlinarith [hn.1],
    Real.sqrt_one]

/-- The open bigon is off both curves. -/
theorem shape_mem_offCurves {z : ℂ} (hz : ‖z‖ < 1) :
    shape z ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1) := by
  rintro (h | h)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hz.ne (re_nonneg_of_mem_flat hz.le hk).1
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hz.ne (re_nonpos_of_mem_wave hz.le hk).1

/-- The lower point is outside the closed bigon. -/
theorem lowerPoint_notMem : lowerPoint ∉ shape '' closedBall 0 1 := by
  rintro ⟨z, hz, h⟩
  rw [shape_eq] at h
  obtain ⟨h0, h1⟩ := height_mem_Icc (mem_closedBall_zero_iff.1 hz)
  refine GenusOneDiagrams.exp_ne_exp (x := height z) (y := -(1 / 2)) (by linarith) ?_
    (congrArg Prod.snd h)
  rw [abs_of_nonneg (by linarith)]
  linarith [Real.pi_gt_three]

/-- The derivative of the plane map of the bigon at the centre. -/
theorem hasFDerivAt_planeMap :
    HasFDerivAt (fun z : ℂ => (angle z : ℂ) + (height z : ℂ) * I)
      (Complex.reCLM.smulRight (((-(1 / 2) : ℝ) : ℂ) * I) +
        Complex.imCLM.smulRight ((π / 2 : ℝ) : ℂ)) 0 := by
  have hre : HasFDerivAt Complex.re Complex.reCLM 0 := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM 0 := Complex.imCLM.hasFDerivAt
  have ha : HasFDerivAt angle ((π / 2) • Complex.imCLM) 0 := (him.const_add 1).const_mul (π / 2)
  have hc : HasFDerivAt (fun z : ℂ => Real.cos (π / 2 * z.im) / 2) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have h := ((him.const_mul (π / 2)).cos).mul_const (2 : ℝ)⁻¹
    simpa [div_eq_mul_inv] using h
  have hq : HasFDerivAt (fun z : ℂ => z.re / Real.sqrt (1 - z.im ^ 2)) Complex.reCLM 0 := by
    have hR : DifferentiableAt ℝ (fun z : ℂ => (Real.sqrt (1 - z.im ^ 2))⁻¹) 0 :=
      ((differentiableAt_const _).sub (him.differentiableAt.pow 2)).sqrt (by simp) |>.inv (by simp)
    have h := hre.mul hR.hasFDerivAt
    simp only [div_eq_mul_inv]
    simpa [Pi.mul_def] using h
  have hh : HasFDerivAt height (-(1 / 2 : ℝ) • Complex.reCLM) 0 := by
    have h := hc.mul (hq.const_sub 1)
    have h' : HasFDerivAt (fun z : ℂ => Real.cos (π / 2 * z.im) / 2 *
        (1 - z.re / Real.sqrt (1 - z.im ^ 2))) (-(1 / 2 : ℝ) • Complex.reCLM) 0 := by
      refine h.congr_fderiv ?_
      ext v
      simp
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with z hz
    have hz' := mem_ball_zero_iff.1 hz
    exact height_eq hz'.le (by nlinarith [im_sq_lt hz'])
  have h := (Complex.ofRealCLM.hasFDerivAt.comp 0 ha).add
    ((Complex.ofRealCLM.hasFDerivAt.comp 0 hh).mul_const I)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  apply Complex.ext <;> simp <;> ring

/-- **The bigon covers its centre once, positively.** -/
theorem hasMultiplicity_bigonDisk_one :
    HasMultiplicity SymmetricProductSpace.mk (shape 0) bigonDisk 1 := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hext : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1),
      diskExtension bigonDisk z = single (shape z) := fun z hz => by
    rw [diskExtension, dif_pos hz, bigonDisk_eq]
  refine ⟨{0}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [Finset.mem_singleton, hext z hz]
    constructor
    · rintro ⟨p, hp, k, hk⟩
      exact injOn_shape hz h0 (by
        rw [← congrFun (TorusModel.mk_injective hp) k, hk])
    · rintro rfl
      exact ⟨_, rfl, 0, rfl⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨by simp, fun p hp => ?_, shape, Complex.reCLM.smulRight (((-(1 / 2) : ℝ) : ℂ) * I) +
      Complex.imCLM.smulRight ((π / 2 : ℝ) : ℂ), rfl, ?_, ?_, ?_, Or.inl rfl, ?_⟩
    · rw [hext 0 h0] at hp
      exact ⟨0, congrFun (TorusModel.mk_injective hp) 0, fun _ _ => Subsingleton.elim _ _⟩
    · exact (continuousOn_shape.mono ball_subset_closedBall).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with z hz
      exact ⟨_, (hext z (ball_subset_closedBall hz)).symm, 0, rfl⟩
    · obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (shape 0)
        ((angle 0 : ℂ) + (height 0 : ℂ) * I) (mem_chart_source ℂ (shape 0))
      refine (hasFDerivAt_planeMap.add_const c).congr_of_eventuallyEq ?_
      exact hasFDerivAt_planeMap.continuousAt.eventually hc
    · rw [Int.cast_one, one_mul, ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Real.pi_pos]

/-- The bigon avoids the points outside it. -/
theorem hasMultiplicity_bigonDisk_zero {q : AngleTorus} (hq : q ∉ shape '' closedBall 0 1) :
    HasMultiplicity SymmetricProductSpace.mk q bigonDisk 0 := by
  refine ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (by simp), by simp, by simp⟩
  rintro ⟨p, hp, k, hk⟩
  rw [diskExtension, dif_pos hz, bigonDisk_eq] at hp
  exact hq ⟨z, hz, by rw [← hk, ← congrFun (TorusModel.mk_injective hp) k]⟩

/-- **The domain of the bigon** is one on it and zero outside. -/
theorem exists_domain :
    ∃ f : AngleTorus → ℤ, IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) bigonClass f ∧
      (∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
        q ∈ shape '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
        q ∉ shape '' closedBall 0 1 → f q = 0 := by
  obtain ⟨f, hf⟩ := exists_isDomain bigonClass
  refine ⟨f, hf, fun q hq hqs => ?_, fun q hq hqs => ?_⟩
  · have h1 : f (shape 0) = 1 := ((hf _ (shape_mem_offCurves (by simp)) 1).1
      ⟨bigonDisk, isWhitneyDisk_bigonDisk, rfl, hasMultiplicity_bigonDisk_one⟩).symm
    rw [← h1]
    refine hf.eq_of_mem_connectedComponentIn
      (fun k => diagram.isClosed_circles k |>.1) (fun k => diagram.isClosed_circles k |>.2)
      (shape_mem_offCurves (by simp)) ?_
    exact ((convex_ball (0 : ℂ) 1).isPreconnected.image shape
      (continuousOn_shape.mono ball_subset_closedBall)).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_ball_self one_pos))
      (by rintro _ ⟨z, hz, rfl⟩; exact shape_mem_offCurves (mem_ball_zero_iff.1 hz)) hqs
  · exact ((hf q hq 0).1
      ⟨bigonDisk, isWhitneyDisk_bigonDisk, rfl, hasMultiplicity_bigonDisk_zero hqs⟩).symm

end SineBigon

end FloerAnalysis
