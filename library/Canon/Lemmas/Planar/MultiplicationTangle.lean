/-
The multiplication 1-tangle of the planar operad: its strings, discs, shading and stars.
-/
import Canon.Lemmas.Planar.AxisRegions
import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# The multiplication `1`-tangle

The picture of the multiplication `1`-tangle in the closed unit disc, built as a
`PlanarAlgebra.PlanarTangle` for the tests of the pictures in the plane.

* `PlanarAlgebra.MulPicture.mulCurves`: three arcs of the imaginary axis, from `i` to `3 i / 4`,
  from `i / 4` to `-i / 4` and from `-3 i / 4` to `-i`.
* `PlanarAlgebra.MulPicture.mulDiagram`: the discs `D₁` and `D₂` of radius `1 / 4` about `i / 2`
  and `-i / 2`, each disc of colour `1` with its marked points on the imaginary axis.  Its
  complement is the open unit disc without the imaginary axis and the two discs, and has two
  regions, to the right and to the left of the axis.
* `PlanarAlgebra.MulPicture.mulTangle`: black on the right, white on the left, and the star of
  each of the three discs the left half of its circle.
* `PlanarAlgebra.MulPicture.renumberTangle T σ`: a tangle with its internal discs renumbered,
  and `PlanarAlgebra.MulPicture.mulTangleSwap`, the multiplication tangle with its two internal
  discs exchanged.
-/

open Set Complex Metric PlanarCurve
open scoped ContDiff Real

namespace PlanarAlgebra.MulPicture

/-- The heights at which the three arcs of the multiplication tangle start. -/
noncomputable def mulTop : Fin 3 → ℝ := ![1, 1 / 4, -3 / 4]

/-- The heights at which the three arcs of the multiplication tangle end. -/
noncomputable def mulBot : Fin 3 → ℝ := ![3 / 4, -1 / 4, -1]

/-- Each arc of the multiplication tangle ends below the height at which it starts. -/
theorem mulBot_lt_mulTop (a : Fin 3) : mulBot a < mulTop a := by
  fin_cases a <;> norm_num [mulTop, mulBot]

/-- The arc `a` of the multiplication tangle: the segment of the imaginary axis from the height
`mulTop a` down to the height `mulBot a`. -/
noncomputable def mulArc (a : Fin 3) (t : ℝ) : ℂ := axisPt (mulTop a + (mulBot a - mulTop a) * t)

/-- The arc `mulArc a` has the constant derivative `axisPt (mulBot a - mulTop a)`. -/
theorem hasDerivAt_mulArc (a : Fin 3) (t : ℝ) :
    HasDerivAt (mulArc a) (axisPt (mulBot a - mulTop a)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (mulBot a - mulTop a) * t) (mulBot a - mulTop a) t := by
    simpa using (hasDerivAt_id t).const_mul (mulBot a - mulTop a)
  have h : HasDerivAt (fun t : ℝ => mulTop a + (mulBot a - mulTop a) * t)
      (mulBot a - mulTop a) t := h1.const_add (mulTop a)
  exact (h.ofReal_comp).mul_const I

/-- For `t` in the unit interval, the height of `mulArc a t` lies between `mulBot a` and `mulTop a`.
-/
theorem mulArc_im_mem (a : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mulArc a t).im ∈ Icc (mulBot a) (mulTop a) := by
  rw [mulArc, axisPt_im]
  have := mulBot_lt_mulTop a
  constructor <;> nlinarith [ht.1, ht.2]

/-- The image of the unit interval under `mulArc a` is the segment of the imaginary axis between the
heights `mulBot a` and `mulTop a`. -/
theorem mem_image_mulArc (a : Fin 3) (z : ℂ) :
    z ∈ mulArc a '' Icc 0 1 ↔ z.re = 0 ∧ z.im ∈ Icc (mulBot a) (mulTop a) := by
  have hlt := mulBot_lt_mulTop a
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨axisPt_re _, mulArc_im_mem a ht⟩
  · rintro ⟨hre, him⟩
    refine ⟨(mulTop a - z.im) / (mulTop a - mulBot a), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [him.2]) (by linarith)
    · rw [div_le_one (by linarith)]; linarith [him.1]
    · conv_rhs => rw [eq_axisPt hre]
      rw [mulArc]
      congr 1
      have hne : mulTop a - mulBot a ≠ 0 := by linarith
      field_simp
      ring

/-- The three arcs of the multiplication `1`-tangle, on the imaginary axis: from `i` to `3i/4`,
from `i/4` to `-i/4` and from `-3i/4` to `-i`. -/
noncomputable def mulCurves : CurveSystem where
  m := 3
  l := 0
  curve := Sum.elim mulArc fun c => c.elim0
  smooth := by
    rintro (a | c)
    · exact (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_const.mul contDiff_id))).mul contDiff_const
    · exact c.elim0
  regular := by
    rintro (a | c) t
    · show deriv (mulArc a) t ≠ 0
      rw [(hasDerivAt_mulArc a t).deriv]
      intro h
      have := congrArg Complex.im h
      rw [axisPt_im] at this
      simp at this
      linarith [mulBot_lt_mulTop a]
    · exact c.elim0
  injOn_arc := fun a s _ t _ h => by
    have h' := congrArg Complex.im (show mulArc a s = mulArc a t from h)
    rw [mulArc, mulArc, axisPt_im, axisPt_im] at h'
    have := mulBot_lt_mulTop a
    nlinarith
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := by
    rintro (a | c) (b | c') hab
    · rw [Set.disjoint_left]
      intro z hz hz'
      have h1 := ((mem_image_mulArc a z).1 hz).2
      have h2 := ((mem_image_mulArc b z).1 hz').2
      have hne : a ≠ b := fun h => hab (by rw [h])
      fin_cases a <;> fin_cases b <;> simp [mulTop, mulBot] at h1 h2 hne <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact c'.elim0
    · exact c.elim0
    · exact c.elim0

/-- The support of `mulCurves` is the union of the three segments of the imaginary axis between the
heights `mulBot a` and `mulTop a`. -/
theorem mem_mulCurves_support (z : ℂ) :
    z ∈ mulCurves.support ↔ z.re = 0 ∧ ∃ a, z.im ∈ Icc (mulBot a) (mulTop a) := by
  simp only [CurveSystem.support, mem_iUnion]
  constructor
  · rintro ⟨a | c, h⟩
    · exact ⟨((mem_image_mulArc a z).1 h).1, a, ((mem_image_mulArc a z).1 h).2⟩
    · exact c.elim0
  · rintro ⟨hre, a, ha⟩
    exact ⟨.inl a, (mem_image_mulArc a z).2 ⟨hre, ha⟩⟩

/-- The end `(a, b)` of the arcs of `mulCurves` is the point of the imaginary axis at the height
`mulBot a` when `b` is true and `mulTop a` otherwise. -/
theorem mulCurves_endpoint (a : Fin 3) (b : Bool) :
    mulCurves.endpoint (a, b) = axisPt (bif b then mulBot a else mulTop a) := by
  cases b <;> simp [CurveSystem.endpoint, mulCurves, mulArc]

/-- The chart `z ↦ z / 4 + c` of the disc of radius `1 / 4` about `c`. -/
noncomputable def quarterAt (c : ℂ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (1 / 4 : ℂ) (by norm_num)).trans (Homeomorph.addRight c)

/-- The chart `quarterAt c` sends `z` to `1 / 4 * z + c`. -/
theorem quarterAt_apply (c z : ℂ) : quarterAt c z = 1 / 4 * z + c := rfl

/-- The inverse of the chart `quarterAt c` sends `w` to `4 * (w - c)`. -/
theorem quarterAt_symm_apply (c w : ℂ) : (quarterAt c).symm w = 4 * (w - c) := by
  rw [Homeomorph.symm_apply_eq, quarterAt_apply]
  ring

/-- The chart `z ↦ z / 4 + c` is an orientation-preserving diffeomorphism. -/
theorem isOrientedDiffeo_quarterAt (c : ℂ) : IsOrientedDiffeo (quarterAt c) := by
  have hs : ⇑(quarterAt c).symm = fun w => (4 : ℂ) * (w - c) := funext (quarterAt_symm_apply c)
  refine ⟨(contDiff_const.mul contDiff_id).add contDiff_const, ?_, fun z => ?_⟩
  · rw [hs]
    exact contDiff_const.mul (contDiff_id.sub contDiff_const)
  · have h : fderiv ℝ (⇑(quarterAt c)) z = ContinuousLinearMap.mul ℝ ℂ (1 / 4) := by
      show fderiv ℝ (fun w : ℂ => 1 / 4 * w + c) z = _
      rw [fderiv_add_const]
      exact (ContinuousLinearMap.mul ℝ ℂ (1 / 4)).hasFDerivAt.fderiv
    have h' : ((ContinuousLinearMap.mul ℝ ℂ (1 / 4 : ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.mul ℝ ℂ (1 / 4) := rfl
    rw [h, h', ← Algebra.coe_lmul_eq_mul, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 (by norm_num)

/-- The chart `quarterAt c` sends the closed unit disc onto the closed disc of radius `1 / 4` about
`c`. -/
theorem quarterAt_image_closedBall (c : ℂ) :
    quarterAt c '' closedBall 0 1 = closedBall c (1 / 4) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, dist_eq_norm, quarterAt_apply, add_sub_cancel_right, norm_mul]
    norm_num
    linarith
  · intro hw
    rw [mem_closedBall, dist_eq_norm] at hw
    refine ⟨4 * (w - c), ?_, by rw [quarterAt_apply]; ring⟩
    rw [mem_closedBall_zero_iff, norm_mul]
    norm_num
    linarith

/-- The chart `quarterAt c` sends the unit circle onto the circle of radius `1 / 4` about `c`. -/
theorem quarterAt_image_sphere (c : ℂ) : quarterAt c '' sphere 0 1 = sphere c (1 / 4) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_sphere, dist_eq_norm, quarterAt_apply, add_sub_cancel_right, norm_mul, hz]
    norm_num
  · intro hw
    rw [mem_sphere, dist_eq_norm] at hw
    refine ⟨4 * (w - c), ?_, by rw [quarterAt_apply]; ring⟩
    rw [mem_sphere_zero_iff_norm, norm_mul, hw]
    norm_num

/-- The derivative of the inverse of the chart `quarterAt c` is multiplication by `4`. -/
theorem fderiv_quarterAt_symm (c p v : ℂ) : fderiv ℝ (⇑(quarterAt c).symm) p v = 4 * v := by
  have h : ⇑(quarterAt c).symm = fun w => (4 : ℂ) * (w - c) := funext (quarterAt_symm_apply c)
  have hd : HasFDerivAt (fun w : ℂ => (4 : ℂ) * (w - c))
      ((4 : ℂ) • ContinuousLinearMap.id ℝ ℂ) p := ((hasFDerivAt_id p).sub_const c).const_mul _
  rw [h, hd.fderiv]
  simp

/-- The charts of the three discs of the multiplication tangle: the unit disc, the disc `D₁` of
radius `1 / 4` about `i / 2` and the disc `D₂` of radius `1 / 4` about `-i / 2`. -/
noncomputable def mulChart : Fin 3 → ℂ ≃ₜ ℂ :=
  ![Homeomorph.refl ℂ, quarterAt (axisPt (1 / 2)), quarterAt (axisPt (-1 / 2))]

open Classical in
/-- The marked points of the three discs of the multiplication tangle. -/
noncomputable def mulMarks : Fin 3 → Finset ℂ :=
  ![{axisPt 1, axisPt (-1)}, {axisPt (3 / 4), axisPt (1 / 4)},
    {axisPt (-1 / 4), axisPt (-3 / 4)}]

/-- The charts of the two internal discs send the closed unit disc onto the closed discs of radius
`1 / 4` about `i / 2` and `-i / 2`. -/
theorem mulChart_image_closedBall_succ (i : Fin 2) :
    mulChart i.succ '' closedBall 0 1 = closedBall (axisPt (![1 / 2, -1 / 2] i)) (1 / 4) := by
  fin_cases i <;> simp [mulChart, quarterAt_image_closedBall]

/-- The radius of the disc `i` of the multiplication tangle is `1 / mulScale i`. -/
noncomputable def mulScale : Fin 3 → ℝ := ![1, 4, 4]

/-- The centre of the disc `i` of the multiplication tangle is at the height `mulCentre i`. -/
noncomputable def mulCentre : Fin 3 → ℝ := ![0, 1 / 2, -1 / 2]

/-- The inverse of the chart of the disc `i` sends the point of height `y` of the imaginary axis to
the point of height `mulScale i * (y - mulCentre i)`. -/
theorem mulChart_symm_axisPt (i : Fin 3) (y : ℝ) :
    (mulChart i).symm (axisPt y) = axisPt (mulScale i * (y - mulCentre i)) := by
  fin_cases i
  · simp [mulChart, mulScale, mulCentre]
  · show (quarterAt (axisPt (1 / 2))).symm (axisPt y) = _
    rw [quarterAt_symm_apply, axisPt_sub, ← Complex.ofReal_ofNat, ofReal_mul_axisPt]
    simp [mulScale, mulCentre]
  · show (quarterAt (axisPt (-1 / 2))).symm (axisPt y) = _
    rw [quarterAt_symm_apply, axisPt_sub, ← Complex.ofReal_ofNat, ofReal_mul_axisPt]
    simp [mulScale, mulCentre]

/-- The derivative of the inverse of the chart of the disc `i` multiplies a vector along the
imaginary axis by `mulScale i`. -/
theorem fderiv_mulChart_symm (i : Fin 3) (p : ℂ) (v : ℝ) :
    fderiv ℝ (⇑(mulChart i).symm) p (axisPt v) = axisPt (mulScale i * v) := by
  fin_cases i
  · have h : fderiv ℝ (⇑(Homeomorph.refl ℂ).symm) p = ContinuousLinearMap.id ℝ ℂ := fderiv_id
    show fderiv ℝ (⇑(Homeomorph.refl ℂ).symm) p (axisPt v) = _
    rw [h]
    simp [mulScale]
  · show fderiv ℝ (⇑(quarterAt (axisPt (1 / 2))).symm) p (axisPt v) = _
    rw [fderiv_quarterAt_symm, ← Complex.ofReal_ofNat, ofReal_mul_axisPt]
    simp [mulScale]
  · show fderiv ℝ (⇑(quarterAt (axisPt (-1 / 2))).symm) p (axisPt v) = _
    rw [fderiv_quarterAt_symm, ← Complex.ofReal_ofNat, ofReal_mul_axisPt]
    simp [mulScale]

/-- The chart of the disc `i` sends the unit circle onto the circle of radius `1 / mulScale i` about
the point of height `mulCentre i` of the imaginary axis. -/
theorem mulChart_image_sphere (i : Fin 3) :
    mulChart i '' sphere 0 1 = sphere (axisPt (mulCentre i)) (1 / mulScale i) := by
  fin_cases i
  · simp [mulChart, mulCentre, mulScale, axisPt]
  · simp [mulChart, mulCentre, mulScale, quarterAt_image_sphere]
  · simp [mulChart, mulCentre, mulScale, quarterAt_image_sphere]

/-- The height of the end `(a, b)` of the arcs of the multiplication tangle. -/
noncomputable def mulEnd (x : Fin 3 × Bool) : ℝ := bif x.2 then mulBot x.1 else mulTop x.1

/-- The disc that carries the end `(a, b)`: an arc runs from the disc `a` to the disc `a + 1`,
the outer disc coming after `D₂`. -/
def mulDisc (x : Fin 3 × Bool) : Fin 3 := bif x.2 then x.1 + 1 else x.1

/-- The end `x` of the arcs of `mulCurves` is the point of height `mulEnd x` of the imaginary axis.
-/
theorem mulCurves_endpoint' (x : Fin mulCurves.m × Bool) :
    mulCurves.endpoint x = axisPt (mulEnd x) :=
  mulCurves_endpoint x.1 x.2

/-- The six ends of the arcs of the multiplication tangle have different heights. -/
theorem mulEnd_injective : Function.Injective mulEnd := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  fin_cases a <;> fin_cases a' <;> cases b <;> cases b' <;>
    simp [mulEnd, mulTop, mulBot] at h ⊢ <;> norm_num at h

/-- The end `x` of the arcs is a marked point of the disc `mulDisc x`. -/
theorem mulEnd_mem_mulMarks (x : Fin 3 × Bool) : axisPt (mulEnd x) ∈ mulMarks (mulDisc x) := by
  obtain ⟨a, b⟩ := x
  fin_cases a <;> cases b <;> simp [mulEnd, mulDisc, mulMarks, mulTop, mulBot]

/-- Every marked point of the disc `i` is an end `x` of the arcs with `mulDisc x = i`. -/
theorem exists_mulEnd_of_mem_mulMarks {i : Fin 3} {p : ℂ} (hp : p ∈ mulMarks i) :
    ∃ x, mulDisc x = i ∧ axisPt (mulEnd x) = p := by
  fin_cases i <;> simp only [mulMarks, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.mem_insert,
    Finset.mem_singleton] at hp
  · rcases hp with rfl | rfl
    · exact ⟨(0, false), rfl, by simp [mulEnd, mulTop]⟩
    · exact ⟨(2, true), rfl, by simp [mulEnd, mulBot]⟩
  · rcases hp with rfl | rfl
    · exact ⟨(0, true), rfl, by simp [mulEnd, mulBot]⟩
    · exact ⟨(1, false), rfl, by simp [mulEnd, mulTop]⟩
  · rcases hp with rfl | rfl
    · exact ⟨(1, true), rfl, by simp [mulEnd, mulBot]⟩
    · exact ⟨(2, false), rfl, by simp [mulEnd, mulTop]⟩

/-- No end of the arcs is at the height of the centre of a disc. -/
theorem mulEnd_ne_mulCentre (x : Fin 3 × Bool) (i : Fin 3) : mulEnd x - mulCentre i ≠ 0 := by
  obtain ⟨a, b⟩ := x
  fin_cases a <;> cases b <;> fin_cases i <;> simp [mulEnd, mulCentre, mulTop, mulBot] <;>
    norm_num

/-- The arc `a` of `mulCurves` has the constant derivative `axisPt (mulBot a - mulTop a)`. -/
theorem deriv_mulCurves (a : Fin mulCurves.m) (t : ℝ) :
    deriv (mulCurves.curve (.inl a)) t = axisPt (mulBot a - mulTop a) :=
  (hasDerivAt_mulArc a t).deriv

open Classical in
/-- The diagram of the multiplication `1`-tangle: the discs `D₁` and `D₂` of radius `1 / 4`
about `i / 2` and `-i / 2`, every disc of colour `1`, marked points where the imaginary axis
meets the three circles, and the three arcs of the imaginary axis between the discs. -/
noncomputable def mulDiagram : PlanarDiagram where
  n := 2
  chart := mulChart
  chart_diffeo := fun i => by
    fin_cases i
    · refine ⟨contDiff_id, contDiff_id, fun z => ?_⟩
      have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
      show 0 < LinearMap.det (fderiv ℝ (⇑(Homeomorph.refl ℂ)) z : ℂ →ₗ[ℝ] ℂ)
      rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
      exact zero_lt_one
    · exact isOrientedDiffeo_quarterAt _
    · exact isOrientedDiffeo_quarterAt _
  chart_zero := rfl
  inside := fun i => by
    rw [mulChart_image_closedBall_succ]
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have hc : ‖axisPt (![1 / 2, -1 / 2] i)‖ = 1 / 2 := by
      rw [norm_axisPt]
      fin_cases i <;> norm_num
    calc ‖z‖ = ‖(z - axisPt (![1 / 2, -1 / 2] i)) + axisPt (![1 / 2, -1 / 2] i)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖z - axisPt (![1 / 2, -1 / 2] i)‖ + ‖axisPt (![1 / 2, -1 / 2] i)‖ := norm_add_le _ _
      _ < 1 := by rw [hc]; linarith
  disjoint := fun i j hij => by
    show Disjoint (mulChart i.succ '' closedBall 0 1) (mulChart j.succ '' closedBall 0 1)
    rw [mulChart_image_closedBall_succ, mulChart_image_closedBall_succ]
    apply closedBall_disjoint_closedBall
    rw [dist_axisPt]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  colour := fun _ => 1
  marks := mulMarks
  card_marks := fun i => by
    fin_cases i <;> exact Finset.card_pair (axisPt_injective.ne (by norm_num))
  marks_sub := fun i p hp => by
    obtain ⟨x, rfl, rfl⟩ := exists_mulEnd_of_mem_mulMarks (Finset.mem_coe.1 hp)
    rw [mulChart_image_sphere, mem_sphere, dist_axisPt]
    obtain ⟨a, b⟩ := x
    fin_cases a <;> cases b <;> simp [mulEnd, mulDisc, mulCentre, mulScale, mulTop, mulBot] <;>
      norm_num
  curves := mulCurves
  interior := by
    rintro z ⟨hz, hne⟩
    obtain ⟨hre, a, ha⟩ := (mem_mulCurves_support z).1 hz
    have hz' := eq_axisPt hre
    have h1 : z.im ≠ mulTop a := fun h => hne ⟨(a, false), by
      rw [mulCurves_endpoint, hz', h]; rfl⟩
    have h2 : z.im ≠ mulBot a := fun h => hne ⟨(a, true), by
      rw [mulCurves_endpoint, hz', h]; rfl⟩
    have h3 : mulBot a < z.im := lt_of_le_of_ne ha.1 (Ne.symm h2)
    have h4 : z.im < mulTop a := lt_of_le_of_ne ha.2 h1
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hz', norm_axisPt, abs_lt]
      fin_cases a <;> simp [mulTop, mulBot] at h3 h4 <;> constructor <;> linarith
    · simp only [mem_iUnion, not_exists]
      intro i
      rw [mulChart_image_closedBall_succ, hz', mem_closedBall, dist_axisPt, not_le]
      fin_cases a <;> fin_cases i <;> simp [mulTop, mulBot] at h3 h4 ⊢ <;>
        rw [lt_abs] <;> first | (left; linarith) | (right; linarith)
  transversal := fun x i _ => by
    rw [mulCurves_endpoint', mulChart_symm_axisPt, deriv_mulCurves, fderiv_mulChart_symm,
      conj_axisPt_mul_re]
    have hs : mulScale i ≠ 0 := by fin_cases i <;> simp [mulScale]
    exact mul_ne_zero (mul_ne_zero hs (mulEnd_ne_mulCentre x i))
      (mul_ne_zero hs (by linarith [mulBot_lt_mulTop x.1]))
  ends := by
    refine ⟨fun x _ => ⟨mulDisc x, ?_⟩, fun x _ y _ h => ?_, fun p ⟨i, hi⟩ => ?_⟩
    · rw [mulCurves_endpoint']
      exact mulEnd_mem_mulMarks x
    · rw [mulCurves_endpoint', mulCurves_endpoint'] at h
      exact mulEnd_injective (axisPt_injective h)
    · obtain ⟨x, -, rfl⟩ := exists_mulEnd_of_mem_mulMarks hi
      exact ⟨x, trivial, mulCurves_endpoint' x⟩

/-- The internal discs of `mulDiagram` are the closed discs of radius `1 / 4` about `i / 2` and `-i
/ 2`. -/
theorem mulDiagram_disc_succ (i : Fin mulDiagram.n) :
    mulDiagram.disc i.succ = closedBall (axisPt (![1 / 2, -1 / 2] i)) (1 / 4) :=
  mulChart_image_closedBall_succ i

/-- The complement of the multiplication diagram: the points of the open unit disc off the
imaginary axis and outside the two internal discs. -/
theorem mem_mulDiagram_complement (z : ℂ) :
    z ∈ mulDiagram.complement ↔ z.re ^ 2 + z.im ^ 2 < 1 ∧ z.re ≠ 0 ∧
      1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧ 1 / 16 < z.re ^ 2 + (z.im - -1 / 2) ^ 2 := by
  have hd : z ∈ ⋃ i : Fin mulDiagram.n, mulDiagram.disc i.succ ↔
      dist z (axisPt (1 / 2)) ≤ 1 / 4 ∨ dist z (axisPt (-1 / 2)) ≤ 1 / 4 := by
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [mulDiagram_disc_succ, mem_closedBall] at hi
      have hi2 : (i : ℕ) < 2 := i.isLt
      obtain ⟨_ | _ | k, hk⟩ := i
      · exact Or.inl hi
      · exact Or.inr hi
      · exact absurd hi2 (by simp)
    · rintro (h | h)
      · exact ⟨(0 : Fin 2), (mulDiagram_disc_succ (0 : Fin 2)).symm ▸ mem_closedBall.2 h⟩
      · exact ⟨(1 : Fin 2), (mulDiagram_disc_succ (1 : Fin 2)).symm ▸ mem_closedBall.2 h⟩
  rw [PlanarDiagram.complement, mem_sdiff, mem_ball_zero_iff, mem_union, hd, norm_lt_one_iff,
    ← lt_dist_axisPt_iff, ← lt_dist_axisPt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h2
    refine ⟨h1, fun hre => ?_, h2.2.1, h2.2.2⟩
    have hns : ∀ a, z.im ∉ Icc (mulBot a) (mulTop a) := fun a ha =>
      h2.1 ((mem_mulCurves_support z).2 ⟨hre, a, ha⟩)
    have h3 := (lt_dist_axisPt_iff z (1 / 2)).1 h2.2.1
    have h4 := (lt_dist_axisPt_iff z (-1 / 2)).1 h2.2.2
    rw [hre] at h1 h3 h4
    have ha0 := hns 0
    have ha1 := hns 1
    have ha2 := hns 2
    simp only [mulTop, mulBot, mem_Icc, not_and, not_le, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at ha0 ha1 ha2
    by_cases hA : 3 / 4 ≤ z.im
    · nlinarith [ha0 hA]
    · by_cases hB : -1 / 4 ≤ z.im
      · by_cases hC : z.im ≤ 1 / 4
        · linarith [ha1 hB]
        · nlinarith
      · by_cases hC : z.im ≤ -3 / 4
        · nlinarith [ha2 (by nlinarith)]
        · nlinarith
  · rintro ⟨h1, hre, h3, h4⟩
    refine ⟨h1, fun h => ?_⟩
    rcases h with hs | h | h
    · exact hre ((mem_mulCurves_support z).1 hs).1
    · exact absurd h3 (not_lt.2 h)
    · exact absurd h4 (not_lt.2 h)

/-- The complement of `mulDiagram` is the union of the regions `mulSide 1` and `mulSide (-1)`. -/
theorem mulDiagram_complement_eq : mulDiagram.complement = mulSide 1 ∪ mulSide (-1) := by
  ext z
  rw [mem_mulDiagram_complement]
  simp only [mulSide, mem_union, mem_ofPred_eq, one_mul, neg_one_mul, neg_pos]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases lt_or_gt_of_ne h2 with h | h
    · exact Or.inr ⟨h1, h, h3, h4⟩
    · exact Or.inl ⟨h1, h, h3, h4⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h2.ne', h3, h4⟩
    · exact ⟨h1, h2.ne, h3, h4⟩

/-- The part of the complement of `mulDiagram` to the right of the imaginary axis is `mulSide 1`. -/
theorem mulDiagram_complement_inter_pos :
    mulDiagram.complement ∩ {z | 0 < z.re} = mulSide 1 := by
  ext z
  simp only [mulDiagram_complement_eq, mulSide, mem_inter_iff, mem_union, mem_ofPred_eq, one_mul,
    neg_one_mul, neg_pos]
  constructor
  · rintro ⟨h | h, hp⟩
    · exact h
    · exact absurd hp (not_lt.2 h.2.1.le)
  · exact fun h => ⟨Or.inl h, h.2.1⟩

/-- The part of the complement of `mulDiagram` to the left of the imaginary axis is `mulSide (-1)`.
-/
theorem mulDiagram_complement_inter_neg :
    mulDiagram.complement ∩ {z | z.re < 0} = mulSide (-1) := by
  ext z
  simp only [mulDiagram_complement_eq, mulSide, mem_inter_iff, mem_union, mem_ofPred_eq, one_mul,
    neg_one_mul, neg_pos]
  constructor
  · rintro ⟨h | h, hp⟩
    · exact absurd hp (not_lt.2 h.2.1.le)
    · exact h
  · exact fun h => ⟨Or.inr h, h.2.1⟩

/-- The complement of `mulDiagram` does not meet the imaginary axis. -/
theorem mulDiagram_complement_subset :
    mulDiagram.complement ⊆ {z : ℂ | 0 < z.re} ∪ {z | z.re < 0} := fun z hz => by
  rcases lt_or_gt_of_ne ((mem_mulDiagram_complement z).1 hz).2.1 with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- The right region is the connected component of each of its points. -/
theorem component_mulSide_one {x : ℂ} (hx : x ∈ mulSide 1) :
    connectedComponentIn mulDiagram.complement x = mulSide 1 := by
  rw [← mulDiagram_complement_inter_pos] at hx ⊢
  exact connectedComponentIn_eq_inter_of_isPreconnected mulDiagram_complement_subset
    (isOpen_lt continuous_const Complex.continuous_re)
    (isOpen_lt Complex.continuous_re continuous_const) disjoint_pos_neg
    (mulDiagram_complement_inter_pos ▸ isPreconnected_mulSide_one) hx

/-- The left region is the connected component of each of its points. -/
theorem component_mulSide_neg_one {x : ℂ} (hx : x ∈ mulSide (-1)) :
    connectedComponentIn mulDiagram.complement x = mulSide (-1) := by
  rw [← mulDiagram_complement_inter_neg] at hx ⊢
  exact connectedComponentIn_eq_inter_of_isPreconnected
    (fun z hz => (mulDiagram_complement_subset hz).symm)
    (isOpen_lt Complex.continuous_re continuous_const)
    (isOpen_lt continuous_const Complex.continuous_re) disjoint_pos_neg.symm
    (mulDiagram_complement_inter_neg ▸ isPreconnected_mulSide_neg_one) hx

/-- A point `z` lies on the circle of the disc `i` exactly when `z.re ^ 2 + (z.im - mulCentre i) ^ 2
= (1 / mulScale i) ^ 2`. -/
theorem mem_mulChart_sphere_iff (i : Fin 3) (z : ℂ) :
    z ∈ mulChart i '' sphere 0 1 ↔
      z.re ^ 2 + (z.im - mulCentre i) ^ 2 = (1 / mulScale i) ^ 2 := by
  have hs : 0 ≤ 1 / mulScale i := by fin_cases i <;> simp [mulScale]
  rw [mulChart_image_sphere, mem_sphere, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq,
    Real.sqrt_eq_iff_eq_sq (by positivity) hs]
  simp [axisPt]

/-- A point of the circle of the disc `i` on the imaginary axis is one of its marked points. -/
theorem mem_mulMarks_of_re_eq_zero {i : Fin 3} {z : ℂ} (hz : z ∈ mulChart i '' sphere 0 1)
    (hre : z.re = 0) : z ∈ mulMarks i := by
  rw [mem_mulChart_sphere_iff, hre] at hz
  rw [eq_axisPt hre]
  fin_cases i
  · change (0 : ℝ) ^ 2 + (z.im - 0) ^ 2 = (1 / 1) ^ 2 at hz
    have h : (z.im - 1) * (z.im + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.1 h with h | h
    · rw [show z.im = 1 by linarith]; simp [mulMarks]
    · rw [show z.im = -1 by linarith]; simp [mulMarks]
  · change (0 : ℝ) ^ 2 + (z.im - 1 / 2) ^ 2 = (1 / 4) ^ 2 at hz
    have h : (z.im - 3 / 4) * (z.im - 1 / 4) = 0 := by linear_combination hz
    rcases mul_eq_zero.1 h with h | h
    · rw [show z.im = 3 / 4 by linarith]; simp [mulMarks]
    · rw [show z.im = 1 / 4 by linarith]; simp [mulMarks]
  · change (0 : ℝ) ^ 2 + (z.im - -1 / 2) ^ 2 = (1 / 4) ^ 2 at hz
    have h : (z.im - -1 / 4) * (z.im - -3 / 4) = 0 := by linear_combination hz
    rcases mul_eq_zero.1 h with h | h
    · rw [show z.im = -1 / 4 by linarith]; simp [mulMarks]
    · rw [show z.im = -3 / 4 by linarith]; simp [mulMarks]

/-- The leftmost point of the circle of the disc `i`. -/
noncomputable def leftPt (i : Fin 3) : ℂ := xy (-(1 / mulScale i)) (mulCentre i)

/-- The point `leftPt i` has a negative real part. -/
theorem leftPt_re_neg (i : Fin 3) : (leftPt i).re < 0 := by
  rw [leftPt, xy_re]
  fin_cases i <;> simp [mulScale]

/-- The point `leftPt i` lies on the circle of the disc `i` and is not one of its marked points. -/
theorem leftPt_mem (i : Fin 3) : leftPt i ∈ mulChart i '' sphere 0 1 \ ↑(mulMarks i) := by
  refine ⟨(mem_mulChart_sphere_iff i _).2 (by rw [leftPt, xy_re, xy_im]; ring), fun h => ?_⟩
  obtain ⟨x, -, hx⟩ := exists_mulEnd_of_mem_mulMarks (Finset.mem_coe.1 h)
  have := congrArg Complex.re hx
  rw [axisPt_re] at this
  linarith [leftPt_re_neg i]

/-- The star of the disc `i` of the multiplication tangle: the interval of its circle, between
its two marked points, through its leftmost point. -/
noncomputable def mulStar (i : Fin 3) : Set ℂ :=
  connectedComponentIn (mulChart i '' sphere 0 1 \ ↑(mulMarks i)) (leftPt i)

/-- The star of the disc `i` lies on its circle and contains none of its marked points. -/
theorem mulStar_subset_circle (i : Fin 3) :
    mulStar i ⊆ mulChart i '' sphere 0 1 \ ↑(mulMarks i) :=
  connectedComponentIn_subset _ _

/-- The stars lie to the left of the imaginary axis. -/
theorem re_neg_of_mem_mulStar {i : Fin 3} {w : ℂ} (hw : w ∈ mulStar i) : w.re < 0 := by
  have hsub := IsPreconnected.subset_left_of_subset_union
    (isOpen_lt Complex.continuous_re continuous_const)
    (isOpen_lt continuous_const Complex.continuous_re) disjoint_pos_neg.symm
    (s := mulStar i) (u := {z : ℂ | z.re < 0}) (v := {z : ℂ | 0 < z.re})
    (fun z hz => by
      have hz' := mulStar_subset_circle i hz
      rcases lt_trichotomy z.re 0 with h | h | h
      · exact Or.inl h
      · exact absurd (Finset.mem_coe.2 (mem_mulMarks_of_re_eq_zero hz'.1 h)) hz'.2
      · exact Or.inr h)
    ⟨_, mem_connectedComponentIn (leftPt_mem i), leftPt_re_neg i⟩
    isPreconnected_connectedComponentIn
  exact hsub hw

/-- The star of the disc `i` is the left half of its circle. -/
theorem mulStar_eq (i : Fin 3) :
    mulStar i = {z | z ∈ mulChart i '' sphere 0 1 ∧ z.re < 0} := by
  refine Subset.antisymm (fun w hw => ⟨(mulStar_subset_circle i hw).1,
    re_neg_of_mem_mulStar hw⟩) ?_
  have hr : 0 < 1 / mulScale i := by fin_cases i <;> simp [mulScale]
  have h : {z | z ∈ mulChart i '' sphere 0 1 ∧ z.re < 0} =
      {z : ℂ | z.re ^ 2 + (z.im - mulCentre i) ^ 2 = (1 / mulScale i) ^ 2 ∧ z.re < 0} := by
    ext z
    simp only [mem_ofPred_eq, mem_mulChart_sphere_iff]
  rw [h]
  refine (isPreconnected_leftHalf (mulCentre i) hr).subset_connectedComponentIn ?_ ?_
  · exact ⟨by rw [leftPt, xy_re, xy_im]; ring, leftPt_re_neg i⟩
  · rintro z ⟨hz, hre⟩
    refine ⟨(mem_mulChart_sphere_iff i z).2 hz, fun hm => ?_⟩
    obtain ⟨x, -, hx⟩ := exists_mulEnd_of_mem_mulMarks (Finset.mem_coe.1 hm)
    have := congrArg Complex.re hx
    rw [axisPt_re] at this
    linarith

/-- The stars lie in the closure of the left region. -/
theorem mulStar_subset_closure (i : Fin 3) : mulStar i ⊆ closure (mulSide (-1)) := by
  intro w hw
  have hre := re_neg_of_mem_mulStar hw
  have hc := (mem_mulChart_sphere_iff i w).1 (mulStar_subset_circle i hw).1
  fin_cases i
  · change w.re ^ 2 + (w.im - 0) ^ 2 = (1 / 1) ^ 2 at hc
    exact mem_closure_left_outer (by rw [← sub_zero w.im, hc]; norm_num) hre
  · change w.re ^ 2 + (w.im - 1 / 2) ^ 2 = (1 / 4) ^ 2 at hc
    exact mem_closure_left_inner (Or.inl rfl) (hc.trans (by norm_num)) hre
  · change w.re ^ 2 + (w.im - -1 / 2) ^ 2 = (1 / 4) ^ 2 at hc
    exact mem_closure_left_inner (Or.inr rfl) (hc.trans (by norm_num)) hre

/-- The multiplication `1`-tangle: the discs `D₁` above `D₂` on the imaginary axis, joined to
each other and to the outer disc by the three arcs of the axis; the region to the right of the
axis is black, the region to the left is white, and the star of each of the three discs is the
left half of its circle. -/
noncomputable def mulTangle : PlanarTangle where
  diagram := mulDiagram
  black := mulSide 1
  black_sub := fun z hz => by rw [mulDiagram_complement_eq]; exact Or.inl hz
  black_union := fun x hx => (component_mulSide_one hx).le
  alternate := by
    intro x hx y hy hne _
    rw [mulDiagram_complement_eq] at hx hy
    rcases hx with hx' | hx' <;> rcases hy with hy' | hy'
    · exact absurd ((component_mulSide_one hx').trans (component_mulSide_one hy').symm) hne
    · exact iff_of_true hx' (notMem_mulSide_one hy')
    · exact iff_of_false (notMem_mulSide_one hx') (not_not.2 hy')
    · exact absurd ((component_mulSide_neg_one hx').trans
        (component_mulSide_neg_one hy').symm) hne
  star := mulStar
  star_zero := fun i hi => absurd hi one_ne_zero
  star_spec := fun i _ => ⟨⟨leftPt i, leftPt_mem i, rfl⟩, xy (-(1 / 2)) 0,
    ⟨mulDiagram_complement_eq ▸ Or.inr xy_mem_mulSide_neg_one,
      notMem_mulSide_one xy_mem_mulSide_neg_one⟩,
    (component_mulSide_neg_one xy_mem_mulSide_neg_one).symm ▸ mulStar_subset_closure i⟩

/-- The end `(2, true)` of the arcs of `mulCurves` is the point `-i`. -/
theorem mulCurves_endpoint_two_true :
    mulCurves.endpoint ((2 : Fin 3), true) = axisPt (-1) := by
  rw [mulCurves_endpoint]
  simp [mulBot]

/-- The end `(0, false)` of the arcs of `mulCurves` is the point `i`. -/
theorem mulCurves_endpoint_zero_false :
    mulCurves.endpoint ((0 : Fin 3), false) = axisPt 1 := by
  rw [mulCurves_endpoint]
  simp [mulTop]

/-- The two ends of an arc of the multiplication tangle lie on different discs. -/
theorem mulDisc_false_ne_true : ∀ a : Fin 3, mulDisc (a, false) ≠ mulDisc (a, true) := by
  decide

/-- The only end on the outer disc whose arc has its other end on the disc `2` is `(2, true)`. -/
theorem eq_of_mulDisc_zero_two :
    ∀ x : Fin 3 × Bool, mulDisc x = 0 → mulDisc (x.1, !x.2) = 2 → x = (2, true) := by
  decide

/-- The only end on the outer disc whose arc has its other end on the disc `1` is `(0, false)`. -/
theorem eq_of_mulDisc_zero_one :
    ∀ y : Fin 3 × Bool, mulDisc y = 0 → mulDisc (y.1, !y.2) = 1 → y = (0, false) := by
  decide

/-- An end of the arcs that is a marked point of the disc `i` has `mulDisc x = i`. -/
theorem mulDisc_eq_of_mem {x : Fin 3 × Bool} {i : Fin 3} (h : axisPt (mulEnd x) ∈ mulMarks i) :
    mulDisc x = i := by
  obtain ⟨x', hx', he⟩ := exists_mulEnd_of_mem_mulMarks h
  rw [← hx', mulEnd_injective (axisPt_injective he)]

/-- The point `-1` lies in the star of the outer disc. -/
theorem neg_one_mem_mulStar_zero : (-1 : ℂ) ∈ mulStar 0 := by
  have h : leftPt 0 = -1 := by
    apply Complex.ext <;> simp [leftPt, xy, mulScale, mulCentre]
  rw [← h]
  exact mem_connectedComponentIn (leftPt_mem 0)

/-- The numbering of the discs of a diagram after its internal discs are renumbered by `σ`: the
outer disc stays and the internal disc `i` becomes the disc `σ i`. -/
def renumberIdx {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases 0 fun i => (σ i).succ

/-- The renumbering `renumberIdx σ` sends the internal disc `i` to the internal disc `σ i`. -/
theorem renumberIdx_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    renumberIdx σ i.succ = (σ i).succ := rfl

/-- The renumbering `renumberIdx σ` of the discs is surjective. -/
theorem renumberIdx_surjective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Surjective (renumberIdx σ) := fun j => by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨a, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨(σ.symm a).succ, by rw [renumberIdx_succ, Equiv.apply_symm_apply]⟩

/-- The diagram `D` with its internal discs renumbered: the disc `i` of the new diagram is the
disc `σ i` of `D`. -/
def renumberDiagram (D : PlanarDiagram) (σ : Equiv.Perm (Fin D.n)) : PlanarDiagram where
  n := D.n
  chart := fun i => D.chart (renumberIdx σ i)
  chart_diffeo := fun _ => D.chart_diffeo _
  chart_zero := D.chart_zero
  inside := fun i => D.inside (σ i)
  disjoint := fun _ _ hij => D.disjoint (σ.injective.ne hij)
  colour := fun i => D.colour (renumberIdx σ i)
  marks := fun i => D.marks (renumberIdx σ i)
  card_marks := fun _ => D.card_marks _
  marks_sub := fun _ => D.marks_sub _
  curves := D.curves
  interior := by
    have h : (⋃ i : Fin D.n, D.chart (renumberIdx σ i.succ) '' closedBall 0 1) =
        ⋃ i : Fin D.n, D.chart i.succ '' closedBall 0 1 :=
      σ.surjective.iUnion_comp fun i => D.chart i.succ '' closedBall 0 1
    rw [h]
    exact D.interior
  transversal := fun x i => D.transversal x _
  ends := by
    have h : {p | ∃ i, p ∈ D.marks (renumberIdx σ i)} = {p | ∃ i, p ∈ D.marks i} := by
      ext p
      exact ((renumberIdx_surjective σ).exists (p := fun i => p ∈ D.marks i)).symm
    rw [h]
    exact D.ends

/-- Renumbering the internal discs of a diagram does not change its complement. -/
theorem renumberDiagram_complement (D : PlanarDiagram) (σ : Equiv.Perm (Fin D.n)) :
    (renumberDiagram D σ).complement = D.complement := by
  have h : (⋃ i : Fin D.n, (renumberDiagram D σ).disc i.succ) = ⋃ i : Fin D.n, D.disc i.succ :=
    σ.surjective.iUnion_comp fun i => D.disc i.succ
  show ball 0 1 \ (D.curves.support ∪ ⋃ i : Fin D.n, (renumberDiagram D σ).disc i.succ) = _
  rw [h]
  rfl

/-- The tangle `T` with its internal discs renumbered: the disc `i` of the new tangle is the
disc `σ i` of `T`, with its colour, its marked points and its star. -/
def renumberTangle (T : PlanarTangle) (σ : Equiv.Perm (Fin T.diagram.n)) : PlanarTangle where
  diagram := renumberDiagram T.diagram σ
  black := T.black
  black_sub := (renumberDiagram_complement T.diagram σ).symm ▸ T.black_sub
  black_union := (renumberDiagram_complement T.diagram σ).symm ▸ T.black_union
  alternate := (renumberDiagram_complement T.diagram σ).symm ▸ T.alternate
  star := fun i => T.star (renumberIdx σ i)
  star_zero := fun _ h => T.star_zero _ h
  star_spec := fun _ h => (renumberDiagram_complement T.diagram σ).symm ▸ T.star_spec _ h

/-- The exchange of the two internal discs. -/
def swapDiscs : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- The multiplication tangle with its two internal discs exchanged: the first internal disc
is now the lower one. -/
noncomputable def mulTangleSwap : PlanarTangle := renumberTangle mulTangle swapDiscs

/-- The exchange of the two internal discs sends the disc `1` to the disc `2`. -/
theorem renumberIdx_swapDiscs_one : renumberIdx swapDiscs 1 = 2 := by decide

/-- The exchange of the two internal discs sends the disc `2` to the disc `1`. -/
theorem renumberIdx_swapDiscs_two : renumberIdx swapDiscs 2 = 1 := by decide

/-- The marked points of the disc `1` of `mulTangleSwap` are those of the disc `2` of the
multiplication tangle. -/
theorem mulTangleSwap_marks_one : mulTangleSwap.diagram.marks 1 = mulMarks 2 :=
  congrArg mulMarks renumberIdx_swapDiscs_one

/-- The marked points of the disc `2` of `mulTangleSwap` are those of the disc `1` of the
multiplication tangle. -/
theorem mulTangleSwap_marks_two : mulTangleSwap.diagram.marks 2 = mulMarks 1 :=
  congrArg mulMarks renumberIdx_swapDiscs_two

/-- The end `x` of the arcs of `mulTangle` is a marked point of its disc `mulDisc x`. -/
theorem mulTangle_endpoint_mem (x : Fin 3 × Bool) :
    mulTangle.diagram.curves.endpoint x ∈ mulTangle.diagram.marks (mulDisc x) :=
  mulCurves_endpoint' x ▸ mulEnd_mem_mulMarks x

end PlanarAlgebra.MulPicture
