/-
A dotted unknot in the plane of the diagram, and its tube.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.RingBlowDown
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCube
import Canon.Lemmas.StatementNotions.KirbyDrawing.Planar
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnDisks

/-!
# The flat dotted unknot

The ring of a Kirby diagram also draws the dotted unknot whose disk lies in the plane of the
diagram.  Without its dot it is the round circle of the cube, framed along that disk.

## Main results

* `StatementNotions.draws_flatRing`: the ring draws the flat dotted unknot.
* `StatementNotions.areTubesOf_flatRing`: the tube of the flat dotted unknot.
-/

open FiniteTypeFoundations Metric Set Topology TangleB Kirby
open scoped Real ContDiff

noncomputable section

namespace StatementNotions

/-- The disk of a dotted unknot on its own, tilted by `y`. -/
def tiltedDisk (y : ℝ) (w : ℂ) : ℝ × ℝ × ℝ :=
  (1 / 2 + w.re / 4, y * w.im / 2, 1 / 2 + w.im / 4)

theorem areSpanningDisks_tilted {y : ℝ} (hy : |y| ≤ 1) :
    AreSpanningDisks (TangleB.strands []) fun _ : Fin 1 => tiltedDisk y := by
  convert areSpanningDisks_flat (1 / 2, 0, 1 / 2) (((1 / 4 : ℝ) • Complex.reCLM).prod
    (((y / 2) • Complex.imCLM).prod ((1 / 4 : ℝ) • Complex.imCLM))) ?_ ?_ ?_ using 3 with _ w
  · simp [tiltedDisk]
    ring_nf
    trivial
  · intro w w' h
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq, smul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul] at h
    exact Complex.ext (by linarith [h.1]) (by linarith [h.2.2])
  · intro w hw
    have h := mem_closedBall_zero_iff.1 hw
    have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans h)
    have h2 := (Complex.abs_im_le_norm w).trans h
    have h3 := abs_le.1 (show |y * w.im| ≤ 1 by
      rw [abs_mul]; exact mul_le_one₀ hy (abs_nonneg _) h2)
    have h4 := abs_le.1 h2
    rw [show (TangleB.strands []).width = 1 by simp [TangleB.strands]]
    show ((1 / 2 : ℝ) + 1 / 4 * w.re, 0 + y / 2 * w.im, (1 / 2 : ℝ) + 1 / 4 * w.im) ∈ openBox 1 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · intro w _ v hv
    obtain ⟨n, hn, -⟩ := (mem_orientedCarrier_strands _ _).1 hv
    simp at hn

/-- A dotted unknot on its own, tilted by `y`. -/
def tiltedRing {y : ℝ} (hy : |y| ≤ 1) : KirbyTangle 0 0 1 where
  toFramedTangleB := FramedTangleB.strands []
  source := ∅
  target := ∅
  disk _ := tiltedDisk y
  card_source_add_card_target := rfl
  arc_end_mem i := i.elim0
  isBlackboard := ⟨fun i => i.elim0, fun j => j.elim0⟩
  areSpanningDisks := areSpanningDisks_tilted hy

theorem hasRegularProjection_tiltedRing {y : ℝ} (hy : |y| ≤ 1) :
    (tiltedRing hy).HasRegularProjection :=
  KirbyTangle.hasRegularProjection_of_disk (v := []) (b := y / 2) (k := 1 / 4) (by norm_num) rfl
    fun w => by
      simp only [tiltedRing, tiltedDisk, List.length_nil, Nat.cast_zero]
      rw [max_eq_left zero_le_one]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- One dotted unknot, flat in the plane of the diagram. -/
def flatRing : KirbyTangle 0 0 1 :=
  tiltedRing (abs_zero.trans_le zero_le_one)

theorem draws_flatRing : Draws (KirbyDiagram.ring 0) flatRing := by
  refine .planarIsotopy (.ring [] true) ⟨_, fun s => tiltedRing (Real.abs_cos_le_one (π / 2 * s)),
    KirbyDrawing.isRescaling_refl _, FramedTangleB.isSmoothFamily_const _, fun _ => ?_,
    fun s => hasRegularProjection_tiltedRing _, .refl _, ?_, .refl _, ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × ℂ => tiltedDisk (Real.cos (π / 2 * p.1)) p.2
    unfold tiltedDisk
    have hr := Complex.reCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ∞))
    have hi := Complex.imCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ∞))
    exact (contDiff_const.add (hr.div_const _)).prodMk
      (((((contDiff_const.mul contDiff_fst).cos).mul hi).div_const _).prodMk
        (contDiff_const.add (hi.div_const _)))
  · congr 1
    funext i w
    simp [KirbyTangle.disk_ring, tiltedRing, tiltedDisk]
    ring
  · congr 1
    funext i
    simp [flatRing, tiltedRing]

theorem re_im_circleMap (t : ℝ) : (circleMap 0 1 t).re = Real.cos t ∧
    (circleMap 0 1 t).im = Real.sin t := by
  rw [circleMap, Complex.ofReal_one, one_mul, zero_add]
  exact ⟨Complex.exp_ofReal_mul_I_re t, Complex.exp_ofReal_mul_I_im t⟩

theorem flatRing_eraseDots_circle (j : Fin (0 + 1)) (t : ℝ) : flatRing.eraseDots.circle j t =
    (1 / 2 + Real.cos (2 * π * t) / 4, 0, 1 / 2 + Real.sin (2 * π * t) / 4) := by
  obtain rfl : j = Fin.natAdd 0 0 := Subsingleton.elim (α := Fin 1) _ _
  have h : flatRing.eraseDots.circle = Fin.append flatRing.circle fun i t =>
    flatRing.disk i (circleMap 0 1 (2 * π * t)) := rfl
  obtain ⟨h1, h2⟩ := re_im_circleMap (2 * π * t)
  rw [h, Fin.append_right]
  simp [flatRing, tiltedRing, tiltedDisk, h1, h2]

theorem flatRing_eraseDots_circleFrame (j : Fin (0 + 1)) (t : ℝ) :
    flatRing.eraseDots.circleFrame j t =
      (Real.cos (2 * π * t) / 4, 0, Real.sin (2 * π * t) / 4) := by
  obtain rfl : j = Fin.natAdd 0 0 := Subsingleton.elim (α := Fin 1) _ _
  have h' : flatRing.eraseDots.circleFrame = Fin.append flatRing.circleFrame fun i t =>
    fderiv ℝ (flatRing.disk i) (circleMap 0 1 (2 * π * t)) (circleMap 0 1 (2 * π * t)) := rfl
  obtain ⟨h1, h2⟩ := re_im_circleMap (2 * π * t)
  rw [h', Fin.append_right]
  have h : HasFDerivAt (tiltedDisk 0) (((1 / 4 : ℝ) • Complex.reCLM).prod
    ((0 : ℂ →L[ℝ] ℝ).prod ((1 / 4 : ℝ) • Complex.imCLM))) (circleMap 0 1 (2 * π * t)) := by
    have hr := Complex.reCLM.hasFDerivAt (x := circleMap 0 1 (2 * π * t))
    have hi := Complex.imCLM.hasFDerivAt (x := circleMap 0 1 (2 * π * t))
    refine (((hr.const_smul (1 / 4)).const_add (1 / 2)).prodMk ((hasFDerivAt_const 0 _).prodMk
      ((hi.const_smul (1 / 4)).const_add (1 / 2)))).congr_of_eventuallyEq (.of_forall fun w => ?_)
    simp [tiltedDisk, div_eq_inv_mul]
  show fderiv ℝ (tiltedDisk 0) _ _ = _
  rw [h.fderiv]
  simp [h1, h2]
  constructor <;> ring

/-- The tube of the flat dotted unknot, framed along its disk. -/
theorem areTubesOf_flatRing (K : ArcIndex 0 0 → ℝ × ℂ → Space) :
    AreTubesOf (g := 0) (f := 0) flatRing.eraseDots K
      fun _ p => ringTube (p.1, Complex.I * p.2) := by
  have hn {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖Complex.I * w‖ ≤ 2 := by
    rwa [norm_mul, Complex.norm_I, one_mul]
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => ringTube (p.1, Complex.I * p.2) :=
    contDiff_ringTube.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hW : flatRing.eraseDots.width = 1 := by
    show (TangleB.strands []).width = 1
    simp [TangleB.strands]
  have hH : flatRing.eraseDots.height = 1 := by
    show (TangleB.strands []).height = 1
    simp [TangleB.strands]
  refine ⟨fun a => isEmptyElim a, fun j => ⟨hc, fun t _ => ⟨?_, 1 / 6, 0, by norm_num, ?_⟩⟩,
    fun a => isEmptyElim a, fun a => isEmptyElim a,
    fun j t w hw => ⟨ringTube_interior t (hn hw), ringTube_periodic t _⟩, fun p => isEmptyElim p.1,
    ?_, fun a => isEmptyElim a⟩
  · dsimp only
    rw [flatRing_eraseDots_circle]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [ringTube, boxToCube, hW, hH] <;> ring
  · dsimp only
    rw [flatRing_eraseDots_circleFrame, ← (hc.differentiable (by simp) _).lineDeriv_eq_fderiv,
      lineDeriv]
    set d : Space := (1 / 12 : ℝ) • !₂[Real.cos (2 * π * t), 0, Real.sin (2 * π * t)]
    have e : (fun s : ℝ => ringTube (((t, (0 : ℂ)) + s • ((0 : ℝ), (1 : ℂ))).1,
        Complex.I * ((t, (0 : ℂ)) + s • ((0 : ℝ), (1 : ℂ))).2)) =
        fun s => ringTube (t, 0) + s • d := by
      funext s
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [ringTube, d] <;> ring
    rw [e]
    refine (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add _).deriv.trans ?_
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [boxToCubeLinear, d, hW, hH] <;> ring
  · rintro ⟨j, p⟩ hp ⟨j', p'⟩ hp' e
    obtain ⟨h1, h2⟩ := Prod.mk.inj (@ringTube_injOn (p.1, Complex.I * p.2) ⟨hp.1, hn hp.2⟩
      (p'.1, Complex.I * p'.2) ⟨hp'.1, hn hp'.2⟩ e)
    exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Prod.ext h1 (mul_left_cancel₀ Complex.I_ne_zero h2))

end StatementNotions

end
