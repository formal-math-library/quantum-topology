/-
The discs and annuli about an elliptic crossing, and their pieces near it.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.SkeinCount.CylinderChart
import Canon.Lemmas.SkeinCount.Elliptic.Formula
import Canon.Lemmas.SkeinCount.Ring

/-!
# The curves about an elliptic crossing

The discs with the parameter `t` and the annuli with the parameter `r > 0`. The scaling of the
cylinder `|z₁ + i z₂| < 1/2` is a chart in which they are the branch and the smoothing of the
elliptic model.

## Main definitions and results

* `SkeinsOnBranes.Elliptic.disc`, `SkeinsOnBranes.Elliptic.annulus`: the curves.
* `SkeinsOnBranes.Elliptic.isModelPiece_disc`, `SkeinsOnBranes.Elliptic.isModelPiece_annulus`: their
  pieces.
-/

noncomputable section

open Set Filter Topology Module
open Canon.Models.CayleyDisc Canon.Models.Annulus EuclideanHalfSpace
open scoped Manifold ContDiff ComplexConjugate

namespace SkeinsOnBranes.Elliptic

/-- The disc with the parameter `t` and the nodes `N`. -/
abbrev disc (t : ℝ) (N : Finset (Sym2 Surface)) (hN : IsNodeSet (fun p => discMap t (val p)) N) :
    NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface
  orientation := Disc.orientation
  orientation_eq _ := rfl
  toFun p := discMap t (val p)
  contMDiff_toFun := (contDiff_discMap.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp
    Disc.contMDiff_val
  nodes := N
  isNodeSet := hN

/-- The inner radius of the annulus. -/
def radius (r : ℝ) : ℝ :=
  r / Real.sqrt (1 + 16 * r ^ 2)

/-- The logarithm of the ratio of the radii. -/
def width (r : ℝ) : ℝ :=
  -Real.log (radius r)

theorem radius_pos {r : ℝ} (hr : 0 < r) : 0 < radius r :=
  div_pos hr (Real.sqrt_pos.2 (by positivity))

theorem radius_sq (r : ℝ) : radius r ^ 2 = r ^ 2 / (1 + 16 * r ^ 2) := by
  rw [radius, div_pow, Real.sq_sqrt (by positivity)]

theorem radius_lt_one {r : ℝ} (hr : 0 < r) : radius r < 1 := by
  rw [← sq_lt_one_iff₀ (radius_pos hr).le, radius_sq, div_lt_one (by positivity)]
  linarith [sq_nonneg r]

theorem exp_neg_width {r : ℝ} (hr : 0 < r) : Real.exp (-width r) = radius r := by
  rw [width, neg_neg, Real.exp_log (radius_pos hr)]

theorem width_pos {r : ℝ} (hr : 0 < r) : 0 < width r :=
  neg_pos.2 (Real.log_neg (radius_pos hr) (radius_lt_one hr))

theorem toPlane_ne_zero (l : ℝ) (p : Ann) : BorderedRiemannSurface.Ring.toPlane l p ≠ 0 :=
  norm_pos_iff.1 (BorderedRiemannSurface.Ring.norm_toPlane l p ▸ Real.exp_pos _)

/-- The annulus with the parameter `r`. -/
abbrev annulus (r : ℝ) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Ann
  orientation := SkeinCount.BorderedRiemannSurface.orientation Ann
  orientation_eq _ := rfl
  toFun p := ringMap r (BorderedRiemannSurface.Ring.toPlane (width r) p)
  contMDiff_toFun p := ((contDiffAt_ringMap (q := (r, _)) (toPlane_ne_zero _ p)).comp _
    (contDiffAt_const.prodMk contDiffAt_id)).contMDiffAt.comp p
      (BorderedRiemannSurface.Ring.contMDiff_toPlane (width r) p)
  nodes := ∅
  isNodeSet := isNodeSet_empty _

/-- The square of the radius of the cylinder. -/
def square (x : Fin 3 → ℂ) : ℝ :=
  16 * Complex.normSq (recover x)

theorem isSquare_square : Flat.IsSquare square where
  contDiff := contDiff_const.mul (Disc.contDiff_normSq.comp recover.contDiff)
  nonneg x := mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  scaleTwo c x := by
    have h : recover (Flat.scaleTwo c x) = c • recover x := by
      simp [recover_apply, Flat.scaleTwo, Complex.real_smul]
      ring
    rw [square, h, Disc.normSq_smul, square]
    ring
  add_single x t := by
    have h : recover (x + Pi.single 2 t) = recover x := by simp [recover_apply]
    rw [square, h, square]

theorem square_graph (n : ℂ) (s : ℝ) (v : ℂ) : square (graph n s v) = 16 * Complex.normSq v := by
  rw [square, recover_graph]

/-- In the chart the disc is the elliptic branch. -/
theorem expand_discMap (t : ℝ) (w : ℂ) :
    Flat.expand square (discMap t (Disc.shrink w)) = ellipticBranch t w := by
  have h := Disc.normSq_shrink_lt w
  have e : Disc.swell (Disc.shrink w) = w := Disc.swell_shrink w
  rw [discMap, factor_eq_zero (by linarith), cutoff_eq_one (by linarith), Flat.expand, square_graph]
  rw [Disc.swell] at e
  funext k
  fin_cases k
  · refine Eq.trans ?_ e
    simp [Flat.scaleTwo, graph]
  · refine Eq.trans ?_ (congrArg (-Complex.I * ·) e)
    simp [Flat.scaleTwo, graph, mul_left_comm]
  · simp [Flat.scaleTwo, graph, ellipticBranch]

/-- In the chart the annulus is the elliptic smoothing. -/
theorem expand_ringMap (r : ℝ) {w : ℂ} (hw : w ≠ 0) :
    Flat.expand square (ringMap r (Disc.shrink w)) = ellipticSmoothing r w := by
  have h := Disc.normSq_shrink_lt w
  set v := Disc.shrink w with hv
  set x := Complex.normSq v with hx
  have h1 : 0 < 1 - 16 * x := by linarith
  have e : (Real.sqrt (1 - 16 * x))⁻¹ • v = w := Disc.swell_shrink w
  have hs := Real.sqrt_pos.2 h1
  have hs' : ((Real.sqrt (1 - 16 * x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hv0 : v ≠ 0 := by
    rintro h0
    rw [h0, smul_zero] at e
    exact hw e.symm
  have hvc : conj v ≠ 0 := (map_ne_zero _).2 hv0
  have hsq : ((Real.sqrt (1 - 16 * x) : ℝ) : ℂ) ^ 2 = 1 - 16 * x := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1.le]
    push_cast
    ring
  have hxv : (x : ℂ) = v * conj v := (Complex.mul_conj v).symm
  have key : ((Real.sqrt (1 - 16 * x))⁻¹ : ℝ) * (ringFactor r x * conj v) = (r : ℂ) ^ 2 / w := by
    rw [ringFactor, factor_eq_zero (by linarith), cutoff_eq_one (by linarith), add_zero, mul_one,
      ← e, Complex.real_smul]
    push_cast
    rw [← hsq, hxv]
    field_simp
  have key' : ((Real.sqrt (1 - 16 * x))⁻¹ : ℝ) * v = w := by rw [← Complex.real_smul, e]
  rw [ringMap, Flat.expand, square_graph]
  funext k
  fin_cases k
  · show (Real.sqrt (1 - 16 * x))⁻¹ • (v + ringFactor r x * conj v) = w + (r : ℂ) ^ 2 / w
    rw [Complex.real_smul, mul_add, key, key']
  · show (Real.sqrt (1 - 16 * x))⁻¹ • (-Complex.I * (v - ringFactor r x * conj v)) =
      -Complex.I * (w - (r : ℂ) ^ 2 / w)
    rw [Complex.real_smul, mul_left_comm, mul_sub, key, key']
  · simp [Flat.scaleTwo, graph, ellipticSmoothing]

/-- The piece of the disc in the cylinder is the elliptic branch. -/
theorem isModelPiece_disc (t : ℝ) {N : Finset (Sym2 Surface)}
    (hN : IsNodeSet (fun p => discMap t (val p)) N) :
    (disc t N hN).IsModelPiece {x | square x < 1} (Flat.expand square) univ
      (fun _ : Unit => ellipticBranch t) := by
  refine ⟨fun _ => Disc.ofPlane, fun a _ b _ h => ?_, ?_, fun _ =>
    ⟨Disc.contMDiff_ofPlane.contMDiffOn, fun z _ => expand_discMap t z, fun z _ =>
      Disc.det_ofPlane_pos z⟩⟩
  · refine Prod.ext (Subsingleton.elim (α := Unit) _ _) ?_
    have h1 := congrArg val h
    rw [Disc.val_ofPlane, Disc.val_ofPlane] at h1
    rw [← Disc.swell_shrink a.2, h1, Disc.swell_shrink]
  · rw [iUnion_const, image_univ, Disc.range_ofPlane]
    ext p
    show _ ↔ square (discMap t (val p)) < 1
    rw [discMap, square_graph]
    constructor <;> intro h <;> simp only [mem_ofPred_eq] at h ⊢ <;> linarith

/-- The contraction takes the domain of the smoothing to the ring. -/
theorem shrink_mem_ring {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ ellipticDomain r) :
    Disc.shrink w ∈ BorderedRiemannSurface.Ring.ring (width r) := by
  have h1 : r ^ 2 ≤ Complex.normSq w := by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ hr.le hw 2
  have h2 := Disc.normSq_shrink_lt w
  rw [← Complex.sq_norm] at h2
  refine ⟨?_, ?_⟩
  · rw [exp_neg_width hr, ← sq_le_sq₀ (radius_pos hr).le (norm_nonneg _), radius_sq,
      Complex.sq_norm,
      Disc.normSq_shrink, div_le_div_iff₀ (by positivity) (by linarith [sq_nonneg r])]
    nlinarith
  · rw [← sq_le_one_iff₀ (norm_nonneg _)]
    linarith

/-- The piece of the annulus in the cylinder is the elliptic smoothing. -/
theorem isModelPiece_annulus {r : ℝ} (hr : 0 < r) :
    (annulus r).IsModelPiece {x | square x < 1} (Flat.expand square) (ellipticDomain r)
      (fun _ : Unit => ellipticSmoothing r) := by
  have hl := width_pos hr
  have hψ {w : ℂ} (hw : w ∈ ellipticDomain r) : BorderedRiemannSurface.Ring.toPlane (width r)
      (BorderedRiemannSurface.Ring.ofPlane (width r) (Disc.shrink w)) = Disc.shrink w :=
    BorderedRiemannSurface.Ring.toPlane_ofPlane hl (shrink_mem_ring hr hw)
  refine ⟨fun _ w => BorderedRiemannSurface.Ring.ofPlane (width r) (Disc.shrink w),
    fun a ha b hb h => ?_, ?_, fun _ => ⟨?_, fun z hz => ?_, fun z hz => ?_⟩⟩
  · refine Prod.ext (Subsingleton.elim (α := Unit) _ _) ?_
    have h1 := congrArg (BorderedRiemannSurface.Ring.toPlane (width r)) h
    rw [hψ ha, hψ hb] at h1
    rw [← Disc.swell_shrink a.2, h1, Disc.swell_shrink]
  · rw [iUnion_const]
    ext p
    have hp : p ∈ (annulus r).toFun ⁻¹' {x | square x < 1} ↔
        Complex.normSq (BorderedRiemannSurface.Ring.toPlane (width r) p) < 1 / 16 := by
      show square (ringMap r (BorderedRiemannSurface.Ring.toPlane (width r) p)) < 1 ↔ _
      rw [ringMap, square_graph]
      constructor <;> intro h <;> linarith
    rw [hp]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hψ hw]
      exact Disc.normSq_shrink_lt w
    · intro h
      set v := BorderedRiemannSurface.Ring.toPlane (width r) p with hv
      refine ⟨Disc.swell v, ?_, ?_⟩
      · have h1 := (BorderedRiemannSurface.Ring.toPlane_mem_ring hl p).1
        rw [← hv, exp_neg_width hr, ← sq_le_sq₀ (radius_pos hr).le (norm_nonneg _), radius_sq,
          Complex.sq_norm, div_le_iff₀ (by positivity)] at h1
        show r ≤ ‖Disc.swell v‖
        rw [← sq_le_sq₀ hr.le (norm_nonneg _), Complex.sq_norm, Disc.normSq_swell h,
          le_div_iff₀ (by linarith)]
        linarith
      · show BorderedRiemannSurface.Ring.ofPlane _ (Disc.shrink (Disc.swell v)) = p
        rw [Disc.shrink_swell h, hv, BorderedRiemannSurface.Ring.ofPlane_toPlane hl]
  · exact (BorderedRiemannSurface.Ring.contMDiffOn_ofPlane hl).comp
      Disc.contDiff_shrink.contMDiff.contMDiffOn fun w hw => shrink_mem_ring hr hw
  · show Flat.expand square (ringMap r _) = _
    rw [hψ hz]
    exact expand_ringMap r (norm_pos_iff.1 (hr.trans_le hz))
  · have h1 : BorderedRiemannSurface.Ring.ring (width r) ∈ 𝓝 (Disc.shrink z) := by
      have h2 := Disc.normSq_shrink_lt z
      have h3 := (Disc.contDiffAt_swell h2).continuousAt
      filter_upwards [h3.preimage_mem_nhds (Disc.swell_shrink z ▸ mem_interior_iff_mem_nhds.1 hz),
        (isOpen_lt Disc.contDiff_normSq.continuous continuous_const).mem_nhds h2] with v hv hv'
      exact Disc.shrink_swell hv' ▸ shrink_mem_ring hr hv
    obtain ⟨D, hD, h4⟩ := BorderedRiemannSurface.Ring.hasFDerivAt_ofPlane hl
      (mem_interior_iff_mem_nhds.2 h1)
    have h5 := h4.comp z ((Disc.contDiff_shrink.differentiable (by simp)) z).hasFDerivAt
    refine lt_of_lt_of_eq ?_ (congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ))
      h5.fderiv.symm)
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos hD (Disc.det_fderiv_shrink_pos z)

end SkeinsOnBranes.Elliptic
