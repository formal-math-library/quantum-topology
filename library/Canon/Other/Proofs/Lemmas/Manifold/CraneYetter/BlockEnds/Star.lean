import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Level
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Topology.RayRescale
import Mathlib.Analysis.Convex.Gauge

/-!
# The star at the end of a finger

In the levels of the shear the node region and the cone of the finger are both star-shaped about
the node, and a tube that is conical near the node runs along rays till it has left the cone. A
rescaling along the rays carries the one region to the other.

## Main definitions

* `Canon.CraneYetter.nodeScale`: the scale of a point about the centre of a tetrahedron;
* `Canon.CraneYetter.endCone`, `endConeRim`: the cone and its boundary in level coordinates;
* `Canon.CraneYetter.legRadius`: the radial scale of a tube at a leg;
* `Canon.CraneYetter.levelCurve`: a line along a tube once it has left the cone.

## Main results

* `Canon.CraneYetter.exists_starHomeomorph`: the shear and the rescaling together;
* `Canon.CraneYetter.injOn_legLine`: the lines along the tubes of a leg are injective.
-/

open Set Metric Real
open scoped Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The scale of a point about the centre of a tetrahedron: the ends of the four legs of unit
length are the middles of the faces of the tetrahedron of scale `1`. -/
def nodeScale (x : E) : ℝ := -(2 / 3) * ⨅ i, nodeCoord x i

/-- The scale of a node is continuous. -/
theorem continuous_nodeScale : Continuous nodeScale := by
  have h : ∀ i, Continuous fun x : E => nodeCoord x i := fun i => by
    fin_cases i <;> simp [nodeCoord] <;> fun_prop
  have : Continuous fun x : E => Finset.univ.inf' Finset.univ_nonempty fun i => nodeCoord x i :=
    Continuous.finset_inf'_apply _ fun i _ => h i
  simp only [Finset.inf'_univ_eq_ciInf] at this
  exact continuous_const.mul this

/-- The scale of a node is positively homogeneous. -/
theorem nodeScale_smul {r : ℝ} (hr : 0 ≤ r) (x : E) : nodeScale (r • x) = r * nodeScale x := by
  have : ∀ i, nodeCoord (r • x) i = r * nodeCoord x i := fun i => by
    fin_cases i <;> simp [nodeCoord] <;> ring
  simp only [nodeScale, this, ← Real.mul_iInf_of_nonneg hr]
  ring

/-- The scale of a node is positive off the centre. -/
theorem nodeScale_pos {x : E} (hx : x ≠ 0) : 0 < nodeScale x := by
  obtain ⟨i, hi⟩ : ∃ i, nodeCoord x i < 0 := by
    by_contra h
    push Not at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i).1 (sum_nodeCoord x)
    exact hx (nodeCoord_injective (funext fun i => (h0 i (Finset.mem_univ i)).trans
      (show nodeCoord (0 : E) i = 0 by fin_cases i <;> simp [nodeCoord]).symm))
  have := ciInf_le (Set.finite_range fun j => nodeCoord x j).bddBelow i
  simp only [nodeScale]
  linarith

/-- Near a leg the scale is the time. -/
theorem nodeScale_leg (m : Fin 4) {τ : ℝ} {v : ℂ} (hv : ‖v‖ ≤ τ) :
    nodeScale (τ • legDir m + legSection m v) = τ := by
  have hτ : 0 ≤ τ := (norm_nonneg v).trans hv
  have e : ∀ i, nodeCoord (τ • legDir m + legSection m v) i =
      τ * (if i = strandFace true m then -3 / 2 else 1 / 2) +
          triangleLift (strandFace true m) v i :=
    fun i => by
      rw [← nodeCoord_legDir, ← nodeCoord_legSection]
      fin_cases i <;> simp [nodeCoord] <;> ring
  have hb : ∀ l : Fin 3, -(2 * ‖v‖) ≤
      ![2 / 3 * v.re, -v.re / 3 + v.im / √3, -v.re / 3 - v.im / √3] l := fun l => by
    have hr := abs_le.1 (Complex.abs_re_le_norm v)
    have hi : |v.im / √3| ≤ ‖v‖ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √3)]
      exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 (by norm_num))).trans
        (Complex.abs_im_le_norm v)
    obtain ⟨hi1, hi2⟩ := abs_le.1 hi
    have := norm_nonneg v
    fin_cases l <;> simp <;> linarith
  have hmin : ⨅ i, nodeCoord (τ • legDir m + legSection m v) i = -(3 / 2) * τ := by
    refine le_antisymm (ciInf_le_of_le (Set.finite_range _).bddBelow (strandFace true m) ?_)
      (le_ciInf fun i => ?_)
    · rw [e]
      simp [triangleLift]
      linarith
    rcases Fin.eq_self_or_eq_succAbove (strandFace true m) i with rfl | ⟨l, rfl⟩
    · rw [e]
      simp [triangleLift]
      linarith
    · rw [e, if_neg (Fin.succAbove_ne _ _), triangleLift, Fin.insertNth_apply_succAbove]
      linarith [hb l]
  rw [nodeScale, hmin]
  ring

/-- Near a node the scale on a leg is at most the time and twice the cross section. -/
theorem nodeScale_leg_le (m : Fin 4) {τ : ℝ} (hτ : 0 ≤ τ) (v : ℂ) :
    nodeScale (τ • legDir m + legSection m v) ≤ τ + 2 * ‖v‖ := by
  have h : -(3 / 2) * τ - 2 * ‖v‖ ≤ ⨅ i, nodeCoord (τ • legDir m + legSection m v) i := by
    refine le_ciInf fun i => ?_
    have e : nodeCoord (τ • legDir m + legSection m v) i =
        τ * nodeCoord (legDir m) i + nodeCoord (legSection m v) i := by
      fin_cases i <;> simp [nodeCoord] <;> ring
    rw [e, nodeCoord_legDir, nodeCoord_legSection]
    have hr := abs_le.1 (Complex.abs_re_le_norm v)
    have hi : |v.im / √3| ≤ ‖v‖ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √3)]
      exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 (by norm_num))).trans
        (Complex.abs_im_le_norm v)
    obtain ⟨hi1, hi2⟩ := abs_le.1 hi
    have := norm_nonneg v
    rcases Fin.eq_self_or_eq_succAbove (strandFace true m) i with rfl | ⟨l, rfl⟩
    · simp [triangleLift]
      linarith
    · rw [if_neg (Fin.succAbove_ne _ _), triangleLift, Fin.insertNth_apply_succAbove]
      fin_cases l <;> simp <;> linarith
  simp only [nodeScale]
  linarith [norm_nonneg v]

/-- The node coordinates of a point before the shear. -/
def unshearPoint (q : ℝ × ℂ) : E :=
  !₂[2000 / 9 * q.2.im, 2000 / 27 * (q.2.re + 13 / 2000 * (q.1 + 75 * shearHeight q.2)),
    q.1 + 75 * shearHeight q.2]

/-- In finger coordinates the point before the shear has the depth raised by the shear. -/
theorem endLinear_unshearPoint (q : ℝ × ℂ) :
    endLinear (unshearPoint q) = depthPoint (q.1 + 75 * shearHeight q.2, q.2) := by
  rw [depthPoint_apply]
  ext i
  fin_cases i <;> simp [endLinear, unshearPoint] <;> ring

/-- The linear part of a finger chart is injective. -/
theorem endLinear_injective : Function.Injective endLinear := fun x y h => by
  have h0 := congrArg (fun p : E => p 0) h
  have h1 := congrArg (fun p : E => p 1) h
  have h2 := congrArg (fun p : E => p 2) h
  simp [endLinear] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

/-- The point before the shear depends continuously. -/
theorem continuous_unshearPoint : Continuous unshearPoint := by
  have := continuous_shearHeight
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The point before the shear is positively homogeneous. -/
theorem unshearPoint_smul {r : ℝ} (hr : 0 ≤ r) (q : ℝ × ℂ) :
    unshearPoint (r • q) = r • unshearPoint q := by
  ext i
  simp only [unshearPoint, Prod.smul_fst, Prod.smul_snd, shearHeight_smul hr]
  fin_cases i <;> simp <;> ring

/-- Only the origin comes from the centre before the shear. -/
theorem unshearPoint_ne_zero {q : ℝ × ℂ} (hq : q ≠ 0) : unshearPoint q ≠ 0 := fun h => by
  have h0 := congrArg (fun p : E => p 0) h
  have h1 := congrArg (fun p : E => p 1) h
  have h2 := congrArg (fun p : E => p 2) h
  simp [unshearPoint] at h0 h1 h2
  rw [h2] at h1
  have hF : q.2 = 0 := Complex.ext (by simp at h1 ⊢; linarith) (by simpa using h0)
  rw [hF, show shearHeight 0 = 0 by simp [shearHeight]] at h2
  exact hq (Prod.ext (by simpa using h2) hF)

/-- The axis of a finger seen from the node. -/
def endAxis : ℂ := ⟨0, 39 / 2000⟩

/-- The cone at the end of a finger in level coordinates. -/
def endCone : Set (ℝ × ℂ) :=
  {q | q.1 < 15 / 16 ∧ ‖q.2 - endAxis‖ < 9 / 400 + 2 / 125 * q.1}

/-- The boundary of the cone at the end of a finger in level coordinates. -/
def endConeRim : Set (ℝ × ℂ) :=
  {q | q.1 ≤ 15 / 16 ∧ ‖q.2 - endAxis‖ ≤ 9 / 400 + 2 / 125 * q.1 ∧
    (q.1 = 15 / 16 ∨ ‖q.2 - endAxis‖ = 9 / 400 + 2 / 125 * q.1)}

/-- The cone of an end is open. -/
theorem isOpen_endCone : IsOpen endCone :=
  (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_const).norm
      (continuous_const.add (continuous_const.mul continuous_fst)))

/-- The cone of an end is convex. -/
theorem convex_endCone : Convex ℝ endCone := by
  intro x hx y hy a b ha hb hab
  have e : (a • x + b • y).2 - endAxis = a • (x.2 - endAxis) + b • (y.2 - endAxis) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_sub]
    rw [sub_add_sub_comm, ← add_smul, hab, one_smul]
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy.1
    · nlinarith [mul_lt_mul_of_pos_left hx.1 ha', mul_le_mul_of_nonneg_left hy.1.le hb]
  · rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy.2
    · nlinarith [mul_lt_mul_of_pos_left hx.2 ha', mul_le_mul_of_nonneg_left hy.2.le hb]

/-- The distance of the axis of an end from the middle of the finger. -/
theorem norm_endAxis : ‖endAxis‖ = 39 / 2000 := by
  rw [show endAxis = ((39 / 2000 : ℝ) : ℂ) * Complex.I from Complex.ext (by simp [endAxis])
    (by simp [endAxis]), norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  norm_num

/-- The centre of a node lies in the cone of its end. -/
theorem zero_mem_endCone : (0 : ℝ × ℂ) ∈ endCone := by
  refine ⟨by norm_num, ?_⟩
  simp [norm_endAxis]
  norm_num

/-- The closed cone of an end, by its inequalities. -/
theorem closure_endCone :
    closure endCone = {q | q.1 ≤ 15 / 16 ∧ ‖q.2 - endAxis‖ ≤ 9 / 400 + 2 / 125 * q.1} := by
  refine Subset.antisymm (closure_minimal (fun q hq => ⟨hq.1.le, hq.2.le⟩)
    ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le (continuous_snd.sub continuous_const).norm
      (continuous_const.add (continuous_const.mul continuous_fst)))))
    fun q hq => ?_
  have h : openSegment ℝ 0 q ⊆ endCone := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [smul_zero, zero_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [hq.1, mul_le_mul_of_nonneg_left hq.1 hb.le]
    · simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have e : b • q.2 - endAxis = b • (q.2 - endAxis) + -(a • endAxis) := by
        rw [smul_sub, ← sub_eq_add_neg, sub_sub, ← add_smul, add_comm b a, hab, one_smul]
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb,
        abs_of_pos ha, norm_endAxis]
      nlinarith [mul_le_mul_of_nonneg_left hq.2 hb.le]
  have : q ∈ closure (openSegment ℝ (0 : ℝ × ℂ) q) := by
    rw [closure_openSegment]
    exact right_mem_segment ℝ 0 q
  exact closure_mono h this

/-- The gauge of the cone of an end is positively homogeneous. -/
theorem gauge_endCone_smul {r : ℝ} (hr : 0 ≤ r) (q : ℝ × ℂ) :
    gauge endCone (r • q) = r * gauge endCone q := gauge_smul_of_nonneg hr q

/-- The cone of an end is where its gauge is less than one. -/
theorem gauge_endCone_lt_one {q : ℝ × ℂ} : gauge endCone q < 1 ↔ q ∈ endCone :=
  Set.ext_iff.1 (setOfPred_gauge_lt_one_eq_self_of_isOpen convex_endCone zero_mem_endCone
    isOpen_endCone) q

/-- The rim of the cone of an end is where its gauge is one. -/
theorem gauge_endCone_eq_one {q : ℝ × ℂ} : gauge endCone q = 1 ↔ q ∈ endConeRim := by
  rw [gauge_eq_one_iff_mem_frontier convex_endCone
    (isOpen_endCone.mem_nhds zero_mem_endCone), frontier, isOpen_endCone.interior_eq,
    closure_endCone]
  simp only [endCone, endConeRim, mem_sdiff, mem_ofPred_eq, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h | h⟩
    exacts [⟨h1, h2, .inl (le_antisymm h1 h)⟩, ⟨h1, h2, .inr (le_antisymm h2 h)⟩]
  · rintro ⟨h1, h2, h | h⟩
    exacts [⟨⟨h1, h2⟩, .inl h.ge⟩, ⟨⟨h1, h2⟩, .inr h.ge⟩]

/-- The gauge of the cone of an end is positive off the centre. -/
theorem gauge_endCone_pos {q : ℝ × ℂ} (hq : q ≠ 0) : 0 < gauge endCone q := by
  refine (gauge_pos (absorbent_nhds_zero (isOpen_endCone.mem_nhds zero_mem_endCone)) ?_).2 hq
  refine NormedSpace.isVonNBounded_of_isBounded _
    ((isBounded_iff_subset_closedBall (0 : ℝ × ℂ)).2 ⟨2, fun p hp => ?_⟩)
  have h1 := norm_nonneg (p.2 - endAxis)
  have h2 := norm_le_norm_add_norm_sub' p.2 endAxis
  rw [norm_endAxis] at h2
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
  exact ⟨⟨by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩, by linarith [hp.1, hp.2]⟩

/-- The gauge of the cone is at least the level in units of its base. -/
theorem le_gauge_endCone (q : ℝ × ℂ) : 16 / 15 * q.1 ≤ gauge endCone q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set r := gauge endCone q + ε
  have hr : 0 < r := by have := gauge_nonneg (s := endCone) q; linarith
  have h : gauge endCone (r⁻¹ • q) < 1 := by
    rw [gauge_endCone_smul (inv_nonneg.2 hr.le), inv_mul_lt_one₀ hr]
    linarith
  have := (gauge_endCone_lt_one.1 h).1
  rw [Prod.smul_fst, smul_eq_mul, inv_mul_lt_iff₀ hr] at this
  linarith

/-- The radial scale of the tube of radius `c` at a leg: near the node the tube is a cone, and
once sheared it is a cone till it has left that of the finger. -/
def legRadius (c : ℝ) (m : Fin 4) (t : ℝ) (e : ℂ) : ℝ :=
  c * min t 1 * ‖e‖ /
    (‖e‖ - c * ((1 - legQuarterTurn t) * (1 - (1 - legLevel t) * ‖e‖)) * levelTilt m e)

/-- The slope of a line along the cone of a leg. -/
def coneSlope (c : ℝ) (m : Fin 4) (e : ℂ) : ℝ := c * ‖e‖ / (‖e‖ - c * levelTilt m e)

/-- A line along a tube once it has left the cone of the finger. -/
def levelCurve (c : ℝ) (m : Fin 4) (e : ℂ) (l : ℝ) : ℂ :=
  legReach l • sideAim m + sectionMap m (legQuarterTurn l) (legRadius c m l e • e)

/-- The level of a leg goes from zero to one. -/
theorem legLevel_mem (t : ℝ) : legLevel t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The quarter turn of a leg goes from zero to one. -/
theorem legQuarterTurn_mem (t : ℝ) : legQuarterTurn t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The strands aim close to the axis. -/
theorem norm_sideAim_le (m : Fin 4) : ‖sideAim m‖ ≤ 1 / 40 := by
  rw [← abs_norm, ← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40), ← sq_le_sq, Complex.sq_norm,
    Complex.normSq_apply]
  fin_cases m <;> norm_num [sideAim, legAim, strandPlace]

/-- The map of cross sections at the meeting is linear. -/
theorem meetMap_smul (m : Fin 4) (r : ℝ) (v : ℂ) : meetMap m (r • v) = r • meetMap m v := by
  simp only [meetMap, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_add, smul_smul]

/-- At the meeting the map of cross sections is that of the meeting. -/
theorem sectionMap_zero (m : Fin 4) (v : ℂ) : sectionMap m 0 v = meetMap m v := by
  simp [sectionMap]

variable {c : ℝ} {m : Fin 4} {e : ℂ}

/-- Where the denominators of the radial scales are positive. -/
theorem radius_denom (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    (he : e ≠ 0) : 3 / 4 * ‖e‖ ≤ ‖e‖ - c * k * levelTilt m e ∧
      0 < ‖e‖ - c * k * levelTilt m e := by
  have hn : 0 < ‖e‖ := norm_pos_iff.2 he
  have : |c * k * levelTilt m e| ≤ 1 / 4 * ‖e‖ := by
    rw [abs_mul, abs_mul, abs_of_pos hc.1, abs_of_nonneg hk.1]
    calc c * k * |levelTilt m e| ≤ 1 / 10000 * 1 * (3 * ‖e‖) :=
          mul_le_mul (mul_le_mul hc.2 hk.2 hk.1 (by norm_num)) (abs_levelTilt_le m e)
            (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  have := (abs_le.1 this).2
  constructor <;> linarith

/-- The share of the tilt in the radius lies between zero and one. -/
theorem radiusShare_mem (he : ‖e‖ ≤ 1) {t : ℝ} :
    (1 - legQuarterTurn t) * (1 - (1 - legLevel t) * ‖e‖) ∈ Icc (0 : ℝ) 1 := by
  have hl := legLevel_mem t
  have hq := legQuarterTurn_mem t
  have h1 : (1 - legLevel t) * ‖e‖ ≤ 1 :=
    mul_le_one₀ (by linarith [hl.1]) (norm_nonneg e) he
  have h0 : 0 ≤ (1 - legLevel t) * ‖e‖ := mul_nonneg (sub_nonneg.2 hl.2) (norm_nonneg e)
  exact ⟨mul_nonneg (sub_nonneg.2 hq.2) (sub_nonneg.2 h1),
    mul_le_one₀ (by linarith [hq.1]) (sub_nonneg.2 h1) (by linarith)⟩

/-- The radius along a leg is non-negative, and the lines stay in a cone of twice the slope. -/
theorem norm_legRadius_smul (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (he : ‖e‖ ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ legRadius c m t e ∧ ‖legRadius c m t e • e‖ ≤ 2 * c * min t 1 := by
  have hm : 0 ≤ min t 1 := le_min ht zero_le_one
  rcases eq_or_ne e 0 with rfl | he0
  · simpa [legRadius] using mul_nonneg (mul_nonneg zero_le_two hc.1.le) hm
  have hk := radiusShare_mem (t := t) he
  obtain ⟨hd, hd0⟩ := radius_denom (m := m) hc hk he0
  have h0 : 0 ≤ legRadius c m t e :=
    div_nonneg (mul_nonneg (mul_nonneg hc.1.le hm) (norm_nonneg _)) hd0.le
  refine ⟨h0, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg h0, legRadius, div_mul_eq_mul_div, div_le_iff₀ hd0]
  have hn := norm_nonneg e
  calc c * min t 1 * ‖e‖ * ‖e‖ ≤ c * min t 1 * ‖e‖ * 1 :=
        mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg hc.1.le hm) hn)
    _ ≤ 2 * c * min t 1 * (3 / 4 * ‖e‖) := by nlinarith [mul_nonneg (mul_nonneg hc.1.le hm) hn]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by nlinarith [hc.1])

/-- The slope of a straight line at a node is at most twice that of the tube. -/
theorem abs_coneSlope_mul_le (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (he : ‖e‖ ≤ 1) :
    |coneSlope c m e| * ‖e‖ ≤ 2 * c := by
  rcases eq_or_ne e 0 with rfl | he0
  · simpa using hc.1.le
  obtain ⟨h1, h2⟩ := radius_denom (m := m) hc (k := 1) ⟨zero_le_one, le_rfl⟩ he0
  rw [mul_one] at h1 h2
  rw [coneSlope, abs_div, abs_of_pos h2, abs_mul, abs_of_pos hc.1, abs_norm,
    div_mul_eq_mul_div, div_le_iff₀ h2]
  nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg hc.1.le (norm_nonneg e)),
    mul_le_mul_of_nonneg_left h1 hc.1.le, mul_pos hc.1 h2]

/-- On the straight part a line along a tube is a ray in levels. -/
theorem legRadius_of_straight (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (he' : ‖e‖ ≤ 1) {t : ℝ}
    (ht : t ≤ 1)
    (hq : legQuarterTurn t = 0) :
    let r := legRadius c m t e
    r • e = ((t - (1 - legLevel t) * levelTilt m (r • e)) * coneSlope c m e) • e := by
  intro r
  rcases eq_or_ne e 0 with rfl | he
  · simp
  congr 1
  have h1 := (radius_denom (m := m) hc (radiusShare_mem (t := t) he') he).2
  simp only [hq, sub_zero, one_mul] at h1
  have h2 := (radius_denom (m := m) hc (k := 1) ⟨zero_le_one, le_rfl⟩ he).2
  simp only [mul_one] at h2
  have hρ : r * (‖e‖ - c * (1 - (1 - legLevel t) * ‖e‖) * levelTilt m e) = c * t * ‖e‖ := by
    simp only [r, legRadius, hq, sub_zero, one_mul, min_eq_left ht]
    exact div_mul_cancel₀ _ h1.ne'
  rw [coneSlope, levelTilt_smul, mul_div_assoc', eq_div_iff h2.ne']
  linear_combination hρ

/-- The sheared position of a point of a tube at a leg. -/
private def legLevelPoint (c : ℝ) (m : Fin 4) (e : ℂ) (t : ℝ) : ℝ × ℂ :=
  (t - (1 - legLevel t) * levelTilt m (legRadius c m t e • e),
    legReach t • sideAim m + sectionMap m (legQuarterTurn t) (legRadius c m t e • e) -
      ((1 - legQuarterTurn t) * (1 - legLevel t) *
        levelTilt m (legRadius c m t e • e)) • sideAim m)

private theorem legLevelPoint_spec (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (he : ‖e‖ ≤ 1)
    {G : ℝ × ℂ ≃ₜ ℝ × ℂ}
    (hG : ∀ q : ℝ × ℂ, |q.1| ≤ 5 → ‖q.2‖ ≤ 1 / 20 → -1 / 20 ≤ shearHeight q.2 →
      G q = (q.1 - 75 * shearHeight q.2, q.2)) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2) :
    G (depthPoint.symm (legChart m (t, legRadius c m t e • e))) = legLevelPoint c m e t ∧
      |(1 - legLevel t) * levelTilt m (legRadius c m t e • e)| ≤ 1 / 1000 := by
  obtain ⟨hr, hv⟩ := norm_legRadius_smul (m := m) hc he ht0
  set v := legRadius c m t e • e
  have hcm : 0 ≤ c * min t 1 := mul_nonneg hc.1.le (le_min ht0 zero_le_one)
  have hcm' : c * min t 1 ≤ 1 / 10000 * min t 1 :=
    mul_le_mul_of_nonneg_right hc.2 (le_min ht0 zero_le_one)
  have hl := legLevel_mem t
  have hq := legQuarterTurn_mem t
  have hT : |levelTilt m v| ≤ 6 * (c * min t 1) := (abs_levelTilt_le m v).trans (by linarith)
  have hT' : |(1 - legLevel t) * levelTilt m v| ≤ 1 / 1000 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hl.2)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hl.1])).trans (hT.trans ?_)
    nlinarith [min_le_right t 1, le_min ht0 (zero_le_one' ℝ)]
  refine ⟨?_, hT'⟩
  obtain ⟨F, hF, hchart⟩ := legChart_eq_depthPoint m ht v
  have hreach : min t (15 / 16) ≤ legReach t ∧ legReach t ≤ 1 := by
    rcases le_total t (15 / 16) with h | h
    · rw [legReach_of_le (by linarith), min_eq_left h]; exact ⟨le_rfl, by linarith⟩
    · exact ⟨(min_le_right _ _).trans (legReach_mem h).1, (legReach_mem h).2⟩
  have hr0 : 0 ≤ legReach t := le_trans (le_min ht0 (by norm_num)) hreach.1
  have hdev : ‖F - legReach t • sideAim m‖ ≤ 1 / 2 * (c * min t 1) := by
    rw [hF, add_sub_assoc, add_sub_cancel_left]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := norm_sectionMap_le m hq v
    have h2 : |(1 - legQuarterTurn t) * (1 - legLevel t) * levelTilt m v| ≤ 6 * (c * min t 1) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hq.2) (sub_nonneg.2 hl.2))]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (mul_le_one₀ (by linarith [hq.1]) (sub_nonneg.2 hl.2) (by linarith [hl.1]))).trans hT
    have h3 := mul_le_mul h2 (norm_sideAim_le m) (norm_nonneg _) (by linarith)
    linarith
  have hmin : c * min t 1 ≤ 1 / 9000 * legReach t := by
    have : 15 / 16 * min t 1 ≤ min t (15 / 16) := le_min
      (by nlinarith [min_le_left t 1]) (by nlinarith [min_le_right t 1])
    linarith [hreach.1]
  have hφ := shearHeight_eq m hr0 (hdev.trans (by linarith))
  have hFn : ‖F‖ ≤ 1 / 20 := by
    have := norm_le_norm_add_norm_sub' F (legReach t • sideAim m)
    rw [norm_smul, Real.norm_of_nonneg hr0] at this
    nlinarith [norm_sideAim_le m, norm_nonneg (sideAim m), hreach.2]
  have hlin : -1 / 30 ≤ shearHeight F := by
    have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hdev)
    have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hdev)
    have hx : c * min t 1 ≤ 1 / 10000 :=
      (mul_le_of_le_one_right hc.1.le (min_le_right _ _)).trans hc.2
    rw [hφ]
    fin_cases m <;> simp [sideAim, legAim, strandPlace] at hre him <;> simp [legShear] <;>
      linarith [hreach.2]
  have hφ0 := shearHeight_nonpos F
  rw [hchart, Homeomorph.symm_apply_apply, ← hφ,
    hG _ ?_ hFn (by linarith), Prod.mk.injEq]
  · refine ⟨?_, hF⟩
    simp only [legLevelPoint, add_sub_cancel_right]
    rfl
  · have := abs_le.1 hT'
    rw [abs_le]
    constructor <;> simp only <;> linarith

/-- The rescaling along rays from the node region to the cone. -/
private theorem exists_starRescale : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∃ Φ : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ q, ∃ r : ℝ, 0 < r ∧ Φ q = r • q) ∧
      (∀ q, Φ q ∈ endCone ↔ nodeScale (unshearPoint q) < δ) ∧
      (∀ q, Φ q ∈ endConeRim ↔ nodeScale (unshearPoint q) = δ) ∧
      ∀ q, 31 / 30 ≤ gauge endCone q → Φ q = q := by
  set s : ℝ × ℂ → ℝ := fun q => nodeScale (unshearPoint q) with hs
  have hsc : Continuous s := continuous_nodeScale.comp continuous_unshearPoint
  have hγc : Continuous (gauge endCone) :=
    continuous_gauge convex_endCone (isOpen_endCone.mem_nhds zero_mem_endCone)
  have hspos : ∀ q ≠ 0, 0 < s q := fun q hq => nodeScale_pos (unshearPoint_ne_zero hq)
  obtain ⟨η, hη, hle⟩ : ∃ η : ℝ, 0 < η ∧ ∀ q, η * gauge endCone q ≤ s q := by
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : ℝ × ℂ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one)
      (hsc.continuousOn.div hγc.continuousOn fun u hu =>
        (gauge_endCone_pos (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)).ne')
    have hne := ne_zero_of_mem_unit_sphere ⟨u₀, hu₀⟩
    refine ⟨_, div_pos (hspos u₀ hne) (gauge_endCone_pos hne), fun q => ?_⟩
    rcases eq_or_ne q 0 with rfl | hq
    · have h0 : s 0 = 0 := by
        have h := unshearPoint_smul (le_refl (0 : ℝ)) 0
        simp only [zero_smul] at h
        simp only [hs, h]
        simpa using nodeScale_smul (le_refl (0 : ℝ)) 0
      rw [gauge_zero, h0, mul_zero]
    have hu : ‖q‖⁻¹ • q ∈ sphere (0 : ℝ × ℂ) 1 := by simp [norm_smul, hq]
    have := hmin hu
    simp only [mem_ofPred_eq, Pi.div_apply, hs, unshearPoint_smul (inv_nonneg.2 (norm_nonneg q)),
      nodeScale_smul (inv_nonneg.2 (norm_nonneg q)),
      gauge_endCone_smul (inv_nonneg.2 (norm_nonneg q))] at this
    rw [mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.2 hq))] at this
    exact (le_div_iff₀ (gauge_endCone_pos hq)).1 this
  refine ⟨η, hη, fun δ hδ => ?_⟩
  obtain ⟨Φ, hray, hin, hout, hfix, -⟩ := exists_rayRescale (X := Unit)
    (g := fun p : Unit × (ℝ × ℂ) => s p.2 / δ) (g' := fun p => gauge endCone p.2)
    (N := fun p => 30 / 31 * gauge endCone p.2) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ q r hr => by simp [hs, unshearPoint_smul hr, nodeScale_smul hr, mul_div_assoc])
    (fun _ q r hr => gauge_endCone_smul hr q)
    (fun _ q r hr => by simp only; rw [gauge_endCone_smul hr q]; ring)
    (fun _ q hq => by
      have hp := gauge_endCone_pos hq
      refine ⟨by linarith, ?_, by linarith⟩
      rw [lt_div_iff₀ hδ.1]
      calc 30 / 31 * gauge endCone q * δ ≤ 30 / 31 * gauge endCone q * η :=
            mul_le_mul_of_nonneg_left hδ.2 (by linarith)
        _ < η * gauge endCone q := by nlinarith [mul_pos hη hp]
        _ ≤ s q := hle q)
  set U : ℝ × ℂ ≃ₜ Unit × (ℝ × ℂ) := (Homeomorph.punitProd _).symm with hU
  set Ψ := U.trans (Φ.trans U.symm) with hΨ
  have e : ∀ q, (Φ ((), q)).2 = Ψ q := fun q => rfl
  refine ⟨Ψ, fun q => ?_, fun q => ?_, fun q => ?_, fun q hq => ?_⟩
  · obtain ⟨r, hr, h⟩ := hray ((), q)
    exact ⟨r, hr, by rw [← e, h]⟩
  · rw [← gauge_endCone_lt_one, ← div_lt_one hδ.1, ← e]
    rcases le_or_gt (s q / δ) 1 with h | h
    · rw [hin ((), q) h]
    · exact iff_of_false (not_lt.2 (le_of_lt (hout ((), q) h))) (not_lt.2 (le_of_lt h))
  · rw [← gauge_endCone_eq_one, ← div_eq_one_iff_eq hδ.1.ne', ← e]
    rcases le_or_gt (s q / δ) 1 with h | h
    · rw [hin ((), q) h]
    · exact iff_of_false (ne_of_gt (hout ((), q) h)) (ne_of_gt h)
  · have := hfix ((), q) (.inl (by simp only; linarith))
    rw [← e, this]

/-- The shear is increasing along each vertical line. -/
private theorem strictMono_shearLine {G : ℝ × ℂ ≃ₜ ℝ × ℂ} (hG2 : ∀ q, (G q).2 = q.2)
    (hG' : ∀ q : ℝ × ℂ, 25 / 2 ≤ |q.1| ∨ 1 / 10 ≤ ‖q.2‖ → G q = q) (F : ℂ) :
    StrictMono fun l : ℝ => (G (l, F)).1 := by
  have hhc : Continuous fun l : ℝ => (G (l, F)).1 :=
    continuous_fst.comp (G.continuous.comp (by fun_prop))
  have hhi : Function.Injective fun l : ℝ => (G (l, F)).1 := fun a b hab => by
    have := G.injective (a₁ := (a, F)) (a₂ := (b, F)) (Prod.ext hab (by rw [hG2, hG2]))
    exact congrArg Prod.fst this
  have hbig : ∀ l, 25 / 2 ≤ l → (G (l, F)).1 = l := fun l hl => by
    rw [hG' (l, F) (.inl (by rw [abs_of_nonneg (by linarith)]; exact hl))]
  rcases hhc.strictMono_of_inj hhi with hm | hm
  · exact hm
  · exact absurd (hm (show (13 : ℝ) < 14 by norm_num))
      (by simp only; rw [hbig 13 (by norm_num), hbig 14 (by norm_num)]; norm_num)

/-- An upright line of a tube before the shear. -/
private theorem depthPoint_symm_legChart_of_upright (hc : c ∈ Ioc (0 : ℝ) (1 / 10000))
    (he : ‖e‖ ≤ 1) :
    let F := sideAim m + strandMap m (c • e)
    (∀ t : ℝ, 2 ≤ t → depthPoint.symm (legChart m (t, legRadius c m t e • e)) =
        (t + 75 * (1 - legUnshear t) * shearHeight F, F)) ∧
      ‖F - (1 : ℝ) • sideAim m‖ ≤ 1 / 2000 := by
  intro F
  have hdev : ‖F - (1 : ℝ) • sideAim m‖ ≤ 1 / 2000 := by
    rw [one_smul, add_sub_cancel_left, norm_strandMap, norm_smul, Real.norm_of_nonneg hc.1.le]
    simp only [tubeRadius]
    nlinarith [mul_le_mul hc.2 he (norm_nonneg e) (by norm_num : (0 : ℝ) ≤ 1 / 10000)]
  refine ⟨fun t ht => ?_, hdev⟩
  have hq : legQuarterTurn t = 1 := smoothTransition.one_of_one_le (by linarith)
  have hl : legLevel t = 1 := smoothTransition.one_of_one_le (by linarith)
  have hr : legRadius c m t e • e = c • e := by
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    rw [legRadius, hq, min_eq_right (by linarith)]
    simp [he0]
  rw [hr, Homeomorph.symm_apply_eq, depthPoint_apply, shearHeight_eq m zero_le_one hdev]
  ext i
  fin_cases i <;>
    simp [legChart, legRiseAt, legFootprint, hq, hl,
      legReach_of_ge (show 17 / 16 ≤ t by linarith), F, sideAim, strandMap] <;> ring

/-- The shear carries the upright part of a leg to that part. -/
private theorem image_upright {G : ℝ × ℂ ≃ₜ ℝ × ℂ} (hG2 : ∀ q, (G q).2 = q.2)
    (hG : ∀ q : ℝ × ℂ, |q.1| ≤ 5 → ‖q.2‖ ≤ 1 / 20 → -1 / 20 ≤ shearHeight q.2 →
      G q = (q.1 - 75 * shearHeight q.2, q.2))
    (hG' : ∀ q : ℝ × ℂ, 25 / 2 ≤ |q.1| ∨ 1 / 10 ≤ ‖q.2‖ → G q = q)
    (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (he : ‖e‖ ≤ 1) :
    (fun t => G (depthPoint.symm (legChart m (t, legRadius c m t e • e)))) '' Icc 2 20 =
      (fun l => (l, levelCurve c m e l)) '' Icc 2 20 := by
  have hq : ∀ t : ℝ, 2 ≤ t → legQuarterTurn t = 1 := fun t ht =>
    smoothTransition.one_of_one_le (by linarith)
  have hr : ∀ t : ℝ, 2 ≤ t → legRadius c m t e • e = c • e := fun t ht => by
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    rw [legRadius, hq t ht, min_eq_right (by linarith)]
    simp [he0]
  set F := sideAim m + strandMap m (c • e) with hF
  obtain ⟨hleg, hdev⟩ :=
    depthPoint_symm_legChart_of_upright (m := m) (e := e) hc he
  simp only [← hF] at hleg hdev
  have hcurve : ∀ t : ℝ, 2 ≤ t → levelCurve c m e t = F := fun t ht => by
    rw [levelCurve, hq t ht, hr t ht, legReach_of_ge (by linarith), one_smul, hF]
    simp [sectionMap]
  have hφ := shearHeight_eq m zero_le_one hdev
  have hφ0 := shearHeight_nonpos F
  set φ := shearHeight F with hφdef
  set h : ℝ → ℝ := fun l => (G (l, F)).1 with hh
  have hhc : Continuous h := continuous_fst.comp (G.continuous.comp (by fun_prop))
  have hmono : StrictMono h := strictMono_shearLine hG2 hG' F
  have hbig : ∀ l, 25 / 2 ≤ l → h l = l := fun l hl => by
    simp only [hh]
    rw [hG' (l, F) (.inl (by rw [abs_of_nonneg (by linarith)]; exact hl))]
  have hFn : ‖F‖ ≤ 1 / 20 := by
    have h2 := norm_le_norm_add_norm_sub' F ((1 : ℝ) • sideAim m)
    rw [one_smul] at h2 hdev
    linarith [norm_sideAim_le m]
  have hlow : -1 / 30 ≤ φ := by
    have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hdev)
    have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hdev)
    rw [hφ]
    fin_cases m <;> simp [sideAim, legAim, strandPlace] at hre him <;> simp [legShear] <;> linarith
  have h2 : h (2 + 75 * φ) = 2 := by
    simp only [hh]
    rw [hG (2 + 75 * φ, F) (abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩) hFn
      (by simp only; linarith)]
    simp [hφdef]
  have h20 : h 20 = 20 := hbig 20 (by norm_num)
  have hU : ∀ t, legUnshear t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  set ℓ : ℝ → ℝ := fun t => t + 75 * (1 - legUnshear t) * φ with hℓ
  have hℓimg : ℓ '' Icc 2 20 = Icc (2 + 75 * φ) 20 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have h1 : 75 * (1 - legUnshear t) * φ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [(hU t).2]) hφ0
      have h3 : 75 * φ ≤ 75 * (1 - legUnshear t) * φ := by
        have := mul_nonpos_of_nonneg_of_nonpos (hU t).1 hφ0
        linarith
      exact ⟨by simp only [hℓ]; linarith [ht.1], by simp only [hℓ]; linarith [ht.2]⟩
    · have := intermediate_value_Icc (f := ℓ) (show (2 : ℝ) ≤ 20 by norm_num) (by
        have : Continuous legUnshear := smoothTransition.continuous.comp (by fun_prop)
        rw [hℓ]; fun_prop)
      simpa [hℓ, show legUnshear 2 = 0 from smoothTransition.zero_of_nonpos (by norm_num),
        show legUnshear 20 = 1 from smoothTransition.one_of_one_le (by norm_num)] using this
  rw [image_congr (g := (fun l => (l, F)) ∘ h ∘ ℓ) fun t ht => by
      rw [hleg t ht.1]
      exact Prod.ext rfl (hG2 _),
    image_comp, image_comp, hℓimg,
    hhc.continuousOn.image_Icc_of_monotoneOn (by linarith) (hmono.monotone.monotoneOn _), h2, h20]
  exact image_congr fun l hl => by rw [hcurve l hl.1]

/-- The straight lines of the tubes, sheared, are rays, and the rescaling carries those outside
the node region to those outside the cone. -/
private theorem image_straight {G Φ : ℝ × ℂ ≃ₜ ℝ × ℂ} {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 10))
    (hG : ∀ q : ℝ × ℂ, |q.1| ≤ 5 → ‖q.2‖ ≤ 1 / 20 → -1 / 20 ≤ shearHeight q.2 →
      G q = (q.1 - 75 * shearHeight q.2, q.2))
    (hray : ∀ q, ∃ r : ℝ, 0 < r ∧ Φ q = r • q)
    (hcone : ∀ q, Φ q ∈ endCone ↔ nodeScale (unshearPoint q) < δ)
    (hfix : ∀ q, 31 / 30 ≤ gauge endCone q → Φ q = q)
    (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (he : ‖e‖ ≤ 1) :
    (fun t => Φ (G (depthPoint.symm (legChart m (t, legRadius c m t e • e))))) '' Icc δ (31 / 32) =
      (fun l => (l, levelCurve c m e l)) '' Icc (15 / 16) (31 / 32) := by
  have hq : ∀ t : ℝ, t ≤ 5 / 4 → legQuarterTurn t = 0 := fun t ht =>
    smoothTransition.zero_of_nonpos (by linarith)
  set μ := coneSlope c m e with hμdef
  set d : ℝ × ℂ := (1, sideAim m + meetMap m (μ • e)) with hd
  have hμ : |μ| * ‖e‖ ≤ 2 * c := abs_coneSlope_mul_le hc he
  set T := levelTilt m (μ • e) with hT
  have hTb : |T| ≤ 1 / 1000 := by
    refine (abs_levelTilt_le m _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [hc.2]
  obtain ⟨hT1, hT2⟩ := abs_le.1 hTb
  -- the sheared line is the ray of `d` at the level `ℓ t`
  set ℓ : ℝ → ℝ := fun t => t - (1 - legLevel t) * levelTilt m (legRadius c m t e • e) with hℓ
  have hline : ∀ t, 0 ≤ t → t ≤ 31 / 32 →
      G (depthPoint.symm (legChart m (t, legRadius c m t e • e))) = ℓ t • d ∧
      ℓ t * (1 + (1 - legLevel t) * T) = t := by
    intro t ht0 ht
    rw [(legLevelPoint_spec hc he hG ht0 (by linarith)).1]
    have hr := legRadius_of_straight (m := m) (e := e) hc he (t := t) (by linarith)
        (hq t (by linarith))
    rw [← hμdef] at hr
    change _ = (ℓ t * μ) • e at hr
    refine ⟨Prod.ext (by simp [legLevelPoint, hd, hℓ]) ?_, ?_⟩
    · simp only [legLevelPoint, hd, Prod.smul_snd, hq t (by linarith), sectionMap_zero,
        legReach_of_le ht, sub_zero, one_mul]
      have h : ℓ t = t - (1 - legLevel t) * (ℓ t * μ * levelTilt m e) := by
        conv_lhs => rw [hℓ]
        simp only
        rw [hr, levelTilt_smul]
      have h' : t • sideAim m - ((1 - legLevel t) * (ℓ t * μ * levelTilt m e)) • sideAim m =
          ℓ t • sideAim m := by
        rw [← sub_smul, ← h]
      rw [hr, levelTilt_smul m (ℓ t * μ), smul_add, ← meetMap_smul, smul_smul,
        add_sub_right_comm, h']
    · have : ℓ t = t - (1 - legLevel t) * levelTilt m ((ℓ t * μ) • e) := by
        conv_lhs => rw [hℓ]
        simp only
        rw [hr]
      rw [hT, levelTilt_smul m (ℓ t * μ)] at *
      rw [levelTilt_smul]
      linarith
  have hscale : ∀ r : ℝ, 0 ≤ r → nodeScale (unshearPoint (r • d)) = r * (1 + T) := by
    -- from the linear chart at the time `1/4`
    have h14 := hline (1 / 4) (by norm_num) (by norm_num)
    have hL : legLevel (1 / 4) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    rw [hL, sub_zero, one_mul] at h14
    obtain ⟨hGd, hℓ14⟩ := h14
    have hr := norm_legRadius_smul (m := m) hc he (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    set v := legRadius c m (1 / 4) e • e
    have hl0 : 0 < ℓ (1 / 4) := by nlinarith
    have hkey : nodeScale (unshearPoint (ℓ (1 / 4) • d)) = 1 / 4 := by
      have hu : endLinear (unshearPoint (ℓ (1 / 4) • d)) = legChart m (1 / 4, v) := by
        rw [← hGd, endLinear_unshearPoint]
        obtain ⟨F, hF, hch⟩ := legChart_eq_depthPoint m (show (1 / 4 : ℝ) ≤ 2 by norm_num) v
        have h := (legLevelPoint_spec (m := m) hc he hG
          (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)).1
        rw [h, hch]
        simp only [legLevelPoint, v] at *
        rw [← hF]
        have hφ : shearHeight F = (legShear m).1 * F.re + (legShear m).2 * F.im := by
          refine shearHeight_eq m (r := legReach (1 / 4)) (by rw [legReach_of_le] <;> norm_num) ?_
          rw [hF, legReach_of_le (by norm_num), hL, hq _ (by norm_num), sectionMap_zero,
            add_sub_assoc, add_sub_cancel_left]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          have h1 := norm_meetMap_le m v
          have h2 : |(1 - 0) * (1 - 0) * levelTilt m v| ≤ 3 * ‖v‖ := by
            simpa using abs_levelTilt_le m v
          have h3 := mul_le_mul h2 (norm_sideAim_le m) (norm_nonneg _) (by positivity)
          rw [min_eq_left (by norm_num)] at hr
          linarith [hr.2, hc.2]
        rw [← hφ]
      rw [legChart_of_le m le_rfl] at hu
      rw [endLinear_injective hu, nodeScale_leg m]
      rw [min_eq_left (by norm_num)] at hr
      linarith [hr.2, hc.2]
    intro r hr0
    rw [unshearPoint_smul hl0.le, nodeScale_smul hl0.le] at hkey
    rw [unshearPoint_smul hr0, nodeScale_smul hr0]
    congr 1
    exact mul_left_cancel₀ hl0.ne' (hkey.trans hℓ14.symm)
  have hcurve : ∀ l ∈ Icc (15 / 16 : ℝ) (31 / 32), (l, levelCurve c m e l) = l • d := by
    intro l hl
    have hr := legRadius_of_straight (m := m) (e := e) hc he (show l ≤ 1 by linarith [hl.2])
      (hq l (by linarith [hl.2]))
    dsimp only at hr
    rw [← hμdef, show legLevel l = 1 from smoothTransition.one_of_one_le (by linarith [hl.1]),
      sub_self, zero_mul, sub_zero] at hr
    refine Prod.ext (by simp [hd]) ?_
    simp only [hd, levelCurve, Prod.smul_snd, hr, legReach_of_le hl.2, hq l (by linarith [hl.2]),
      sectionMap_zero, smul_add, mul_smul, meetMap_smul]
  have hgauge : ∀ r : ℝ, 0 ≤ r → gauge endCone (r • d) = 16 / 15 * r := by
    have h1 : gauge endCone ((15 / 16 : ℝ) • d) = 1 := by
      refine gauge_endCone_eq_one.2 ⟨by simp [hd], ?_, .inl (by simp [hd])⟩
      simp only [hd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
      have hm : ‖(15 / 16 : ℝ) • meetMap m (μ • e)‖ ≤ 1 / 1000 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have := norm_meetMap_le m (μ • e)
        rw [norm_smul, Real.norm_eq_abs] at this
        linarith [hc.2]
      have ha : ‖(15 / 16 : ℝ) • sideAim m - endAxis‖ ≤ 1 / 30 := by
        rw [← abs_norm, ← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 30), ← sq_le_sq, Complex.sq_norm,
          Complex.normSq_apply]
        fin_cases m <;> norm_num [sideAim, legAim, strandPlace, endAxis]
      have := norm_add_le ((15 / 16 : ℝ) • sideAim m - endAxis)
        ((15 / 16 : ℝ) • meetMap m (μ • e))
      rw [smul_add, show (15 / 16 : ℝ) • sideAim m + (15 / 16 : ℝ) • meetMap m (μ • e) - endAxis =
        ((15 / 16 : ℝ) • sideAim m - endAxis) + (15 / 16 : ℝ) • meetMap m (μ • e) by abel]
      linarith
    intro r hr
    rw [gauge_endCone_smul (by norm_num)] at h1
    rw [gauge_endCone_smul hr]
    linear_combination (16 / 15 * r) * h1
  -- the levels of the straight line
  set a := δ / (1 + T) with ha
  have hTpos : 0 < 1 + T := by linarith
  have hℓimg : ℓ '' Icc δ (31 / 32) = Icc a (31 / 32) := by
    have hℓc : ContinuousOn ℓ (Icc δ (31 / 32)) := by
      have hk : ∀ t ∈ Icc δ (31 / 32),
          ℓ t = t / (1 + (1 - legLevel t) * T) := fun t ht => by
        refine eq_div_of_mul_eq ?_ (hline t (hδ.1.le.trans ht.1) ht.2).2
        nlinarith [(legLevel_mem t).1, (legLevel_mem t).2]
      refine ContinuousOn.congr ?_ hk
      have : Continuous legLevel := smoothTransition.continuous.comp (by fun_prop)
      exact continuousOn_id.div (by fun_prop) fun t _ => by
        nlinarith [(legLevel_mem t).1, (legLevel_mem t).2]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have h := (hline t (hδ.1.le.trans ht.1) ht.2).2
      have hk := legLevel_mem t
      have hden : 0 < 1 + (1 - legLevel t) * T := by nlinarith [hk.1, hk.2]
      rcases le_total t (1 / 4) with h4 | h4
      · rw [show legLevel t = 0 from smoothTransition.zero_of_nonpos (by linarith), sub_zero,
          one_mul] at h
        have : ℓ t = t / (1 + T) := eq_div_of_mul_eq hTpos.ne' h
        rw [this]
        exact ⟨div_le_div_of_nonneg_right ht.1 hTpos.le,
          (div_le_iff₀ hTpos).2 (by linarith)⟩
      · refine ⟨?_, ?_⟩
        · have : a ≤ 1 / 8 := (div_le_iff₀ hTpos).2 (by linarith [hδ.2])
          refine this.trans (not_lt.1 fun hlt => ?_)
          rcases le_total (ℓ t) 0 with h0 | h0
          · linarith [mul_nonpos_of_nonpos_of_nonneg h0 hden.le]
          · linarith [mul_le_mul_of_nonneg_left
              (show 1 + (1 - legLevel t) * T ≤ 2 by nlinarith [hk.1, hk.2]) h0]
        · rcases le_total t (1 / 2) with h2 | h2
          · refine not_lt.1 fun hlt => ?_
            linarith [mul_le_mul_of_nonneg_left
              (show 2 / 3 ≤ 1 + (1 - legLevel t) * T by nlinarith [hk.1, hk.2])
              (show (0 : ℝ) ≤ ℓ t by linarith)]
          · rw [show legLevel t = 1 from smoothTransition.one_of_one_le (by linarith), sub_self,
              zero_mul, add_zero, mul_one] at h
            linarith [ht.2]
    · have h0 : ℓ δ = a := by
        have h := (hline δ hδ.1.le (by linarith [hδ.2])).2
        rw [show legLevel δ = 0 from smoothTransition.zero_of_nonpos (by linarith [hδ.2]),
          sub_zero, one_mul] at h
        exact eq_div_of_mul_eq hTpos.ne' h
      have h1 : ℓ (31 / 32) = 31 / 32 := by
        have h := (hline (31 / 32) (by norm_num) le_rfl).2
        rw [show legLevel (31 / 32) = 1 from smoothTransition.one_of_one_le (by norm_num),
          sub_self, zero_mul, add_zero, mul_one] at h
        exact h
      have := intermediate_value_Icc (show δ ≤ 31 / 32 by linarith [hδ.2]) hℓc
      rwa [h0, h1] at this
  have ha0 : 0 < a := div_pos hδ.1 hTpos
  have himg : Φ '' ((fun r : ℝ => r • d) '' Icc a (31 / 32)) =
      (fun r : ℝ => r • d) '' Icc (15 / 16) (31 / 32) := by
    have hne : ∀ r r' : ℝ, r • d = r' • d → r = r' := fun r r' h => by
      simpa [hd] using congrArg Prod.fst h
    have hmove : ∀ r : ℝ, 0 < r → ∃ r' : ℝ, 0 < r' ∧ Φ (r • d) = r' • d ∧
        (a ≤ r ↔ 15 / 16 ≤ r') ∧ (31 / 32 < r ↔ 31 / 32 < r') := by
      intro r hr
      obtain ⟨s, hs, e1⟩ := hray (r • d)
      rw [smul_smul] at e1
      refine ⟨s * r, mul_pos hs hr, e1, ?_, ?_⟩
      · have h := hcone (r • d)
        rw [e1, ← gauge_endCone_lt_one, hgauge _ (mul_pos hs hr).le, hscale r hr.le] at h
        rw [← not_lt, ← not_lt (a := (s * r : ℝ)), ha, lt_div_iff₀ hTpos, ← h]
        constructor <;> intro h1 h2 <;> apply h1 <;> linarith
      · constructor <;> intro h
        · rwa [hne _ _ (e1.symm.trans (hfix _ (by rw [hgauge r hr.le]; linarith)))]
        · have e2 := hfix ((s * r) • d) (by rw [hgauge _ (mul_pos hs hr).le]; linarith)
          rwa [← hne _ _ (Φ.injective (e1.trans e2.symm)).symm]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨r', -, e1, h1, h2⟩ := hmove r (ha0.trans_le hr.1)
      exact ⟨r', ⟨h1.1 hr.1, not_lt.1 fun h => not_lt.2 hr.2 (h2.2 h)⟩, e1.symm⟩
    · rintro _ ⟨r', hr', rfl⟩
      obtain ⟨s, hs, e1⟩ := hray (Φ.symm (r' • d))
      rw [Φ.apply_symm_apply] at e1
      have e2 : Φ.symm (r' • d) = (s⁻¹ * r') • d := by
        rw [mul_smul]; exact (inv_smul_eq_iff₀ hs.ne').2 e1 |>.symm
      have hr : 0 < s⁻¹ * r' := mul_pos (inv_pos.2 hs) (by linarith [hr'.1])
      obtain ⟨r'', -, e3, h1, h2⟩ := hmove _ hr
      rw [← e2, Φ.apply_symm_apply] at e3
      obtain rfl := hne _ _ e3
      exact ⟨_, ⟨_, ⟨h1.2 hr'.1, not_lt.1 fun h => not_lt.2 hr'.2 (h2.1 h)⟩, rfl⟩,
        by simp only; rw [← e2, Φ.apply_symm_apply]⟩
  rw [image_congr (g := Φ ∘ (fun r : ℝ => r • d) ∘ ℓ) fun t ht => by
      rw [(hline t (hδ.1.le.trans ht.1) ht.2).1]; rfl,
    image_comp, image_comp, hℓimg, himg]
  exact image_congr fun l hl => (hcurve l hl).symm

/-- **The star.** A homeomorphism of compact support carries the node region to the cone and its
sphere to the boundary of the cone, and the lines along the tubes to level lines below the cone. -/
theorem exists_starHomeomorph : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∀ c ∈ Ioc (0 : ℝ) (1 / 10000), ∃ Ψ : ℝ × ℂ ≃ₜ ℝ × ℂ,
      (∀ x, nodeScale x < δ ↔ Ψ (depthPoint.symm (endLinear x)) ∈ endCone) ∧
      (∀ x, nodeScale x = δ ↔ Ψ (depthPoint.symm (endLinear x)) ∈ endConeRim) ∧
      (∀ m e, ‖e‖ ≤ 1 →
        (fun t => Ψ (depthPoint.symm (legChart m (t, legRadius c m t e • e)))) '' Icc δ 20 =
          (fun l => (l, levelCurve c m e l)) '' Icc (15 / 16) 20) ∧
      ∀ q : ℝ × ℂ, 13 ≤ |q.1| ∨ 1 / 10 ≤ ‖q.2‖ → Ψ q = q := by
  obtain ⟨G, hG2, hG, hG'⟩ := exists_shear
  obtain ⟨δ₁, hδ₁, hΦ⟩ := exists_starRescale
  -- the node region lies where the shear is exact
  obtain ⟨η, hη, hsmall⟩ : ∃ η : ℝ, 0 < η ∧ ∀ x : E, nodeScale x ≤ η →
      |(depthPoint.symm (endLinear x)).1| ≤ 5 ∧ ‖(depthPoint.symm (endLinear x)).2‖ ≤ 1 / 20 ∧
        -1 / 20 ≤ shearHeight (depthPoint.symm (endLinear x)).2 := by
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) continuous_nodeScale.continuousOn
    have hpos := nodeScale_pos (ne_zero_of_mem_unit_sphere ⟨u₀, hu₀⟩)
    refine ⟨nodeScale u₀ / 100, by linarith, fun x hx => ?_⟩
    have hn : ‖x‖ ≤ 1 / 100 := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      have := hmin (show ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 by simp [norm_smul, hx0])
      rw [mem_ofPred_eq, nodeScale_smul (inv_nonneg.2 (norm_nonneg x)),
        le_inv_mul_iff₀ (norm_pos_iff.2 hx0)] at this
      nlinarith
    obtain ⟨a0, b0⟩ := abs_le.1 ((PiLp.norm_apply_le x 0).trans hn)
    obtain ⟨a1, b1⟩ := abs_le.1 ((PiLp.norm_apply_le x 1).trans hn)
    obtain ⟨a2, b2⟩ := abs_le.1 ((PiLp.norm_apply_le x 2).trans hn)
    set F := (depthPoint.symm (endLinear x)).2 with hF
    have hre : |F.re| ≤ 1 / 5000 := by
      rw [abs_le]; simp [hF, depthPoint, endLinear]; constructor <;> linarith
    have him : |F.im| ≤ 1 / 20000 := by
      rw [abs_le]; simp [hF, depthPoint, endLinear]; constructor <;> linarith
    obtain ⟨r1, r2⟩ := abs_le.1 hre
    obtain ⟨i1, i2⟩ := abs_le.1 him
    refine ⟨by rw [abs_le]; simp [depthPoint, endLinear]; constructor <;> linarith,
      (Complex.norm_le_abs_re_add_abs_im F).trans (by linarith), ?_⟩
    have h1 : max 0 (min (-(2000 / 9) * F.im) (-(2000 / 7) * F.re)) ≤ 1 / 90 :=
      max_le (by norm_num) ((min_le_left _ _).trans (by linarith))
    have h2 : max 0 ((F.re + 2 * F.im) * (1000 / 29)) ≤ 3 / 290 :=
      max_le (by norm_num) (by linarith)
    simp only [shearHeight]
    linarith
  refine ⟨min (min δ₁ η) (1 / 10), lt_min (lt_min hδ₁ hη) (by norm_num), fun δ hδ c hc => ?_⟩
  obtain ⟨Φ, hray, hcone, hrim, hfix⟩ :=
    hΦ δ ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδη : δ ≤ η := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hnode : ∀ x : E, nodeScale x ≤ η →
      unshearPoint (G (depthPoint.symm (endLinear x))) = x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hsmall x hx
    apply endLinear_injective
    rw [endLinear_unshearPoint, hG _ h1 h2 h3, sub_add_cancel, Prod.mk.eta,
      Homeomorph.apply_symm_apply]
  -- and nothing else is sheared into it
  have hnode' : ∀ x : E, nodeScale (unshearPoint (G (depthPoint.symm (endLinear x)))) ≤ η →
      unshearPoint (G (depthPoint.symm (endLinear x))) = x := by
    intro x hx
    set y := unshearPoint (G (depthPoint.symm (endLinear x))) with hy
    have h := hnode y hx
    have e : ∀ q q' : ℝ × ℂ, unshearPoint q = unshearPoint q' → q = q' := fun q q' hq => by
      have h0 := congrArg (fun p : E => depthPoint.symm (endLinear p)) hq
      simp only [endLinear_unshearPoint, Homeomorph.symm_apply_apply, Prod.mk.injEq] at h0
      obtain ⟨h1, h2⟩ := h0
      rw [h2] at h1
      exact Prod.ext (by linarith) h2
    exact endLinear_injective (depthPoint.symm.injective (G.injective (e _ _ (h.trans hy))))
  have hiff : ∀ (P : ℝ → Prop), (∀ s, P s → s ≤ η) → ∀ x,
      (P (nodeScale x) ↔ P (nodeScale (unshearPoint (G (depthPoint.symm (endLinear x)))))) :=
    fun P hP x => ⟨fun h => by rwa [hnode x (hP _ h)],
      fun h => by rwa [hnode' x (hP _ h)] at h⟩
  refine ⟨G.trans Φ, fun x => ?_, fun x => ?_, fun m e he => ?_, fun q hq => ?_⟩
  · rw [Homeomorph.trans_apply, hcone]
    exact hiff (· < δ) (fun s hs => hs.le.trans hδη) x
  · rw [Homeomorph.trans_apply, hrim]
    exact hiff (· = δ) (fun s hs => hs.le.trans hδη) x
  · have hfixed : ∀ q : ℝ × ℂ, 31 / 32 ≤ q.1 → Φ q = q := fun q hq =>
      hfix q (by linarith [le_gauge_endCone q])
    have h1 := image_straight (m := m) ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ hG hray hcone
        hfix hc he
    have h2 : (fun t => (G.trans Φ) (depthPoint.symm (legChart m (t, legRadius c m t e • e)))) ''
        Icc (31 / 32) 2 = (fun l => (l, levelCurve c m e l)) '' Icc (31 / 32) 2 := by
      refine image_congr fun t ht => ?_
      rw [Homeomorph.trans_apply, (legLevelPoint_spec hc he hG (by linarith [ht.1]) ht.2).1]
      have hl : legLevel t = 1 := smoothTransition.one_of_one_le (by linarith [ht.1])
      have hp : legLevelPoint c m e t = (t, levelCurve c m e t) := by
        simp [legLevelPoint, levelCurve, hl]
      rw [hp, hfixed _ ht.1]
    have h3 : (fun t => (G.trans Φ) (depthPoint.symm (legChart m (t, legRadius c m t e • e)))) ''
        Icc 2 20 = (fun l => (l, levelCurve c m e l)) '' Icc 2 20 := by
      have h := image_upright (m := m) hG2 hG hG' hc he
      have hfix' : EqOn Φ id ((fun l => (l, levelCurve c m e l)) '' Icc 2 20) := by
        rintro _ ⟨l, hl, rfl⟩
        exact hfixed _ (by simp only; linarith [hl.1])
      calc _ = Φ '' ((fun t => G (depthPoint.symm (legChart m (t, legRadius c m t e • e)))) ''
            Icc 2 20) := by rw [image_image]; rfl
        _ = _ := by rw [h, hfix'.image_eq, image_id]
    rw [← Icc_union_Icc_eq_Icc (show δ ≤ 31 / 32 by linarith [hδ.2.trans (min_le_right _ _)])
        (show (31 / 32 : ℝ) ≤ 20 by norm_num),
      ← Icc_union_Icc_eq_Icc (show (31 / 32 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 20 by norm_num),
      ← Icc_union_Icc_eq_Icc (show (15 / 16 : ℝ) ≤ 31 / 32 by norm_num)
        (show (31 / 32 : ℝ) ≤ 20 by norm_num),
      ← Icc_union_Icc_eq_Icc (show (31 / 32 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 20 by norm_num),
      image_union, image_union, image_union, image_union, h2, h3]
    congr 1
  · rw [Homeomorph.trans_apply, hG' q (hq.imp (fun h => by linarith) id)]
    refine hfix q ?_
    by_contra hlt
    push Not at hlt
    have hp : gauge endCone ((30 / 31 : ℝ) • q) < 1 := by
      rw [gauge_endCone_smul (by norm_num)]; linarith
    obtain ⟨m1, m2⟩ := gauge_endCone_lt_one.1 hp
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at m1 m2
    have h0 := norm_nonneg ((30 / 31 : ℝ) • q.2 - endAxis)
    have h5 := norm_le_norm_add_norm_sub' ((30 / 31 : ℝ) • q.2) endAxis
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_endAxis] at h5
    rcases hq with hq | hq
    · rcases le_abs.1 hq with hq | hq <;> linarith
    · linarith

/-- The level of a point of a sheared line on its straight part. -/
private theorem levelTime (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (he : ‖e‖ ≤ 1) {t : ℝ}
    (ht : t ≤ 31 / 32) :
    (legLevelPoint c m e t).1 * (1 + (1 - legLevel t) * levelTilt m (coneSlope c m e • e)) = t := by
  have hr := legRadius_of_straight (m := m) (e := e) hc he (t := t) (by linarith)
    (smoothTransition.zero_of_nonpos (by linarith))
  dsimp only at hr
  have h : (legLevelPoint c m e t).1 =
      t - (1 - legLevel t) * ((legLevelPoint c m e t).1 * coneSlope c m e * levelTilt m e) := by
    rw [← levelTilt_smul]
    simp only [legLevelPoint]
    rw [← hr]
  rw [levelTilt_smul]
  linarith

/-- The levels of the sheared lines increase. -/
private theorem strictMonoOn_shearedLevel {G : ℝ × ℂ ≃ₜ ℝ × ℂ} (hG2 : ∀ q, (G q).2 = q.2)
    (hG : ∀ q : ℝ × ℂ, |q.1| ≤ 5 → ‖q.2‖ ≤ 1 / 20 → -1 / 20 ≤ shearHeight q.2 →
      G q = (q.1 - 75 * shearHeight q.2, q.2))
    (hG' : ∀ q : ℝ × ℂ, 25 / 2 ≤ |q.1| ∨ 1 / 10 ≤ ‖q.2‖ → G q = q)
    (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (he : ‖e‖ ≤ 1) :
    StrictMonoOn (fun t => (G (depthPoint.symm (legChart m (t, legRadius c m t e • e)))).1)
      (Icc 0 20) := by
  set L : ℝ → ℝ := fun t =>
    (G (depthPoint.symm (legChart m (t, legRadius c m t e • e)))).1 with hL
  have hspec : ∀ t ∈ Icc (0 : ℝ) 2, L t = (legLevelPoint c m e t).1 := fun t ht => by
    simp only [hL, (legLevelPoint_spec hc he hG ht.1 ht.2).1]
  set T := levelTilt m (coneSlope c m e • e) with hT
  have hTb : |T| ≤ 1 / 1000 := by
    refine (abs_levelTilt_le m _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [abs_coneSlope_mul_le hc he (m := m), hc.2]
  obtain ⟨hT1, hT2⟩ := abs_le.1 hTb
  have hlev : ∀ a b : ℝ, a ≤ b → legLevel a ≤ legLevel b ∧ legLevel b - legLevel a ≤
      8 * (b - a) := by
    intro a b hab
    refine ⟨smoothTransition.monotone (by linarith), ?_⟩
    have hd : ∀ x, HasDerivAt (fun y => legLevel y - 8 * y)
        (deriv smoothTransition (4 * x - 1) * 4 - 8) x := fun x =>
      ((((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp x
        (by simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).sub_const 1)).sub
        (by simpa using (hasDerivAt_id x).const_mul (8 : ℝ))
    have hanti := antitone_of_hasDerivAt_nonpos hd fun x => show _ ≤ (0 : ℝ) by
      linarith [deriv_smoothTransition_le_two (4 * x - 1)]
    linarith [hanti hab]
  have h1 : StrictMonoOn L (Icc 0 (31 / 32)) := fun a ha b hb hab => by
    rw [hspec a ⟨ha.1, by linarith [ha.2]⟩, hspec b ⟨hb.1, by linarith [hb.2]⟩]
    have ea := levelTime (m := m) hc he ha.2
    have eb := levelTime (m := m) hc he hb.2
    rw [← hT] at ea eb
    set x := (legLevelPoint c m e a).1
    set y := (legLevelPoint c m e b).1
    obtain ⟨hl, hl'⟩ := hlev a b hab.le
    have la := legLevel_mem a
    have lb := legLevel_mem b
    have da : 999 / 1000 ≤ 1 + (1 - legLevel a) * T := by nlinarith [la.1, la.2]
    have db : 999 / 1000 ≤ 1 + (1 - legLevel b) * T := by nlinarith [lb.1, lb.2]
    have hx : x ≤ 2 := by nlinarith [ha.2]
    have hx0 : 0 ≤ x := by nlinarith [ha.1]
    have hprod : -(2 * (8 * (b - a)) * (1 / 1000)) ≤ x * ((legLevel b - legLevel a) * T) := by
      have h0 : |x * ((legLevel b - legLevel a) * T)| ≤ 2 * ((8 * (b - a)) * (1 / 1000)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg (sub_nonneg.2 hl)]
        exact mul_le_mul hx (mul_le_mul hl' hTb (abs_nonneg _) (by linarith)) (by positivity)
          zero_le_two
      linarith [(abs_le.1 h0).1]
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul_of_nonneg_right hlt (show (0 : ℝ) ≤ 1 + (1 - legLevel b) * T by linarith)]
  have h2 : StrictMonoOn L (Icc (31 / 32) 2) := fun a ha b hb hab => by
    have hl : ∀ t ∈ Icc (31 / 32 : ℝ) 2, L t = t := fun t ht => by
      rw [hspec t ⟨by linarith [ht.1], ht.2⟩]
      simp [legLevelPoint, show legLevel t = 1 from smoothTransition.one_of_one_le
          (by linarith [ht.1])]
    rw [hl a ha, hl b hb]
    exact hab
  have h3 : StrictMonoOn L (Icc 2 20) := fun a ha b hb hab => by
    obtain ⟨hh, hmono⟩ := depthPoint_symm_legChart_of_upright (m := m) (e := e) hc he
    simp only [hL, hh a ha.1, hh b hb.1]
    refine strictMono_shearLine hG2 hG' _ ?_
    have hu : legUnshear a ≤ legUnshear b := smoothTransition.monotone (by linarith)
    nlinarith [shearHeight_nonpos (sideAim m + strandMap m (c • e))]
  have h12 : StrictMonoOn L (Icc 0 2) := by
    have := h1.union h2 (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  have := h12.union h3 (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this

/-- The lines along the tubes of a leg are injective. -/
theorem injOn_legLine (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (he : ‖e‖ ≤ 1) :
    InjOn (fun t => legChart m (t, legRadius c m t e • e)) (Icc 0 20) := by
  obtain ⟨G, hG2, hG, hG'⟩ := exists_shear
  exact fun a ha b hb hab => (strictMonoOn_shearedLevel hG2 hG hG' hc he).injOn ha hb
    (congrArg (fun x => (G (depthPoint.symm x)).1) hab)

/-- The first part of a line along a tube of a leg is in the box of its node. -/
theorem level_legLine_lt (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (he : ‖e‖ ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (5 / 2)) :
    (depthPoint.symm (legChart m (t, legRadius c m t e • e))).1 < 13 := by
  obtain ⟨G, hG2, hG, hG'⟩ := exists_shear
  set q := depthPoint.symm (legChart m (t, legRadius c m t e • e)) with hq
  by_contra hlt
  push Not at hlt
  have hfix := hG' q (.inl (by rw [abs_of_nonneg (by linarith)]; linarith))
  have hmono := (strictMonoOn_shearedLevel (m := m) (e := e) hG2 hG hG' hc he).monotoneOn
    (show t ∈ Icc (0 : ℝ) 20 from ⟨ht.1, by linarith [ht.2]⟩)
    (show (5 / 2 : ℝ) ∈ Icc (0 : ℝ) 20 by norm_num) ht.2
  simp only [← hq, hfix] at hmono
  obtain ⟨hup, -⟩ := depthPoint_symm_legChart_of_upright (m := m) (e := e) hc he
  rw [hup (5 / 2) (by norm_num)] at hmono
  set F := sideAim m + strandMap m (c • e)
  have h1 : 75 * (1 - legUnshear (5 / 2)) * shearHeight F ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by
      linarith [smoothTransition.le_one (2 * (5 / 2) - 4 : ℝ),
        show legUnshear (5 / 2) = smoothTransition (2 * (5 / 2) - 4) from rfl])
            (shearHeight_nonpos F)
  have h2 : (G (13, F)).1 = 13 := by rw [hG' (13, F) (.inl (by norm_num))]
  have h3 := (strictMono_shearLine hG2 hG' F)
    (show 5 / 2 + 75 * (1 - legUnshear (5 / 2)) * shearHeight F < 13 by linarith)
  simp only [h2] at h3
  linarith

end Canon.CraneYetter

end
