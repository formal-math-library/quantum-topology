import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockModel
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Layout.Arcs

/-!
# The last waypoint near the ends of the fingers

At the end of each finger the chart of a node is linear. The four legs leave it along straight
lines whose projections along the finger are four different rays, those to the places of the four
strands; beyond these places the legs follow the strands. The cross sections turn from those of
the node into those of the ribbons, a quarter turn from the meridional vector.

## Main definitions

* `Canon.CraneYetter.endNode`: the chart of a node;
* `Canon.CraneYetter.legChart`: the chart of a leg at an upward node;
* `Canon.CraneYetter.endTube`: the chart of a tube, from node to node.

## Main results

* `Canon.CraneYetter.endTube_of_le`, `endTube_of_ge`: near the nodes the tubes are linear in their
  charts;
* `Canon.CraneYetter.endTube_middle`: away from the nodes they are the ribbons;
* `Canon.CraneYetter.tubePoint_eq_nodePoint`: the same coordinates in the round model.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The node vector of four numbers on the vertices of a tetrahedron, inverse to `nodeCoord`. -/
def nodeVector (y : Fin 4 → ℝ) : E :=
  !₂[(y 0 + y 1 - y 2 - y 3) / 2, (y 0 - y 1 + y 2 - y 3) / 2, (y 0 - y 1 - y 2 + y 3) / 2]

/-- The numbers on the vertices of a tetrahedron that vanish at one of them, have sum zero and
have the given vector on the opposite triangle. -/
def triangleLift (i : Fin 4) (w : ℂ) : Fin 4 → ℝ :=
  i.insertNth 0 ![2 / 3 * w.re, -w.re / 3 + w.im / √3, -w.re / 3 - w.im / √3]

/-- The direction of a leg in the coordinates of its node. -/
def legDir (m : Fin 4) : E := nodeVector fun i => if i = strandFace true m then -2 else 0

/-- A cross section of a leg in the coordinates of its node. -/
def legSection (m : Fin 4) (w : ℂ) : E := nodeVector (triangleLift (strandFace true m) w)

/-- The chart of a node about its centre: across the finger, along it and towards the eye. -/
def endLinear (x : E) : E :=
  !₂[27 / 2000 * x 1 - 13 / 2000 * x 2, -(x 2) / 75, 9 / 2000 * x 0]

/-- Where a leg reaches its strand, seen from the node along the finger. -/
def legAim (m : Fin 4) : ℝ × ℝ := ((strandPlace m).1, (strandPlace m).2 + 39 / 2000)

/-- The rise of a leg on its way to the strand. -/
def legRise : Fin 4 → ℝ := ![-1 / 75, 1 / 75, -1 / 75, 1 / 75]

/-- The gradient of the shear along the finger that makes all legs descend alike. -/
def legShear : Fin 4 → ℝ × ℝ :=
  ![(0, 0), (0, 2 / 75 * (2000 / 9)), (0, 0), (-(2 / 75) * (1000 / 29), -(2 / 75) * (2000 / 29))]

/-- The height of a cross section of a leg once sheared. -/
def legTilt (m : Fin 4) (w : ℂ) : ℝ :=
  endLinear (legSection m w) 1 + (legShear m).1 * endLinear (legSection m w) 0 +
    (legShear m).2 * endLinear (legSection m w) 2

/-- The progress of a leg towards its strand: the time at first, from `17/16` on `1`. -/
def legReach (t : ℝ) : ℝ :=
  t - turnPrimitive (16 * (t - (1 - turnLoss / 16))) / 16

/-- The share in which a cross section has been slid along the leg to be level after the shear. -/
def legLevel (t : ℝ) : ℝ := smoothTransition (4 * t - 1)

/-- The share in which a cross section is that of the ribbon. -/
def legQuarterTurn (t : ℝ) : ℝ := smoothTransition (2 * t - 5 / 2)

/-- The share in which the shear has been given up. -/
def legUnshear (t : ℝ) : ℝ := smoothTransition (2 * t - 4)

/-- The point seen along the finger of a leg chart, less that of the node. -/
def legFootprint (m : Fin 4) (t : ℝ) (w : ℂ) : ℝ × ℝ :=
  (legReach t * (legAim m).1 +
      (1 - legQuarterTurn t) * (endLinear (legSection m w) 0 + legLevel t * 75 * legTilt m w *
          (legAim m).1) +
      legQuarterTurn t * ((if m < 2 then -1 else 1) * (2 * tubeRadius * w.im)),
    legReach t * (legAim m).2 +
      (1 - legQuarterTurn t) * (endLinear (legSection m w) 2 + legLevel t * 75 * legTilt m w *
          (legAim m).2) +
      legQuarterTurn t * (2 * tubeRadius * w.re))

/-- The height of a leg chart over that of the node. -/
def legRiseAt (m : Fin 4) (t : ℝ) (w : ℂ) : ℝ :=
  -t / 75 + (1 - legLevel t) * legTilt m w - (1 - legUnshear t) *
    ((legShear m).1 * (legFootprint m t w).1 + (legShear m).2 * (legFootprint m t w).2)

/-- The chart of a leg at an upward node, about the node. -/
def legChart (m : Fin 4) (p : ℝ × ℂ) : E :=
  !₂[(legFootprint m p.1 p.2).1, legRiseAt m p.1 p.2, (legFootprint m p.1 p.2).2]

/-- The centre of the node of a finger. -/
def endCentre (k : Fin 5) : E := !₂[16 * (k : ℕ), 24 - 1 / 20, -39 / 2000]

/-- The reflection across the middle plane of a finger at a downward node. -/
def endSide (k : Fin 5) (x : E) : E := !₂[if fingerSign true k then x 0 else -x 0, x 1, x 2]

/-- The chart of the node of a finger. -/
def endNode (k : Fin 5) (x : E) : E := endCentre k + endSide k (endLinear x)

/-- The slot at an upward node that a slot of a finger corresponds to. -/
def upSlot (k : Fin 5) (m : Fin 4) : Fin 4 := if fingerSign true k then m else m.rev

/-- The chart of a leg at a finger. -/
def fingerLeg (p : Fin 5 × Fin 4) (q : ℝ × ℂ) : E :=
  endCentre p.1 + endSide p.1 (legChart (upSlot p.1 p.2) q)

/-- The length of a tube from node to node in the parameter of the legs. -/
def endLength : ℝ := 585 / 2

/-- The chart of the tube of an arc, from node to node. -/
def endTube (j : Fin 10) (q : ℝ × ℂ) : E :=
  if q.1 < 3 then fingerLeg (arcEnd true j false) q
  else if endLength - 3 < q.1 then fingerLeg (arcEnd true j true) (endLength - q.1, q.2)
  else ribbonTube (positiveArcs.arc j) (q.1 / 75 - 29 / 20, (2 * Complex.I) * q.2)

/-! ### The legs -/

/-- Near the node the reach of a leg is its time. -/
theorem legReach_of_le {t : ℝ} (h : t ≤ 31 / 32) : legReach t = t := by
  obtain ⟨-, hl⟩ := turnLoss_mem
  simp [legReach, turnPrimitive_of_nonpos (show 16 * (t - (1 - turnLoss / 16)) ≤ 0 by linarith)]

/-- Beyond the node the reach of a leg is one. -/
theorem legReach_of_ge {t : ℝ} (h : 17 / 16 ≤ t) : legReach t = 1 := by
  obtain ⟨hl, -⟩ := turnLoss_mem
  simp [legReach,
      turnPrimitive_of_half_le (show 1 / 2 ≤ 16 * (t - (1 - turnLoss / 16)) by linarith)]
  ring

/-- A leg leaves its node towards its aim. -/
theorem endLinear_legDir (m : Fin 4) :
    endLinear (legDir m) = !₂[(legAim m).1, legRise m, (legAim m).2] := by
  ext i
  fin_cases i <;> fin_cases m <;>
    simp [endLinear, legDir, nodeVector, strandFace, legAim, legRise, strandPlace] <;> norm_num

/-- The shear brings the aim of a leg to the common slope. -/
theorem legShear_aim (m : Fin 4) :
    (legShear m).1 * (legAim m).1 + (legShear m).2 * (legAim m).2 = -1 / 75 - legRise m := by
  fin_cases m <;> simp [legShear, legAim, legRise, strandPlace] <;> norm_num

/-- Near the node a leg is linear in the chart of the node. -/
theorem legChart_of_le (m : Fin 4) {t : ℝ} (h : t ≤ 1 / 4) (w : ℂ) :
    legChart m (t, w) = endLinear (t • legDir m + legSection m w) := by
  have e : endLinear (t • legDir m + legSection m w) =
      t • endLinear (legDir m) + endLinear (legSection m w) := by
    ext i; fin_cases i <;> simp [endLinear] <;> ring
  have h1 : legQuarterTurn t = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have h2 : legLevel t = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have h3 : legUnshear t = 0 := smoothTransition.zero_of_nonpos (by linarith)
  rw [e, endLinear_legDir]
  ext i
  fin_cases i <;>
    simp [legChart, legFootprint, legRiseAt, legTilt, h1, h2, h3,
        legReach_of_le (show t ≤ 31 / 32 by
      linarith)]
  linear_combination (-t) * legShear_aim m

/-- From the time `5/2` on a leg is an upright strand. -/
theorem legChart_of_ge (m : Fin 4) {t : ℝ} (h : 5 / 2 ≤ t) (w : ℂ) :
    legChart m (t, w) = !₂[(legAim m).1 + (if m < 2 then -1 else 1) * (2 * tubeRadius * w.im),
      -t / 75, (legAim m).2 + 2 * tubeRadius * w.re] := by
  have h1 : legQuarterTurn t = 1 := smoothTransition.one_of_one_le (by linarith)
  have h2 : legLevel t = 1 := smoothTransition.one_of_one_le (by linarith)
  have h3 : legUnshear t = 1 := smoothTransition.one_of_one_le (by linarith)
  ext i
  fin_cases i <;>
    simp [legChart, legFootprint, legRiseAt, h1, h2, h3,
        legReach_of_ge (show 17 / 16 ≤ t by linarith)]

/-- The chart of a leg is smooth. -/
theorem contDiff_legChart (m : Fin 4) : ContDiff ℝ ∞ (legChart m) := by
  have hσ : ∀ f : ℝ × ℂ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun q => smoothTransition (f q) :=
    fun f hf => smoothTransition.contDiff.comp hf
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hs : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : ℝ × ℂ => endLinear (legSection m q.2) j := fun j => by
    fin_cases j <;> fin_cases m <;>
      simp [endLinear, legSection, nodeVector, triangleLift, strandFace, Fin.insertNth,
        Fin.succAboveCases, Fin.castPred, Fin.castLT] <;> fun_prop
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℂ => legTilt m q.2 := by unfold legTilt; fun_prop
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℂ => legReach q.1 := by
    unfold legReach
    exact contDiff_fst.sub ((contDiff_turnPrimitive.comp (by fun_prop)).div_const 16)
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℂ => legLevel q.1 := hσ _ (by fun_prop)
  have hn : ContDiff ℝ ∞ fun q : ℝ × ℂ => legQuarterTurn q.1 := hσ _ (by fun_prop)
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℂ => legUnshear q.1 := hσ _ (by fun_prop)
  refine contDiff_piLp' 2 fun i => ?_
  by_cases hm : m < 2 <;> fin_cases i <;> simp [legChart, legRiseAt, legFootprint, hm] <;> fun_prop

/-! ### The tubes -/

/-- Before its start a tube of the layout rises upright in its finger. -/
theorem ribbonTube_before (j : Fin 10) {s : ℝ} (h : s < 0) (z : ℂ) :
    ribbonTube (positiveArcs.arc j) (s, z) =
      !₂[16 * ((arcEnd true j false).1 : ℕ) + (strandPlace (arcEnd true j false).2).1 +
          tubeRadius * z.re, 45 / 2 - s,
        (strandPlace (arcEnd true j false).2).2 + tubeRadius * z.im] := by
  have hd : deriv (positiveArcs.arc j) s = !₂[0, -1, 0] := by
    refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq ?_
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun r hr =>
        positiveArcs.arc_before j r (le_of_lt hr)))
    have := ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.2 fun i => show HasDerivAt (fun r : ℝ =>
        ![16 * (((positiveArcs.endAt j false).1 : ℕ) : ℝ) +
          (strandPlace (positiveArcs.endAt j false).2).1, 45 / 2 - r,
          (strandPlace (positiveArcs.endAt j false).2).2] i) (![0, -1, 0] i) s by
        fin_cases i <;> simp
        exacts [hasDerivAt_const _ _, (hasDerivAt_id' s).const_sub _, hasDerivAt_const _ _]))
    exact this
  ext i
  fin_cases i <;>
    simp [ribbonTube, shadowNormal, hd, positiveArcs.arc_before j s h.le,
      show positiveArcs.endAt = arcEnd true from rfl]

/-- After its end a tube of the layout rises upright in its finger. -/
theorem ribbonTube_after (j : Fin 10) {s : ℝ} (h : 1 < s) (z : ℂ) :
    ribbonTube (positiveArcs.arc j) (s, z) =
      !₂[16 * ((arcEnd true j true).1 : ℕ) + (strandPlace (arcEnd true j true).2).1 -
          tubeRadius * z.re, 45 / 2 + (s - 1),
        (strandPlace (arcEnd true j true).2).2 + tubeRadius * z.im] := by
  have hd : deriv (positiveArcs.arc j) s = !₂[0, 1, 0] := by
    refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq ?_
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds h) fun r hr =>
        positiveArcs.arc_after j r (le_of_lt hr)))
    have := ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.2 fun i => show HasDerivAt (fun r : ℝ =>
        ![16 * (((positiveArcs.endAt j true).1 : ℕ) : ℝ) +
          (strandPlace (positiveArcs.endAt j true).2).1, 45 / 2 + (r - 1),
          (strandPlace (positiveArcs.endAt j true).2).2] i) (![0, 1, 0] i) s by
        fin_cases i <;> simp
        exacts [hasDerivAt_const _ _, by
          simpa using ((hasDerivAt_id' s).sub_const 1).const_add (45 / 2 : ℝ),
          hasDerivAt_const _ _]))
    exact this
  ext i
  fin_cases i <;>
    simp [ribbonTube, shadowNormal, hd, positiveArcs.arc_after j s h.le,
      show positiveArcs.endAt = arcEnd true from rfl]
  ring

/-- Between `31/32` and `1` a leg slows down. -/
theorem legReach_mem {t : ℝ} (h : 15 / 16 ≤ t) : legReach t ∈ Icc (15 / 16) 1 := by
  obtain ⟨hl, hl'⟩ := turnLoss_mem
  have mono : Monotone legReach := fun a b hab => by
    have := antitone_turnPrimitive_sub
      (show 16 * (a - (1 - turnLoss / 16)) ≤ 16 * (b - (1 - turnLoss / 16)) by linarith)
    simp only [legReach] at this ⊢
    linarith
  refine ⟨?_, ?_⟩
  · have := mono h
    rwa [legReach_of_le (t := 15 / 16) (by norm_num)] at this
  · rcases le_total t (17 / 16) with ht | ht
    · exact (mono ht).trans_eq (legReach_of_ge le_rfl)
    · exact (legReach_of_ge ht).le

/-- An upright strand at an upward node, its cross sections turned like those of a ribbon. -/
def legStrand (m : Fin 4) (q : ℝ × ℂ) : E :=
  !₂[(legAim m).1 + (if m < 2 then -1 else 1) * (2 * tubeRadius * q.2.im),
    -q.1 / 75, (legAim m).2 + 2 * tubeRadius * q.2.re]

/-- Above the box an upright strand is the ribbon of its arc. -/
theorem legStrand_eq_ribbonTube (j : Fin 10) {t : ℝ} (ht : t ≤ 108) (w : ℂ) :
    endCentre (arcEnd true j false).1 + endSide (arcEnd true j false).1
        (legStrand (upSlot (arcEnd true j false).1 (arcEnd true j false).2) (t, w)) =
      ribbonTube (positiveArcs.arc j) (t / 75 - 29 / 20, 2 * Complex.I * w) ∧
    endCentre (arcEnd true j true).1 + endSide (arcEnd true j true).1
        (legStrand (upSlot (arcEnd true j true).1 (arcEnd true j true).2) (t, w)) =
      ribbonTube (positiveArcs.arc j) ((endLength - t) / 75 - 29 / 20, 2 * Complex.I * w) := by
  have e1 := (arcEnd_strand true j).1
  have e2 := (arcEnd_strand true j).2
  rw [ribbonTube_before j (by linarith), ribbonTube_after j (by simp only [endLength]; linarith)]
  generalize arcEnd true j false = p at e1
  generalize arcEnd true j true = q at e2
  obtain ⟨k, m⟩ := p
  obtain ⟨k', m'⟩ := q
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases k <;> fin_cases m <;> simp at e1 <;> fin_cases i <;>
      simp [legStrand, endCentre, endSide, upSlot, fingerSign, fingerFace, legAim, Fin.rev,
        strandPlace] <;> ring
  · ext i
    fin_cases k' <;> fin_cases m' <;> simp at e2 <;> fin_cases i <;>
      simp [legStrand, endCentre, endSide, upSlot, fingerSign, fingerFace, legAim, Fin.rev,
        strandPlace, endLength] <;> ring

/-- The last part of a leg is the ribbon of its arc. -/
theorem fingerLeg_eq_ribbonTube (j : Fin 10) {t : ℝ} (h : 5 / 2 ≤ t) (ht : t ≤ 108) (w : ℂ) :
    fingerLeg (arcEnd true j false) (t, w) =
        ribbonTube (positiveArcs.arc j) (t / 75 - 29 / 20, 2 * Complex.I * w) ∧
      fingerLeg (arcEnd true j true) (t, w) =
        ribbonTube (positiveArcs.arc j) ((endLength - t) / 75 - 29 / 20, 2 * Complex.I * w) := by
  rw [fingerLeg, fingerLeg, legChart_of_ge _ h, legChart_of_ge _ h]
  exact legStrand_eq_ribbonTube j ht w

/-- A leg in its finger is smooth. -/
theorem contDiff_fingerLeg (p : Fin 5 × Fin 4) : ContDiff ℝ ∞ (fingerLeg p) := by
  have := contDiff_legChart (upSlot p.1 p.2)
  have h := contDiff_piLp 2 |>.1 this
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> cases hk : fingerSign true p.1 <;> simp [fingerLeg, endSide, hk] <;> fun_prop

/-- Near the first node a tube is linear in the chart of the node. -/
theorem endTube_of_le (j : Fin 10) {u : ℝ} (h : u ≤ 1 / 4) (w : ℂ) :
    endTube j (u, w) = endNode (arcEnd true j false).1
      (u • legDir (upSlot (arcEnd true j false).1 (arcEnd true j false).2) +
        legSection (upSlot (arcEnd true j false).1 (arcEnd true j false).2) w) := by
  rw [endTube, if_pos (by dsimp only; linarith), fingerLeg, legChart_of_le _ h, endNode]

/-- Near the last node a tube is linear in the chart of the node. -/
theorem endTube_of_ge (j : Fin 10) {u : ℝ} (h : endLength - 1 / 4 ≤ u) (w : ℂ) :
    endTube j (u, w) = endNode (arcEnd true j true).1
      ((endLength - u) • legDir (upSlot (arcEnd true j true).1 (arcEnd true j true).2) +
        legSection (upSlot (arcEnd true j true).1 (arcEnd true j true).2) w) := by
  rw [endTube, if_neg (by dsimp only; simp only [endLength] at *; linarith),
    if_pos (by dsimp only; linarith), fingerLeg, legChart_of_le _ (by linarith), endNode]

/-- Away from the nodes a tube is the ribbon of its arc, a quarter turn from the meridional
vector. -/
theorem endTube_middle (j : Fin 10) {u : ℝ} (h : 5 / 2 ≤ u) (h' : u ≤ endLength - 5 / 2) (w : ℂ) :
    endTube j (u, w) =
      ribbonTube (positiveArcs.arc j) (u / 75 - 29 / 20, 2 * Complex.I * w) := by
  rw [endTube]
  split_ifs with h1 h2
  · exact (fingerLeg_eq_ribbonTube j h (le_trans h1.le (by norm_num)) w).1
  · dsimp only at h2
    rw [(fingerLeg_eq_ribbonTube j (by linarith) (by linarith) w).2, sub_sub_cancel]
  · rfl

/-- The tube along an arc is smooth. -/
theorem contDiff_ribbonTube (B : BlockArcs) (j : Fin 10) :
    ContDiff ℝ ∞ (ribbonTube (B.arc j)) := by
  have hd : ContDiff ℝ ∞ (deriv (B.arc j)) := (contDiff_infty_iff_deriv.1 (B.contDiff_arc j)).2
  have h : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => deriv (B.arc j) p.1 i := fun i =>
    ((contDiff_piLp 2).1 hd i).comp contDiff_fst
  have ha : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => B.arc j p.1 i := fun i =>
    ((contDiff_piLp 2).1 (B.contDiff_arc j) i).comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      (√(deriv (B.arc j) p.1 0 ^ 2 + deriv (B.arc j) p.1 1 ^ 2))⁻¹ := by
    have hne : ∀ p : ℝ × ℂ, 0 < deriv (B.arc j) p.1 0 ^ 2 + deriv (B.arc j) p.1 1 ^ 2 := fun p => by
      rcases B.shadow_regular j p.1 with e | e <;> positivity
    exact ((((h 0).pow 2).add ((h 1).pow 2)).sqrt fun p => (hne p).ne').inv
      fun p => (sqrt_pos.2 (hne p)).ne'
  have h0 := h 0
  have h1 := h 1
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha 2
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [ribbonTube, shadowNormal] <;> fun_prop

/-- A tube of the last waypoint is smooth. -/
theorem contDiff_endTube (j : Fin 10) : ContDiff ℝ ∞ (endTube j) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨u, w⟩ => ?_
  have hmid : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
      ribbonTube (positiveArcs.arc j) (q.1 / 75 - 29 / 20, 2 * Complex.I * q.2) :=
    (contDiff_ribbonTube positiveArcs j).comp (by fun_prop)
  rcases lt_or_ge u 3 with h | h
  · exact (contDiff_fingerLeg _).contDiffAt.congr_of_eventuallyEq
      ((continuous_fst.tendsto (u, w)).eventually (Iio_mem_nhds h) |>.mono fun q hq => if_pos hq)
  rcases lt_or_ge (endLength - 3) u with h' | h'
  · refine ((contDiff_fingerLeg (arcEnd true j true)).comp
      ((contDiff_const (c := endLength).sub contDiff_fst).prodMk
      contDiff_snd)).contDiffAt.congr_of_eventuallyEq
      ((continuous_fst.tendsto (u, w)).eventually (Ioi_mem_nhds h') |>.mono fun q hq => ?_)
    rw [endTube, if_neg (by simp only [endLength] at hq ⊢; linarith [hq]), if_pos hq]
    rfl
  · refine hmid.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.tendsto (u, w)).eventually
      (Ioo_mem_nhds (show (5 / 2 : ℝ) < u by linarith)
        (show u < endLength - 5 / 2 by linarith))] with q hq
    exact endTube_middle j hq.1.le hq.2.le q.2

/-! ### The round model -/

/-- Four numbers of sum zero are the node coordinates of their vector. -/
theorem nodeCoord_nodeVector {y : Fin 4 → ℝ} (h : ∑ i, y i = 0) : nodeCoord (nodeVector y) = y := by
  rw [Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp [nodeVector, nodeCoord] <;> linarith

/-- The node coordinates of a cross section are those on the triangle of the leg. -/
theorem nodeCoord_legSection (m i : Fin 4) (w : ℂ) :
    nodeCoord (legSection m w) i = triangleLift (strandFace true m) w i := by
  refine congrFun (nodeCoord_nodeVector ?_) i
  rw [Fin.sum_univ_succAbove _ (strandFace true m)]
  simp [triangleLift, Fin.sum_univ_three]
  ring

/-- The node coordinates of the direction of a leg. -/
theorem nodeCoord_legDir (m i : Fin 4) :
    nodeCoord (legDir m) i = if i = strandFace true m then -3 / 2 else 1 / 2 := by
  fin_cases m <;> fin_cases i <;> simp [legDir, nodeVector, nodeCoord, strandFace] <;> norm_num

/-- The other face and the triangle of an end of an arc, in the tetrahedron of the end. -/
theorem succAbove_strandFace (j : Fin 10) (e : Bool) :
    let k := (arcEnd true j e).1
    let v := strandFace true (upSlot k (arcEnd true j e).2)
    fingerFace true (arcEnd true j (!e)).1 = (fingerFace true k).succAbove v ∧
      ∀ i, arcTriangle j i = (fingerFace true k).succAbove (v.succAbove i) := by
  revert j e; decide

/-- In the round model the half of a tube at one of its ends is the cone on its cross sections in
the node chart, in the same coordinates as the last waypoint. -/
theorem tubePoint_eq_nodePoint (j : Fin 10) (e : Bool) {s : ℝ} (hs : s ≤ 1 / 2) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 2) :
    tubePoint (fingerFace true (arcEnd true j e).1) (fingerFace true (arcEnd true j (!e)).1)
        (arcTriangle j) (s, w) =
      nodePoint (fingerFace true (arcEnd true j e).1) ((20 - 25 * s)⁻¹ •
        ((5 / 2 * s) • legDir (upSlot (arcEnd true j e).1 (arcEnd true j e).2) +
          legSection (upSlot (arcEnd true j e).1 (arcEnd true j e).2) w)) := by
  obtain ⟨hb, ht⟩ := succAbove_strandFace j e
  set k := (arcEnd true j e).1
  set m := upSlot k (arcEnd true j e).2
  set v := strandFace true m
  rw [hb]
  have hne : fingerFace true k ≠ (fingerFace true k).succAbove v := (Fin.succAbove_ne _ _).symm
  have ha : fingerFace true k ∉ range (arcTriangle j) := fun ⟨i, hi⟩ =>
    fingerFace_arcEnd true j e i hi.symm
  have hv : (fingerFace true k).succAbove v ∉ range (arcTriangle j) := fun ⟨i, hi⟩ =>
    fingerFace_arcEnd true j (!e) i (hb.trans hi.symm)
  funext u
  rw [tubePoint_eq hne ha hv hs hw u]
  have h0 : (4 - 5 * s : ℝ) ≠ 0 := by linarith
  have hlin : ∀ i, nodeCoord ((20 - 25 * s)⁻¹ • ((5 / 2 * s) • legDir m + legSection m w)) i =
      (5 * (4 - 5 * s))⁻¹ * (5 / 2 * s * nodeCoord (legDir m) i +
          nodeCoord (legSection m w) i) := by
    intro i
    rw [show (20 - 25 * s : ℝ) = 5 * (4 - 5 * s) by ring]
    fin_cases i <;> simp [nodeCoord] <;> ring
  rcases Fin.eq_self_or_eq_succAbove (fingerFace true k) u with rfl | ⟨i, rfl⟩
  · rw [nodePoint_self, triangleShift_eq_zero ha, centreDir, centreDir, if_pos rfl, if_neg hne]
    simp
    left
    ring
  rw [nodePoint_succAbove, hlin, nodeCoord_legDir, nodeCoord_legSection]
  rcases Fin.eq_self_or_eq_succAbove v i with rfl | ⟨l, rfl⟩
  · rw [triangleShift_eq_zero hv, centreDir, centreDir, if_pos rfl, if_neg hne.symm, if_pos rfl,
      triangleLift, Fin.insertNth_apply_same]
    field_simp
    ring
  · rw [← ht, centreDir, centreDir,
      if_neg (show arcTriangle j l ≠ fingerFace true k from fun h => ha ⟨l, h⟩),
      if_neg (show arcTriangle j l ≠ (fingerFace true k).succAbove v from fun h => hv ⟨l, h⟩),
      if_neg (Fin.succAbove_ne v l), triangleLift, Fin.insertNth_apply_succAbove]
    have hinj : Function.Injective (arcTriangle j) := by clear * -; revert j; decide
    fin_cases l <;> simp [triangleShift, hinj.eq_iff] <;> field_simp <;> ring

end Canon.CraneYetter

end
