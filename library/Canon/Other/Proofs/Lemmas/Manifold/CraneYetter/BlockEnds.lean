import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Strands
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockMirror
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# From the last waypoint to the model of a block

The node regions and the thin tubes of the last waypoint are carried onto the cones and the cut
tubes of the block: at each finger by one map in the coordinates of the node, mirrored at downward
fingers, and along the arcs by widening inside the ribbons.

## Main definitions

* `Canon.CraneYetter.endCoord`: finger coordinates in levels;
* `Canon.CraneYetter.endLine`: the lines along the tubes of the last waypoint.

## Main results

* `Canon.CraneYetter.exists_blockEnds`: **the last step to the block model**;
* `Canon.CraneYetter.cutTubes_positiveArcs`: the cut tubes as unions of lines;
* `Canon.CraneYetter.exists_separated_endLines`: the lines are disjoint and off the nodes.
-/

open Set Metric Real
open scoped Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### Levels and fingers -/

/-- Finger coordinates of level coordinates. -/
def endCoord (q : ℝ × ℂ) : ℂ × ℝ := ((40 / 3 : ℝ) • (q.2 - endAxis), 16 * (-q.1 / 75 - 1 / 20))

/-- Every point has finger coordinates. -/
theorem endCoord_surjective : Function.Surjective endCoord := fun x =>
  ⟨(-75 * (x.2 / 16 + 1 / 20), (3 / 40 : ℝ) • x.1 + endAxis),
    Prod.ext (by simp only [endCoord, add_sub_cancel_right, smul_smul]; norm_num)
      (by simp only [endCoord]; ring)⟩

/-- In finger coordinates the cone of an end is the open cone of the model. -/
theorem endCoord_image_endCone : endCoord '' endCone = openConeModel false := by
  have key : ∀ q, endCoord q ∈ openConeModel false ↔ q ∈ endCone := fun q => by
    simp only [openConeModel, endCone, endCoord, sideSign, cond_false, mem_ofPred_eq, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 40 / 3)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← image_preimage_eq (openConeModel false) endCoord_surjective]
  congr 1
  exact Set.ext fun q => (key q).symm

/-- In finger coordinates the rim of the cone of an end is the boundary of the cone of the model. -/
theorem endCoord_image_endConeRim : endCoord '' endConeRim = coneBoundaryModel false := by
  have key : ∀ q, endCoord q ∈ coneBoundaryModel false ↔ q ∈ endConeRim := fun q => by
    simp only [coneBoundaryModel, endConeRim, endCoord, sideSign, cond_false, mem_ofPred_eq,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 40 / 3)]
    constructor <;> rintro ⟨h1, h2, h3 | h3⟩
    exacts [⟨by linarith, by linarith, .inr (by linarith)⟩,
      ⟨by linarith, by linarith, .inl (by linarith)⟩,
      ⟨by linarith, by linarith, .inr (by linarith)⟩,
      ⟨by linarith, by linarith, .inl (by linarith)⟩]
  rw [← image_preimage_eq (coneBoundaryModel false) endCoord_surjective]
  congr 1
  exact Set.ext fun q => (key q).symm

/-- The coordinates of a finger about its node as a homeomorphism of space. -/
def endPlace (k : Fin 5) : E ≃ₜ E where
  toFun y := endCentre k + endSide k y
  invFun x := endSide k (x - endCentre k)
  left_inv y := by
    simp only [add_sub_cancel_left]
    ext i
    by_cases h : fingerSign true k <;> fin_cases i <;> simp [endSide, h]
  right_inv x := by
    ext i
    by_cases h : fingerSign true k <;> fin_cases i <;> simp [endSide, h]
  continuous_toFun := by
    refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    by_cases h : fingerSign true k <;> fin_cases i <;> simp [h] <;> fun_prop
  continuous_invFun := by
    have h0 : Continuous fun x : E => x - endCentre k := continuous_id.sub continuous_const
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    by_cases h : fingerSign true k <;> fin_cases i <;> simp [h] <;> fun_prop

/-- The place of an end is the centre and the turn of its side. -/
theorem endPlace_apply (k : Fin 5) (y : E) : endPlace k y = endCentre k + endSide k y := rfl

/-- A point given by depth and cross section lies at its finger coordinates, mirrored at downward
fingers. -/
theorem endPlace_depthPoint (k : Fin 5) (q : ℝ × ℂ) : endPlace k (depthPoint q) =
    fingerPoint k (if fingerSign true k then endCoord q else fingerMirror (endCoord q)) := by
  rw [endPlace_apply, depthPoint_apply]
  ext i
  by_cases h : fingerSign true k <;> fin_cases i <;>
    simp [h, endSide, endCentre, fingerPoint, fingerMirror, endCoord, endAxis, Complex.smul_re,
        Complex.smul_im,
      -Complex.real_smul] <;>
    ring

private theorem endPlace_image_cone (k : Fin 5) {S : Set (ℝ × ℂ)} {P : ℝ → ℝ → Prop}
    (h : endCoord '' S = {x | P ‖x.1‖ x.2}) :
    endPlace k '' (depthPoint '' S) = fingerPoint k '' {x | P ‖x.1‖ x.2} := by
  rw [image_image, image_congr (g := fingerPoint k ∘ (fun x => if fingerSign true k then x
    else fingerMirror x) ∘ endCoord) fun q _ => endPlace_depthPoint k q, image_comp, image_comp, h]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    dsimp only
    split_ifs
    · exact hy
    · simpa [norm_fingerMirror] using hy
  · intro hx
    by_cases hk : fingerSign true k
    · exact ⟨x, hx, by simp [hk]⟩
    · exact ⟨fingerMirror x, by simpa [norm_fingerMirror] using hx, by
        simp [hk, fingerMirror_fingerMirror]⟩

/-- The cone of an end is placed on the cone of the block model. -/
theorem endPlace_endCone (k : Fin 5) : endPlace k '' (depthPoint '' endCone) = modelCone k :=
  endPlace_image_cone k (P := fun r u => r < sideSign false * u - 1 / 2 ∧ sideSign false * u < 1)
    endCoord_image_endCone

/-- The rim of the cone of an end is placed on the boundary of the cone of the block model. -/
theorem endPlace_endConeRim (k : Fin 5) :
    endPlace k '' (depthPoint '' endConeRim) = modelConeBoundary k :=
  endPlace_image_cone k (P := fun r u => r ≤ sideSign false * u - 1 / 2 ∧ sideSign false * u ≤ 1 ∧
    (r = sideSign false * u - 1 / 2 ∨ sideSign false * u = 1)) endCoord_image_endConeRim

/-! ### The lines along the tubes -/

/-- The radial scale of the tube of radius `c` of the last waypoint. -/
def endRadius (c : ℝ) (j : Fin 10) (u : ℝ) (e : ℂ) : ℝ :=
  if u ≤ endLength / 2 then
    legRadius c (upSlot (arcEnd true j false).1 (arcEnd true j false).2) u e
  else legRadius c (upSlot (arcEnd true j true).1 (arcEnd true j true).2) (endLength - u) e

/-- A line along a tube of the last waypoint. -/
def endLine (c : ℝ) (j : Fin 10) (e : ℂ) (u : ℝ) : E := endTube j (u, endRadius c j u e • e)

/-- The line on a ribbon that an upright strand at a level is. -/
private def ribbonLine (c : ℝ) (j : Fin 10) (e : ℂ) (u : ℝ) : E :=
  ribbonTube (positiveArcs.arc j)
    (u / 75 - 29 / 20, endFlare c (min u (endLength - u)) • (Complex.I * e))

private theorem legRadius_of_upright {c : ℝ} (m : Fin 4) {t : ℝ} (ht : 2 ≤ t) (e : ℂ) :
    legRadius c m t e • e = c • e := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  rw [legRadius, min_eq_right (by linarith),
    show legQuarterTurn t = 1 from smoothTransition.one_of_one_le (by linarith)]
  simp [he]

/-- Next to its first end a line is the leg's line in the place of that end. -/
theorem endLine_false (c : ℝ) (j : Fin 10) (e : ℂ) {t : ℝ} (ht : t ≤ 20) :
    endLine c j e t = endPlace (arcEnd true j false).1
      (legChart (upSlot (arcEnd true j false).1 (arcEnd true j false).2)
        (t, legRadius c (upSlot (arcEnd true j false).1 (arcEnd true j false).2) t e • e)) := by
  rw [endLine, endRadius, if_pos (show t ≤ endLength / 2 by simp only [endLength]; linarith)]
  rcases lt_or_ge t 3 with h | h
  · exact if_pos h
  · rw [endTube_middle j (by linarith) (by simp only [endLength]; linarith)]
    exact ((fingerLeg_eq_ribbonTube j (by linarith) (by linarith) _).1).symm

/-- Next to its last end a line is the leg's line in the place of that end. -/
theorem endLine_true (c : ℝ) (j : Fin 10) (e : ℂ) {t : ℝ} (ht : t ≤ 20) :
    endLine c j e (endLength - t) = endPlace (arcEnd true j true).1
      (legChart (upSlot (arcEnd true j true).1 (arcEnd true j true).2)
        (t, legRadius c (upSlot (arcEnd true j true).1 (arcEnd true j true).2) t e • e)) := by
  have hU : ¬ endLength - t ≤ endLength / 2 := by simp only [endLength]; linarith
  rw [endLine, endRadius, if_neg hU, sub_sub_cancel]
  rcases lt_or_ge t 3 with h | h
  · rw [endTube, if_neg (by simp only [endLength]; linarith), if_pos (by simp only; linarith)]
    simp only [sub_sub_cancel]
    rfl
  · rw [endTube_middle j (by simp only [endLength]; linarith) (by linarith)]
    exact ((fingerLeg_eq_ribbonTube j (by linarith) (by linarith) _).2).symm

private theorem ribbonLine_false (c : ℝ) (j : Fin 10) (e : ℂ) {l : ℝ} (hl : l ≤ 20) :
    endPlace (arcEnd true j false).1
      (legStrand (upSlot (arcEnd true j false).1 (arcEnd true j false).2)
        (l, (endFlare c l / 2) • e)) = ribbonLine c j e l := by
  rw [endPlace_apply, (legStrand_eq_ribbonTube j (by linarith) _).1, ribbonLine,
    min_eq_left (by simp only [endLength]; linarith)]
  congr 2
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private theorem ribbonLine_true (c : ℝ) (j : Fin 10) (e : ℂ) {l : ℝ} (hl : l ≤ 20) :
    endPlace (arcEnd true j true).1
      (legStrand (upSlot (arcEnd true j true).1 (arcEnd true j true).2)
        (l, (endFlare c l / 2) • e)) = ribbonLine c j e (endLength - l) := by
  rw [endPlace_apply, (legStrand_eq_ribbonTube j (by linarith) _).2, ribbonLine,
    min_eq_right (by simp only [endLength]; linarith), sub_sub_cancel]
  congr 2
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private theorem ribbonLine_middle (c : ℝ) (j : Fin 10) (e : ℂ) {u : ℝ} (h : 20 ≤ u)
    (h' : u ≤ endLength - 20) : endLine c j e u = ribbonLine c j e u := by
  have hr : endRadius c j u e • e = c • e := by
    rw [endRadius]
    split_ifs
    · exact legRadius_of_upright _ (by linarith) e
    · exact legRadius_of_upright _ (by linarith) e
  rw [endLine, hr, endTube_middle j (by linarith) (by linarith), ribbonLine,
    endFlare_of_ge (le_min (by linarith) (by linarith))]
  congr 2
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-! ### Heights -/

/-- The height of a point of a ribbon outside the box. -/
private theorem ribbonTube_height_le (j : Fin 10) (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 2) :
    ribbonTube (positiveArcs.arc j) (s, z) 1 ≤ 45 / 2 + 1 / 100 + max 0 (max (-s) (s - 1)) := by
  have h0 := le_max_left 0 (max (-s) (s - 1))
  rcases lt_or_ge s 0 with h | h
  · rw [ribbonTube_before j h]
    have := (le_max_left (-s) (s - 1)).trans (le_max_right 0 _)
    simp
    linarith
  rcases lt_or_ge 1 s with h1 | h1
  · rw [ribbonTube_after j h1]
    have := (le_max_right (-s) (s - 1)).trans (le_max_right 0 _)
    simp
    linarith
  · have hm := (positiveArcs.arc_mem j s ⟨h, h1⟩).2.1.2
    set w := deriv (positiveArcs.arc j) s
    have hn : |shadowNormal w 1| ≤ 1 := by
      simp [shadowNormal, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact inv_mul_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _)
    have hp : (tubeRadius * z.re) * shadowNormal w 1 ≤ 1 / 100 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      refine (mul_le_of_le_one_right (by positivity) hn).trans ?_
      rw [tubeRadius, abs_of_pos (by norm_num)]
      linarith [(Complex.abs_re_le_norm z).trans hz]
    have e : ribbonTube (positiveArcs.arc j) (s, z) 1 =
        positiveArcs.arc j s 1 + tubeRadius * z.re * shadowNormal w 1 := by
      simp [ribbonTube, w]
    linarith

/-- A leg stays in the column of its finger. -/
private theorem abs_legChart_fst (m : Fin 4) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) {e : ℂ}
    (he : ‖e‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |legChart m (t, legRadius c m t e • e) 0| ≤ 1 := by
  obtain ⟨-, hv⟩ := norm_legRadius_smul (m := m) hc he ht
  set v := legRadius c m t e • e
  have hv' : ‖v‖ ≤ 1 / 10 := hv.trans (by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right t 1) hc.1.le, hc.2])
  have h0 : endLinear (legSection m v) 0 =
      (meetMap m v).re - levelTilt m v * (legAim m).1 := by linarith [(endLinear_legSection m v).1]
  have hm := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_meetMap_le m v))
  have hs : |(strandMap m v).re| ≤ 2 * tubeRadius * ‖v‖ :=
    (Complex.abs_re_le_norm _).trans (norm_strandMap m v).le
  have hT := abs_levelTilt_le m v
  have ha : |(legAim m).1| ≤ 1 / 40 := by fin_cases m <;> norm_num [legAim, strandPlace]
  have hr : |legReach t| ≤ 1 := by
    rcases le_total t (15 / 16) with h | h
    · rw [legReach_of_le (by linarith), abs_of_nonneg ht]; linarith
    · obtain ⟨r1, r2⟩ := legReach_mem h
      rw [abs_le]; constructor <;> linarith
  obtain ⟨q0, q1⟩ := legQuarterTurn_mem t
  obtain ⟨l0, l1⟩ := legLevel_mem t
  have e : legChart m (t, v) 0 = legReach t * (legAim m).1 + (1 - legQuarterTurn t) *
      (meetMap m v).re -
      (1 - legQuarterTurn t) * (1 - legLevel t) * (levelTilt m v * (legAim m).1) +
      legQuarterTurn t * (strandMap m v).re := by
    simp [legChart, legFootprint, h0, strandMap, levelTilt]
    ring
  have b1 : |legReach t * (legAim m).1| ≤ 1 / 40 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans ha
  have b2 : |(1 - legQuarterTurn t) * (meetMap m v).re| ≤ 1 / 10 * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 q1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (abs_le.2 hm)
  have b3 : |(1 - legQuarterTurn t) * (1 - legLevel t) * (levelTilt m v * (legAim m).1)| ≤
      3 * ‖v‖ * (1 / 40) := by
    rw [abs_mul, abs_mul (levelTilt m v),
      abs_of_nonneg (mul_nonneg (sub_nonneg.2 q1) (sub_nonneg.2 l1))]
    exact (mul_le_of_le_one_left (by positivity)
      (mul_le_one₀ (by linarith) (sub_nonneg.2 l1) (by linarith))).trans
      (mul_le_mul hT ha (abs_nonneg _) (by positivity))
  have b4 : |legQuarterTurn t * (strandMap m v).re| ≤ 2 * tubeRadius * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg q0]
    exact (mul_le_of_le_one_left (abs_nonneg _) q1).trans hs
  simp only [tubeRadius] at b4
  rw [e]
  obtain ⟨_, _⟩ := abs_le.1 b1
  obtain ⟨_, _⟩ := abs_le.1 b2
  obtain ⟨_, _⟩ := abs_le.1 b3
  obtain ⟨_, _⟩ := abs_le.1 b4
  rw [abs_le]
  constructor <;> linarith

/-- The box about a node. -/
private def endBox (k : Fin 5) : Set E :=
  endPlace k '' (depthPoint '' {q | |q.1| < 13 ∧ ‖q.2‖ < 1 / 10})

private theorem endBox_bounds {k : Fin 5} {x : E} (hx : x ∈ endBox k) :
    |x 0 - 16 * (k : ℕ)| < 1 / 10 ∧ 24 - 1 / 20 - 13 / 75 < x 1 := by
  obtain ⟨_, ⟨q, ⟨h1, h2⟩, rfl⟩, rfl⟩ := hx
  have hre := (Complex.abs_re_le_norm q.2).trans_lt h2
  obtain ⟨a, b⟩ := abs_lt.1 h1
  rw [endPlace_apply, depthPoint_apply]
  by_cases hk : fingerSign true k <;> simp [endCentre, endSide, hk] <;>
    exact ⟨hre.trans_eq (by norm_num), by linarith⟩

private theorem disjoint_endBox : Pairwise fun k k' => Disjoint (endBox k) (endBox k') := by
  intro k k' hkk
  refine disjoint_left.2 fun x hx hx' => hkk (Fin.ext ?_)
  obtain ⟨h1, h2⟩ := abs_lt.1 (endBox_bounds hx).1
  obtain ⟨h3, h4⟩ := abs_lt.1 (endBox_bounds hx').1
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast h
    linarith
  · have : ((k' : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
    linarith

/-! ### The homeomorphisms -/

/-- A continuous map of levels into space that is injective on an open set embeds it openly. -/
theorem isOpenEmbedding_restrict {V : Set (ℝ × ℂ)} (hV : IsOpen V) {f : ℝ × ℂ → E}
    (hf : Continuous f) (hinj : InjOn f V) : Topology.IsOpenEmbedding fun p : V => f p := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.comp continuous_subtype_val) (fun a b h => Subtype.ext (hinj a.2 b.2 h)) fun O hO => ?_
  have hO' : IsOpen (Subtype.val '' O : Set (ℝ × ℂ)) := hV.isOpenMap_subtype_val O hO
  have := isOpen_image_of_continuousOn_injOn hO'
    ((depthPoint.symm.continuous.comp hf).continuousOn)
    ((depthPoint.symm.injective.comp_injOn (hinj.mono (by simp))))
  rw [image_comp, ← image_image, depthPoint.symm.isOpen_image] at this
  simpa only [image_image] using this

/-- Widening the tubes inside the ribbons, fixing what is above the levels of the strands at which
they have their radius. -/
private theorem exists_ribbonWiden {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ S : E ≃ₜ E, (∀ j e u, ‖e‖ ≤ 1 → S (ribbonLine c j e u) =
        ribbonTube (positiveArcs.arc j) (u / 75 - 29 / 20, Complex.I * e)) ∧
      ∀ x : E, 2393 / 100 ≤ x 1 → S x = x := by
  set R : ℝ → ℝ := fun s => endFlare c (min (75 * (s + 29 / 20)) (endLength - 75 * (s + 29 / 20)))
    with hR
  have hRm : ∀ s, R s ∈ Ioc (0 : ℝ) 1 := fun s => endFlare_mem hc _
  have hRc : Continuous R := (continuous_endFlare c).comp (by fun_prop)
  obtain ⟨W, hray, hin, -, hfix, -⟩ := exists_rayRescale (X := ℝ) (E := ℂ)
    (g := fun p => ‖p.2‖ / R p.1) (g' := fun p => ‖p.2‖) (N := fun p => 5 / 7 * ‖p.2‖)
    (continuous_snd.norm.div (hRc.comp continuous_fst) fun p => (hRm p.1).1.ne')
    continuous_snd.norm (by fun_prop)
    (fun s z r hr => by simp only [norm_smul, Real.norm_of_nonneg hr, mul_div_assoc])
    (fun s z r hr => by simp only [norm_smul, Real.norm_of_nonneg hr])
    (fun s z r hr => by simp only [norm_smul, Real.norm_of_nonneg hr]; ring)
    fun s z hz => by
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      refine ⟨by positivity, ?_, by linarith⟩
      rw [lt_div_iff₀ (hRm s).1]
      nlinarith [(hRm s).2]
  have hW1 : ∀ p, (W p).1 = p.1 := fun p => by
    obtain ⟨r, -, h⟩ := hray p
    rw [h]
  have hfixp : ∀ p : ℝ × ℂ, 7 / 5 ≤ ‖p.2‖ ∨ R p.1 = 1 → W p = p := fun p hp =>
    hfix p (hp.imp (fun h => by linarith) fun h => by simp [h])
  -- each ribbon is an open piece of space
  set V : Set (ℝ × ℂ) := {p | ‖p.2‖ < 3 / 2} with hV
  have hVopen : IsOpen V := isOpen_lt continuous_snd.norm continuous_const
  have hinv : ∀ p, p ∈ V ↔ W p ∈ V := fun p => by
    constructor <;> intro h <;> by_contra h'
    · have := hfixp (W p) (.inl (by simp only [hV, mem_ofPred_eq, not_lt] at h'; linarith))
      exact h' ((W.injective this).symm ▸ h)
    · rw [hfixp p (.inl (by simp only [hV, mem_ofPred_eq, not_lt] at h'; linarith))] at h
      exact h' h
  have hopen : ∀ j, Topology.IsOpenEmbedding fun p : V => ribbonTube (positiveArcs.arc j) p :=
      fun j =>
    isOpenEmbedding_restrict hVopen (contDiff_ribbonTube positiveArcs j).continuous
      fun p hp p' hp' h =>
        (positiveArcs.ribbonTube_inj j j p p' (le_of_lt hp) (le_of_lt hp') h).2
  set Kset : Set (ℝ × ℂ) :=
    Icc (-141 / 100) (241 / 100) ×ˢ closedBall (0 : ℂ) (7 / 5) with hK
  have hKV : Kset ⊆ V := fun p hp => by
    have := mem_closedBall_zero_iff.1 hp.2
    simp only [hV, mem_ofPred_eq]
    linarith
  have hout : ∀ p, p ∉ Kset → W p = p := fun p hp => by
    refine hfixp p ?_
    by_contra h
    push Not at h
    refine hp ⟨?_, mem_closedBall_zero_iff.2 h.1.le⟩
    by_contra hs
    refine h.2 (endFlare_of_le ?_)
    simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with hs | hs
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by simp only [endLength]; linarith)
  have hext : ∀ j, ∃ ψ : E ≃ₜ E,
      (∀ p : V, ψ (ribbonTube (positiveArcs.arc j) p) = ribbonTube (positiveArcs.arc j) (W p)) ∧
      ∀ y ∉ ribbonTube (positiveArcs.arc j) '' Kset, ψ y = y := fun j => by
    obtain ⟨ψ, h1, h2⟩ := exists_homeomorph_extend (hopen j) (W.subtype hinv)
      (K := Subtype.val ⁻¹' Kset)
      (Subtype.isCompact_iff.2 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hKV]
        exact isCompact_Icc.prod (isCompact_closedBall 0 _)))
      fun p hp => Subtype.ext (hout p hp)
    refine ⟨ψ, fun p => h1 p, fun y hy => h2 y ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact hy ⟨p, hp, rfl⟩
  choose ψ hψ hψ' using hext
  obtain ⟨S, hS, hS'⟩ := exists_homeomorph_of_disjoint_supports ψ
    (fun j => ribbonTube (positiveArcs.arc j) '' Kset)
    (fun i j hij => disjoint_left.2 fun y hy hy' => by
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨p', hp', e⟩ := hy'
      exact hij (positiveArcs.ribbonTube_inj j i p' p (le_of_lt (hKV hp')) (le_of_lt (hKV hp))
        e).1.symm) hψ'
  have happ : ∀ j p, p ∈ V →
      S (ribbonTube (positiveArcs.arc j) p) = ribbonTube (positiveArcs.arc j) (W p) := by
    intro j p hp
    by_cases hy : ribbonTube (positiveArcs.arc j) p ∈ ribbonTube (positiveArcs.arc j) '' Kset
    · rw [hS j _ hy]
      exact hψ j ⟨p, hp⟩
    rw [hS' _ fun i hi => ?_, hout p fun h => hy (mem_image_of_mem _ h)]
    obtain ⟨p', hp', e⟩ := hi
    obtain ⟨rfl, rfl⟩ := positiveArcs.ribbonTube_inj i j p' p (le_of_lt (hKV hp')) (le_of_lt hp) e
    exact hy (mem_image_of_mem _ hp')
  refine ⟨S, fun j e u he => ?_, fun x hx => hS' x fun j hj => ?_⟩
  · have hu : R (u / 75 - 29 / 20) = endFlare c (min u (endLength - u)) := by
      rw [hR]
      simp only
      rw [show 75 * (u / 75 - 29 / 20 + 29 / 20) = u by ring]
    have hfl := endFlare_mem hc (min u (endLength - u))
    have hz : ‖endFlare c (min u (endLength - u)) • (Complex.I * e)‖ =
        endFlare c (min u (endLength - u)) * ‖e‖ := by
      rw [norm_smul, Real.norm_of_nonneg hfl.1.le, norm_mul, Complex.norm_I, one_mul]
    rw [ribbonLine, happ j _ (by
      simp only [hV, mem_ofPred_eq, hz]
      nlinarith [norm_nonneg e, hfl.2])]
    congr 1
    have h1 := hin (u / 75 - 29 / 20, endFlare c (min u (endLength - u)) • (Complex.I * e))
      (by simp only [hu, hz]; rw [mul_div_cancel_left₀ _ hfl.1.ne']; exact he)
    obtain ⟨r, hr, h2⟩ :=
        hray (u / 75 - 29 / 20, endFlare c (min u (endLength - u)) • (Complex.I * e))
    rw [h2] at h1 ⊢
    refine Prod.ext rfl ?_
    simp only [norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hfl.1.le, norm_mul,
      Complex.norm_I, one_mul, hu, mul_div_cancel_left₀ _ hfl.1.ne'] at h1
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    simp only [smul_smul]
    rw [← mul_assoc] at h1
    rw [mul_eq_right₀ (norm_ne_zero_iff.2 he0) |>.1 h1, one_smul]
  · obtain ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩ := hj
    have h := ribbonTube_height_le j s ((mem_closedBall_zero_iff.1 hz).trans (by norm_num))
    have : max 0 (max (-s) (s - 1)) ≤ 141 / 100 :=
      max_le (by norm_num) (max_le (by linarith [hs.1]) (by linarith [hs.2]))
    linarith

/-- A point of a tube is not above the bases of the cones exactly between the tops. -/
theorem ribbonTube_le_top_iff (j : Fin 10) (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ribbonTube (positiveArcs.arc j) (s, z) 1 ≤ 24 - 1 / 16 ↔ s ∈ Icc (-23 / 16 : ℝ) (39 / 16) := by
  rcases lt_or_ge s 0 with h | h
  · rw [ribbonTube_before j h]
    simp only [mem_Icc]
    simp
    constructor <;> intro h'
    · exact ⟨by linarith, by linarith⟩
    · linarith [h'.1]
  rcases lt_or_ge 1 s with h1 | h1
  · rw [ribbonTube_after j h1]
    simp only [mem_Icc]
    simp
    constructor <;> intro h'
    · exact ⟨by linarith, by linarith⟩
    · linarith [h'.2]
  · have := ribbonTube_height_le j s (hz.trans (by norm_num : (1 : ℝ) ≤ 3 / 2))
    have hm : max 0 (max (-s) (s - 1)) ≤ 0 :=
      max_le le_rfl (max_le (by linarith) (by linarith))
    exact iff_of_true (by linarith) ⟨by linarith, by linarith⟩

/-- The tops of the strands are the heights of the bases of the cones. -/
theorem cutTubes_positiveArcs : positiveArcs.cutTubes = ⋃ j, ⋃ e ∈ ball (0 : ℂ) 1,
    (fun s => ribbonTube (positiveArcs.arc j) (s, Complex.I * e)) ''
      Icc (-23 / 16) (39 / 16) := by
  have key : ∀ j s (z : ℂ), ‖z‖ < 1 →
      (ribbonTube (positiveArcs.arc j) (s, z) 1 ≤ 24 - 1 / 16 ↔ s ∈ Icc (-23 / 16 : ℝ) (39 / 16)) :=
    fun j s z hz => ribbonTube_le_top_iff j s hz.le
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext x
  simp only [BlockArcs.cutTubes, mem_ofPred_eq, mem_iUnion, mem_ball_zero_iff, mem_image,
      exists_prop]
  constructor
  · rintro ⟨hx, j, ⟨s, z⟩, hz, rfl⟩
    refine ⟨j, -Complex.I * z, by simpa using hz, s, (key j s z hz).1 hx, ?_⟩
    rw [← mul_assoc, mul_neg, hI, neg_neg, one_mul]
  · rintro ⟨j, e, he, s, hs, rfl⟩
    have hz : ‖Complex.I * e‖ < 1 := by simpa using he
    exact ⟨(key j s _ hz).2 hs, j, (s, Complex.I * e), hz, rfl⟩

/-- **The last step to the block model.** One homeomorphism of space carries the node regions and
the lines along the tubes of the last waypoint to the cones and the lines of the cut tubes, with
one chart of the node spheres in finger coordinates, mirrored at downward fingers. -/
theorem exists_blockEnds : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∀ c ∈ Ioc (0 : ℝ) (1 / 10000), ∃ (Ω : E ≃ₜ E) (H : E → ℂ × ℝ),
      (∀ k x, nodeScale x = δ → Ω (endNode k x) =
        fingerPoint k (if fingerSign true k then H x else fingerMirror (H x))) ∧
      (∀ k, Ω '' (endNode k '' {x | nodeScale x < δ}) = modelCone k) ∧
      (∀ k, Ω '' (endNode k '' {x | nodeScale x = δ}) = modelConeBoundary k) ∧
      ∀ j e, ‖e‖ ≤ 1 → Ω '' (endLine c j e '' Icc δ (endLength - δ)) =
        (fun s => ribbonTube (positiveArcs.arc j) (s, Complex.I * e)) ''
          Icc (-23 / 16) (39 / 16) := by
  obtain ⟨δ₀, hδ₀, hF⟩ := exists_fingerEnd
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun δ hδ c hc => ?_⟩
  obtain ⟨F, hFnode, hFsph, hFline, hFfix⟩ := hF δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ c hc
  obtain ⟨S, hS, hS'⟩ := exists_ribbonWiden (c := c) ⟨hc.1, hc.2.trans (by norm_num)⟩
  have hFk : ∀ k, ∀ x ∉ endBox k, ((endPlace k).symm.trans (F.trans (endPlace k))) x = x := by
    intro k x hx
    obtain ⟨y, rfl⟩ := (endPlace k).surjective x
    obtain ⟨q, rfl⟩ := depthPoint.surjective y
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rw [hFfix q]
    by_contra h
    push Not at h
    exact hx ⟨_, ⟨q, h, rfl⟩, rfl⟩
  obtain ⟨G, hG, hG'⟩ := exists_homeomorph_of_disjoint_supports
    (fun k => (endPlace k).symm.trans (F.trans (endPlace k))) endBox disjoint_endBox hFk
  -- `G` is the finger's map at the points of a finger's box and at those it sends there
  have hGk : ∀ k y, endPlace k y ∈ endBox k ∨ endPlace k (F y) ∈ endBox k →
      G (endPlace k y) = endPlace k (F y) := by
    intro k y h
    have hin : endPlace k y ∈ endBox k := by
      rcases h with h | h
      · exact h
      · by_contra hy
        have := hFk k _ hy
        simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at this
        exact hy (this ▸ h)
    rw [hG k _ hin]
    simp
  have hbox : ∀ k (q : ℝ × ℂ), |q.1| < 13 → ‖q.2‖ < 1 / 10 →
      endPlace k (depthPoint q) ∈ endBox k := fun k q h1 h2 => ⟨_, ⟨q, ⟨h1, h2⟩, rfl⟩, rfl⟩
  have hclosed : ∀ q : ℝ × ℂ, q ∈ endCone ∨ q ∈ endConeRim →
      q.1 ≤ 15 / 16 ∧ ‖q.2 - endAxis‖ ≤ 9 / 400 + 2 / 125 * q.1 := by
    rintro q (h | h)
    exacts [⟨h.1.le, h.2.le⟩, ⟨h.1, h.2.1⟩]
  -- the node region and its sphere
  have hnode : ∀ k x, nodeScale x ≤ δ →
      S (G (endNode k x)) = endPlace k (F (endLinear x)) := by
    intro k x hx
    obtain ⟨q, hq⟩ := depthPoint.surjective (F (endLinear x))
    have hc' : q ∈ endCone ∨ q ∈ endConeRim := by
      rcases hx.lt_or_eq with h | h
      · exact .inl (by have := (hFnode x).1 h; rwa [← hq, Homeomorph.symm_apply_apply] at this)
      · exact .inr (by have := (hFsph x).1 h; rwa [← hq, Homeomorph.symm_apply_apply] at this)
    obtain ⟨h1, h2⟩ := hclosed q hc'
    have h3 := norm_le_norm_add_norm_sub' q.2 endAxis
    rw [norm_endAxis] at h3
    have h4 := norm_nonneg (q.2 - endAxis)
    rw [show endNode k x = endPlace k (endLinear x) from rfl, hGk k _ (.inr (by
      rw [← hq]
      exact hbox k q (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith))), ← hq, hS']
    rw [endPlace_apply, depthPoint_apply]
    simp [endCentre, endSide]
    linarith
  have himage : ∀ k (P : ℝ → Prop) (T : Set (ℝ × ℂ)), (∀ s, P s → s ≤ δ) →
      (∀ x, P (nodeScale x) ↔ depthPoint.symm (F (endLinear x)) ∈ T) →
      (G.trans S) '' (endNode k '' {x | P (nodeScale x)}) = endPlace k '' (depthPoint '' T) := by
    intro k P T hP hiff
    rw [image_image]
    simp only [Homeomorph.trans_apply]
    refine (image_congr (g := endPlace k ∘ F ∘ endLinear)
      fun x (hx : x ∈ {x | P (nodeScale x)}) => hnode k x (hP _ hx)).trans ?_
    rw [image_comp, image_comp]
    congr 1
    have hlin : Function.Surjective endLinear := fun y =>
      ⟨unshearPoint ((depthPoint.symm y).1 - 75 * shearHeight (depthPoint.symm y).2,
        (depthPoint.symm y).2), by rw [endLinear_unshearPoint]; simp⟩
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, (hiff x).1 hx, depthPoint.apply_symm_apply _⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, hz⟩ := F.surjective (depthPoint q)
      obtain ⟨x, rfl⟩ := hlin z
      exact ⟨_, ⟨x, (hiff x).2 (by rwa [hz, Homeomorph.symm_apply_apply]), rfl⟩, hz⟩
  refine ⟨G.trans S, fun x => endCoord (depthPoint.symm (F (endLinear x))),
    fun k x hx => ?_, fun k => ?_, fun k => ?_, fun j e he => ?_⟩
  · rw [Homeomorph.trans_apply, hnode k x hx.le, ← endPlace_depthPoint,
      Homeomorph.apply_symm_apply]
  · rw [himage k (· < δ) endCone (fun s h => h.le) hFnode, endPlace_endCone]
  · rw [himage k (· = δ) endConeRim (fun s h => h.le) hFsph, endPlace_endConeRim]
  -- the line along a tube: its two ends and its middle
  · have hδ' : δ ≤ 1 := hδ.2.trans (min_le_right _ _)
    have hboxLeg : ∀ k m (t : ℝ), t ∈ Icc δ 20 →
        G (endPlace k (legChart m (t, legRadius c m t e • e))) =
          endPlace k (F (legChart m (t, legRadius c m t e • e))) := by
      intro k m t ht
      by_cases h : endPlace k (legChart m (t, legRadius c m t e • e)) ∈ endBox k
      · exact hGk k _ (.inl h)
      have hfix := hFk k _ h
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at hfix
      rw [hfix]
      refine hG' _ fun i hi => ?_
      rcases eq_or_ne i k with rfl | hik
      · exact h hi
      · obtain ⟨h1, h2⟩ := abs_lt.1 (endBox_bounds hi).1
        have h3 := abs_legChart_fst m hc he (hδ.1.le.trans ht.1)
        obtain ⟨h3, h4⟩ := abs_le.1 h3
        rw [endPlace_apply] at h1 h2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt | hlt
        · have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hlt
          by_cases hk : fingerSign true k <;> simp [endCentre, endSide, hk,
              -Complex.real_smul] at h1 h2 <;> linarith
        · have : ((k : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
          by_cases hk : fingerSign true k <;> simp [endCentre, endSide, hk,
              -Complex.real_smul] at h1 h2 <;> linarith
    have h1 : G '' (endLine c j e '' Icc δ 20) = ribbonLine c j e '' Icc (15 / 16) 20 := by
      rw [image_image, image_congr (g := endPlace (arcEnd true j false).1 ∘
          fun t => F (legChart (upSlot (arcEnd true j false).1 (arcEnd true j false).2)
            (t, legRadius c _ t e • e))) fun t ht => by
        rw [endLine_false c j e ht.2, hboxLeg _ _ t ht]; rfl,
        image_comp, hFline _ e he, image_image]
      exact image_congr fun l hl => ribbonLine_false c j e hl.2
    have h3 : G '' (endLine c j e '' Icc (endLength - 20) (endLength - δ)) =
        ribbonLine c j e '' Icc (endLength - 20) (endLength - 15 / 16) := by
      rw [show Icc (endLength - 20) (endLength - δ) = (fun t => endLength - t) '' Icc δ 20 by
          rw [image_const_sub_Icc],
        show Icc (endLength - 20) (endLength - 15 / 16) =
            (fun t => endLength - t) '' Icc (15 / 16) 20 by rw [image_const_sub_Icc],
        image_image, image_image, image_image,
        image_congr (g := endPlace (arcEnd true j true).1 ∘
          fun t => F (legChart (upSlot (arcEnd true j true).1 (arcEnd true j true).2)
            (t, legRadius c _ t e • e))) fun t ht => by
        rw [endLine_true c j e ht.2, hboxLeg _ _ t ht]; rfl,
        image_comp, hFline _ e he, image_image]
      exact image_congr fun l hl => ribbonLine_true c j e hl.2
    have h2 : G '' (endLine c j e '' Icc 20 (endLength - 20)) =
        ribbonLine c j e '' Icc 20 (endLength - 20) := by
      rw [image_image]
      refine image_congr fun u hu => ?_
      rw [ribbonLine_middle c j e hu.1 hu.2]
      refine hG' _ fun k hk => ?_
      have h := (endBox_bounds hk).2
      have hz : ‖endFlare c (min u (endLength - u)) • (Complex.I * e)‖ ≤ 3 / 2 := by
        have hfl := endFlare_mem (c := c) ⟨hc.1, hc.2.trans (by norm_num)⟩ (min u (endLength - u))
        rw [norm_smul, Real.norm_of_nonneg hfl.1.le, norm_mul, Complex.norm_I, one_mul]
        nlinarith [norm_nonneg e, hfl.2]
      have hle := ribbonTube_height_le j (u / 75 - 29 / 20) hz
      have hu2 := hu.2
      simp only [endLength] at hu2
      have : max 0 (max (-(u / 75 - 29 / 20)) (u / 75 - 29 / 20 - 1)) ≤ 119 / 100 :=
        max_le (by norm_num) (max_le (by linarith [hu.1]) (by linarith))
      simp only [ribbonLine] at h
      linarith
    have hU : (20 : ℝ) ≤ endLength - 20 := by norm_num [endLength]
    rw [← Icc_union_Icc_eq_Icc (show δ ≤ 20 by linarith)
        (show (20 : ℝ) ≤ endLength - δ by linarith),
      ← Icc_union_Icc_eq_Icc hU (show endLength - 20 ≤ endLength - δ by linarith),
      show ⇑(G.trans S) = S ∘ G from rfl]
    simp only [image_union, image_comp]
    rw [h1, h2,
      h3, ← image_union, ← image_union, ← image_union, ← image_union,
      Icc_union_Icc_eq_Icc hU (by linarith),
      Icc_union_Icc_eq_Icc (by norm_num) (show (20 : ℝ) ≤ endLength - 15 / 16 by linarith),
      show Icc (-23 / 16 : ℝ) (39 / 16) =
        (fun u => u / 75 - 29 / 20) '' Icc (15 / 16) (endLength - 15 / 16) from ?_,
      image_image, image_image]
    · exact image_congr fun u _ => hS j e u he
    · rw [show (fun u : ℝ => u / 75 - 29 / 20) = (fun u => u - 29 / 20) ∘ fun u => u * 75⁻¹ from
          funext fun u => by simp [div_eq_mul_inv],
        image_comp, image_mul_right_Icc' _ _ (show (0 : ℝ) < 75⁻¹ by norm_num), image_sub_const_Icc]
      norm_num [endLength]

/-- The first part of a line along a tube stays in the column of its finger. -/
private theorem abs_endLine_fst (j : Fin 10) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) {e : ℂ}
    (he : ‖e‖ ≤ 1) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 20) :
    |endLine c j e t 0 - 16 * ((arcEnd true j false).1 : ℕ)| ≤ 1 ∧
      |endLine c j e (endLength - t) 0 - 16 * ((arcEnd true j true).1 : ℕ)| ≤ 1 := by
  rw [endLine_false c j e ht, endLine_true c j e ht, endPlace_apply, endPlace_apply]
  refine ⟨?_, ?_⟩
  · have h := abs_legChart_fst (upSlot (arcEnd true j false).1 (arcEnd true j false).2) hc he h0
    by_cases hk : fingerSign true (arcEnd true j false).1 <;>
      simp [endCentre, endSide, hk, -Complex.real_smul] <;> exact h
  · have h := abs_legChart_fst (upSlot (arcEnd true j true).1 (arcEnd true j true).2) hc he h0
    by_cases hk : fingerSign true (arcEnd true j true).1 <;>
      simp [endCentre, endSide, hk, -Complex.real_smul] <;> exact h

/-- The lines along the tubes of the last waypoint are injective. -/
private theorem injOn_endLine_single (j : Fin 10) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 10000))
    {e : ℂ} (he : ‖e‖ ≤ 1) : InjOn (endLine c j e) (Icc 0 endLength) := by
  have hU : endLength = 585 / 2 := rfl
  have hk : ((arcEnd true j false).1 : ℕ) ≠ ((arcEnd true j true).1 : ℕ) := by
    clear * -; revert j; decide
  have hz : ‖c • (Complex.I * e)‖ ≤ 3 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc.1.le, norm_mul, Complex.norm_I, one_mul]
    nlinarith [norm_nonneg e, hc.2]
  have hrib : ∀ u, 5 / 2 ≤ u → u ≤ endLength - 5 / 2 → endLine c j e u =
      ribbonTube (positiveArcs.arc j) (u / 75 - 29 / 20, (2 * c) • (Complex.I * e)) := by
    intro u h h'
    have hr : endRadius c j u e • e = c • e := by
      rw [endRadius]
      split_ifs
      · exact legRadius_of_upright _ (by linarith) e
      · exact legRadius_of_upright _ (by linarith) e
    rw [endLine, hr, endTube_middle j h h']
    congr 2
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  -- the first part is in the box, the middle below it
  have hlow : ∀ t, 0 ≤ t → t ≤ 5 / 2 →
      24 - 1 / 20 - 13 / 75 < endLine c j e t 1 ∧
        24 - 1 / 20 - 13 / 75 < endLine c j e (endLength - t) 1 := by
    intro t h0 h1
    rw [endLine_false c j e (by linarith), endLine_true c j e (by linarith), endPlace_apply,
      endPlace_apply]
    refine ⟨?_, ?_⟩
    · have h := level_legLine_lt (m := upSlot (arcEnd true j false).1 (arcEnd true j false).2)
        hc he ⟨h0, h1⟩
      simp [depthPoint, endCentre, endSide, -Complex.real_smul] at h ⊢
      linarith
    · have h := level_legLine_lt (m := upSlot (arcEnd true j true).1 (arcEnd true j true).2)
        hc he ⟨h0, h1⟩
      simp [depthPoint, endCentre, endSide, -Complex.real_smul] at h ⊢
      linarith
  have hmid : ∀ u, 20 < u → u < endLength - 20 →
      endLine c j e u 1 ≤ 24 - 1 / 20 - 13 / 75 := by
    intro u h h'
    rw [hrib u (by linarith) (by linarith)]
    have hz2 : ‖(2 * c) • (Complex.I * e)‖ ≤ 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hc.1]), norm_mul, Complex.norm_I, one_mul]
      nlinarith [norm_nonneg e, hc.2]
    have hle := ribbonTube_height_le j (u / 75 - 29 / 20) hz2
    rw [hU] at h'
    have : max 0 (max (-(u / 75 - 29 / 20)) (u / 75 - 29 / 20 - 1)) ≤ 119 / 100 :=
      max_le (by norm_num) (max_le (by linarith) (by linarith))
    linarith
  intro a ha b hb hab
  wlog h : a ≤ b generalizing a b
  · exact (this hb ha hab.symm (le_of_not_ge h)).symm
  by_cases hb' : b ≤ 20
  · have h1 := endLine_false c j e (t := a) (h.trans hb')
    rw [hab, endLine_false c j e hb'] at h1
    exact injOn_legLine hc he ⟨ha.1, h.trans hb'⟩ ⟨hb.1, hb'⟩
      ((endPlace _).injective h1).symm
  push Not at hb'
  by_cases ha' : endLength - 20 ≤ a
  · have h1 := endLine_true c j e (t := endLength - a) (by linarith)
    have h2 := endLine_true c j e (t := endLength - b) (by linarith)
    rw [sub_sub_cancel] at h1 h2
    have := injOn_legLine hc he (m := upSlot (arcEnd true j true).1 (arcEnd true j true).2)
      (show endLength - a ∈ Icc (0 : ℝ) 20 from ⟨by linarith [ha.2], by linarith⟩)
      (show endLength - b ∈ Icc (0 : ℝ) 20 from ⟨by linarith [hb.2], by linarith⟩)
      ((endPlace _).injective (h1.symm.trans (hab.trans h2)))
    linarith
  push Not at ha'
  by_cases hmm : 5 / 2 ≤ a ∧ b ≤ endLength - 5 / 2
  · rw [hrib a hmm.1 (by linarith), hrib b (by linarith) hmm.2] at hab
    have := (positiveArcs.ribbonTube_inj j j _ _ ?_ ?_ hab).2
    · simp only [Prod.mk.injEq] at this
      linarith [this.1]
    all_goals
      simp only [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 * c by linarith [hc.1]), norm_mul,
        Complex.norm_I, one_mul]
      nlinarith [norm_nonneg e, hc.2]
  exfalso
  rw [not_and_or, not_le, not_le] at hmm
  by_cases ha20 : a ≤ 20
  · by_cases hb20 : endLength - 20 ≤ b
    · -- two columns
      have h1 := (abs_endLine_fst j hc he ha.1 ha20).1
      have h2 := (abs_endLine_fst j hc he (t := endLength - b) (by linarith [hb.2]) (by linarith)).2
      rw [sub_sub_cancel, ← hab] at h2
      obtain ⟨a1, a2⟩ := abs_le.1 h1
      obtain ⟨b1, b2⟩ := abs_le.1 h2
      rcases Nat.lt_or_gt_of_ne hk with hlt | hlt
      · have : (((arcEnd true j false).1 : ℕ) : ℝ) + 1 ≤ ((arcEnd true j true).1 : ℕ) := by
          exact_mod_cast hlt
        linarith
      · have : (((arcEnd true j true).1 : ℕ) : ℝ) + 1 ≤ ((arcEnd true j false).1 : ℕ) := by
          exact_mod_cast hlt
        linarith
    · push Not at hb20
      rcases hmm with hmm | hmm
      · have := (hlow a ha.1 hmm.le).1
        rw [hab] at this
        linarith [hmid b hb' hb20]
      · linarith
  · push Not at ha20
    rcases hmm with hmm | hmm
    · linarith
    · have := (hlow (endLength - b) (by linarith [hb.2]) (by linarith)).2
      rw [sub_sub_cancel, ← hab] at this
      linarith [hmid a ha20 ha']

/-- The ends of a line along a tube are on the node spheres. -/
theorem endLine_endpoint (j : Fin 10) {c δ : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) {e : ℂ}
    (he : ‖e‖ ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4) :
    endLine c j e δ ∈ endNode (arcEnd true j false).1 '' {x | nodeScale x = δ} ∧
      endLine c j e (endLength - δ) ∈ endNode (arcEnd true j true).1 '' {x | nodeScale x = δ} := by
  have hv : ∀ m, ‖legRadius c m δ e • e‖ ≤ δ := fun m => by
    refine (norm_legRadius_smul hc he hδ).2.trans ?_
    rw [min_eq_left (by linarith)]
    nlinarith [hc.1, hc.2]
  rw [endLine_false c j e (by linarith), endLine_true c j e (by linarith), legChart_of_le _ hδ',
    legChart_of_le _ hδ']
  exact ⟨⟨_, nodeScale_leg _ (hv _), rfl⟩, ⟨_, nodeScale_leg _ (hv _), rfl⟩⟩

/-- The lines along the tubes are disjoint and meet the node regions only at their ends. -/
theorem exists_separated_endLines : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∀ c ∈ Ioc (0 : ℝ) (1 / 10000),
      (∀ j j' e e', ‖e‖ ≤ 1 → ‖e'‖ ≤ 1 → ∀ u ∈ Icc δ (endLength - δ),
        ∀ u' ∈ Icc δ (endLength - δ), endLine c j e u = endLine c j' e' u' →
          j = j' ∧ e = e' ∧ u = u') ∧
      ∀ j k e, ‖e‖ ≤ 1 → ∀ u ∈ Ioo δ (endLength - δ),
        endLine c j e u ∉ endNode k '' {x | nodeScale x ≤ δ} := by
  obtain ⟨δ₀, hδ₀, hΩ⟩ := exists_blockEnds
  refine ⟨min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), fun δ hδ c hc => ?_⟩
  obtain ⟨Ω, H, -, hnode, hsph, hline⟩ := hΩ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ c hc
  have hδ4 : δ ≤ 1 / 4 := hδ.2.trans (min_le_right _ _)
  have hU : endLength = 585 / 2 := rfl
  have hval : ∀ j e, ‖e‖ ≤ 1 → ∀ u ∈ Icc δ (endLength - δ), ∃ s ∈ Icc (-23 / 16 : ℝ) (39 / 16),
      ribbonTube (positiveArcs.arc j) (s, Complex.I * e) = Ω (endLine c j e u) :=
          fun j e he u hu => by
    have := (hline j e he).subset (mem_image_of_mem Ω (mem_image_of_mem (endLine c j e) hu))
    exact this
  have hin : ∀ e : ℂ, ‖e‖ ≤ 1 → ‖Complex.I * e‖ ≤ 3 / 2 := fun e he => by
    rw [norm_mul, Complex.norm_I, one_mul]; linarith
  have hinj : ∀ j j' e e', ‖e‖ ≤ 1 → ‖e'‖ ≤ 1 → ∀ u ∈ Icc δ (endLength - δ),
      ∀ u' ∈ Icc δ (endLength - δ), endLine c j e u = endLine c j' e' u' →
        j = j' ∧ e = e' ∧ u = u' := by
    intro j j' e e' he he' u hu u' hu' hee
    obtain ⟨s, -, hs⟩ := hval j e he u hu
    obtain ⟨s', -, hs'⟩ := hval j' e' he' u' hu'
    rw [← hee] at hs'
    obtain ⟨rfl, hp⟩ := positiveArcs.ribbonTube_inj j j' (s, _) (s', _) (hin e he) (hin e' he')
      (hs.trans hs'.symm)
    obtain rfl : e = e' := mul_left_cancel₀ Complex.I_ne_zero (congrArg Prod.snd hp)
    exact ⟨rfl, rfl, injOn_endLine_single j hc he ⟨hδ.1.le.trans hu.1, by linarith [hu.2, hδ.1]⟩
      ⟨hδ.1.le.trans hu'.1, by linarith [hu'.2, hδ.1]⟩ hee⟩
  refine ⟨hinj, fun j k e he u hu hmem => ?_⟩
  -- a point of a closed node region goes to the height of the bases of the cones or above
  have hhigh : ∀ k y, y ∈ endNode k '' {x | nodeScale x ≤ δ} → 24 - 1 / 16 ≤ Ω y 1 := by
    rintro k _ ⟨x, hx, rfl⟩
    have hy : Ω (endNode k x) ∈ fingerPoint k '' {z | -1 ≤ z.2} := by
      rcases (show nodeScale x ≤ δ from hx).lt_or_eq with h | h
      · have := (hnode k).subset (mem_image_of_mem Ω (mem_image_of_mem _ h))
        refine image_mono ?_ this
        intro z hz
        have := hz.2
        simp only [sideSign, cond_false] at this
        show -1 ≤ z.2
        linarith
      · have := (hsph k).subset (mem_image_of_mem Ω (mem_image_of_mem _ h))
        refine image_mono ?_ this
        intro z hz
        have := hz.2.1
        simp only [sideSign, cond_false] at this
        show -1 ≤ z.2
        linarith
    obtain ⟨z, hz, hzy⟩ := hy
    rw [← hzy]
    simp [fingerPoint]
    linarith [show -1 ≤ z.2 from hz]
  have hend : ∀ w ∈ Icc δ (endLength - δ), 24 - 1 / 16 ≤ Ω (endLine c j e w) 1 →
      Ω (endLine c j e w) = ribbonTube (positiveArcs.arc j) (-23 / 16, Complex.I * e) ∨
        Ω (endLine c j e w) = ribbonTube (positiveArcs.arc j) (39 / 16, Complex.I * e) := by
    intro w hw h
    obtain ⟨s, hs, e1⟩ := hval j e he w hw
    rw [← e1] at h ⊢
    rcases lt_or_ge s 0 with h' | h'
    · rw [ribbonTube_before j h'] at h
      simp at h
      exact .inl (by rw [show s = -23 / 16 by linarith [hs.1]])
    rcases lt_or_ge 1 s with h1 | h1
    · rw [ribbonTube_after j h1] at h
      simp at h
      exact .inr (by rw [show s = 39 / 16 by linarith [hs.2]])
    · have hle := ribbonTube_height_le j s (hin e he)
      have : max 0 (max (-s) (s - 1)) ≤ 0 := max_le le_rfl (max_le (by linarith) (by linarith))
      exfalso
      linarith
  have hu' : u ∈ Icc δ (endLength - δ) := ⟨hu.1.le, hu.2.le⟩
  have hlo : δ ∈ Icc δ (endLength - δ) := ⟨le_rfl, by linarith⟩
  have hhi : endLength - δ ∈ Icc δ (endLength - δ) := ⟨by linarith, le_rfl⟩
  obtain ⟨p0, p1⟩ := endLine_endpoint j hc he hδ.1.le hδ4
  have e0 := hend δ hlo (hhigh _ _ (image_mono (fun x (hx : nodeScale x = δ) => hx.le) p0))
  have e1 := hend _ hhi (hhigh _ _ (image_mono (fun x (hx : nodeScale x = δ) => hx.le) p1))
  have e2 := hend u hu' (hhigh k _ hmem)
  have d01 : ¬ Ω (endLine c j e δ) = Ω (endLine c j e (endLength - δ)) := fun h => by
    linarith [(hinj j j e e he he δ hlo _ hhi (Ω.injective h)).2.2]
  have hne : ∀ w ∈ Icc δ (endLength - δ), w ≠ u → Ω (endLine c j e u) ≠ Ω (endLine c j e w) :=
    fun w hw hwu h => hwu (hinj j j e e he he u hu' w hw (Ω.injective h)).2.2.symm
  rcases e2 with e2 | e2 <;> rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;>
    first
      | exact d01 (e0.trans e1.symm)
      | exact hne δ hlo hu.1.ne (e2.trans e0.symm)
      | exact hne _ hhi hu.2.ne' (e2.trans e1.symm)

end Canon.CraneYetter

end
