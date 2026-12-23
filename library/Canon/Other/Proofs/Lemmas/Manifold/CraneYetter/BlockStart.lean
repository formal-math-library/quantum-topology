import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStereoChord
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockWaypoint

/-!
# The first stage and the first waypoint

The first stage is the stereographic picture of the node charts and of the tube charts of the
boundary of a 4-simplex, in parameters that are the exact ones near both ends of every tube. The
first waypoint has the derivatives of its node charts as frames, and follows the two edges of the
triangle of every chord off the centroid and the segment of every chord at it.

## Main definitions

* `Canon.CraneYetter.startTime`, `startRadius`: the parameters along and across a tube;
* `Canon.CraneYetter.startStage`: the first stage;
* `Canon.CraneYetter.nodeJet`: the derivative of a node chart in the picture;
* `Canon.CraneYetter.firstWaypoint`: the first waypoint.

## Main results

* `Canon.CraneYetter.hasFDerivAt_stereoMap`, `hasFDerivAt_stereoMap_nodePoint`;
* `Canon.CraneYetter.strictMonoOn_startTime`, `startTime_rev`, `startTime_close`.
-/

open Set Filter Finset Real
open scoped Topology ContDiff

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### The parameters -/

/-- The scale of the node charts in the first stage. -/
def startScale : ℝ := 1 / 100

/-- The exact time along a chord near an end of a tube. -/
def germTime (x : ℝ) : ℝ := 8 * startScale * x / (1 + 10 * startScale * x)

/-- The exact radius near an end of a tube. -/
def germRadius (x : ℝ) : ℝ := 20 * startScale / (1 + 10 * startScale * x)

/-- The share of the far end. -/
def farShare (x : ℝ) : ℝ := smoothTransition ((x - 1) / 14)

/-- The time along the chord of a tube. -/
def startTime (x : ℝ) : ℝ := germTime x + farShare x * (1 - germTime x - germTime (16 - x))

/-- The radius across a tube. -/
def startRadius (x : ℝ) : ℝ := (1 - farShare x) * germRadius x + farShare x * germRadius (16 - x)

theorem endDen_pos {x : ℝ} (hx : -1 ≤ x) : 0 < 1 + 10 * startScale * x := by
  norm_num [startScale]; linarith

theorem farShare_mem (x : ℝ) : farShare x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem farShare_of_le {x : ℝ} (h : x ≤ 1) : farShare x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem farShare_rev (x : ℝ) : farShare (16 - x) = 1 - farShare x := by
  rw [farShare, farShare, show (16 - x - 1) / 14 = 1 - (x - 1) / 14 by ring,
    smoothTransition_one_sub]

/-- The far end is the mirror of the near one. -/
theorem startTime_rev (x : ℝ) : startTime (16 - x) = 1 - startTime x := by
  rw [startTime, startTime, farShare_rev, sub_sub_cancel]
  ring

theorem startTime_half : startTime 8 = 1 / 2 := by
  have := startTime_rev 8
  norm_num at this
  linarith

theorem startRadius_rev (x : ℝ) : startRadius (16 - x) = startRadius x := by
  rw [startRadius, startRadius, farShare_rev, sub_sub_cancel]
  ring_nf

/-- Near the ends the parameters are the exact ones. -/
theorem startTime_close {x : ℝ} (hx : x ≤ 1) :
    startTime x = germTime x ∧ startTime (16 - x) = 1 - germTime x ∧
      startRadius x = germRadius x ∧ startRadius (16 - x) = germRadius x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [startTime, farShare_of_le hx]; ring
  · rw [startTime_rev, startTime, farShare_of_le hx]; ring
  · rw [startRadius, farShare_of_le hx]; ring
  · rw [startRadius_rev, startRadius, farShare_of_le hx]; ring

theorem germRadius_mem {x : ℝ} (hx : -1 ≤ x) : 0 < germRadius x ∧ germRadius x ≤ 1 / 4 := by
  have h := endDen_pos hx
  refine ⟨div_pos (by norm_num [startScale]) h, (div_le_iff₀ h).2 ?_⟩
  norm_num [startScale]
  linarith

theorem startRadius_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 17) :
    0 < startRadius x ∧ startRadius x ≤ 1 / 4 := by
  obtain ⟨a1, a2⟩ := germRadius_mem hx.1
  obtain ⟨b1, b2⟩ := germRadius_mem (x := 16 - x) (by linarith [hx.2])
  obtain ⟨h0, h1⟩ := farShare_mem x
  refine ⟨?_, ?_⟩ <;> rw [startRadius]
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; linarith
    · linarith [mul_pos h b1, mul_nonneg (sub_nonneg.2 h1) a1.le]
  · nlinarith [mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left b2 h0]

theorem contDiffAt_germTime {x : ℝ} (hx : -1 ≤ x) : ContDiffAt ℝ ∞ germTime x :=
  (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.add
    (contDiffAt_const.mul contDiffAt_id)) (endDen_pos hx).ne'

theorem contDiffAt_germRadius {x : ℝ} (hx : -1 ≤ x) : ContDiffAt ℝ ∞ germRadius x :=
  contDiffAt_const.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
    (endDen_pos hx).ne'

theorem contDiff_farShare : ContDiff ℝ ∞ farShare :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem contDiffAt_startTime {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 17) : ContDiffAt ℝ ∞ startTime x := by
  have h : ContDiffAt ℝ ∞ (fun y => germTime (16 - y)) x :=
    (contDiffAt_germTime (x := 16 - x) (by linarith [hx.2])).comp x (by fun_prop)
  exact (contDiffAt_germTime hx.1).add (contDiff_farShare.contDiffAt.mul
    ((contDiffAt_const.sub (contDiffAt_germTime hx.1)).sub h))

theorem contDiffAt_startRadius {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 17) :
    ContDiffAt ℝ ∞ startRadius x := by
  have h : ContDiffAt ℝ ∞ (fun y => germRadius (16 - y)) x :=
    (contDiffAt_germRadius (x := 16 - x) (by linarith [hx.2])).comp x (by fun_prop)
  exact ((contDiffAt_const.sub contDiff_farShare.contDiffAt).mul (contDiffAt_germRadius hx.1)).add
    (contDiff_farShare.contDiffAt.mul h)

/-- The time rises along a tube. -/
theorem deriv_startTime_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) : 0 < deriv startTime x := by
  have hd : ∀ {y : ℝ}, -1 ≤ y →
      HasDerivAt germTime (8 * startScale / (1 + 10 * startScale * y) ^ 2) y := fun {y} hy => by
    refine ((((hasDerivAt_id' y).const_mul (8 * startScale)).fun_div
      (((hasDerivAt_id' y).const_mul (10 * startScale)).const_add 1)
      (endDen_pos hy).ne')).congr_deriv ?_
    ring
  have h1 := hd (show -1 ≤ x by linarith [hx.1])
  have h2 := (hd (show -1 ≤ 16 - x by linarith [hx.2])).comp x
    ((hasDerivAt_id' x).const_sub (16 : ℝ))
  have hF := (contDiff_farShare.differentiable (by simp) x).hasDerivAt
  have h := h1.fun_add (hF.fun_mul ((h1.const_sub 1).fun_sub h2))
  rw [show deriv startTime x = _ from h.deriv]
  set p := 8 * startScale / (1 + 10 * startScale * x) ^ 2
  set q := 8 * startScale / (1 + 10 * startScale * (16 - x)) ^ 2
  have hp : 0 < p := div_pos (by norm_num [startScale])
    (pow_pos (endDen_pos (by linarith [hx.1])) 2)
  have hq : 0 < q := div_pos (by norm_num [startScale])
    (pow_pos (endDen_pos (by linarith [hx.2])) 2)
  have hm : 0 ≤ deriv farShare x :=
    Monotone.deriv_nonneg fun y z hyz => smoothTransition.monotone (by linarith)
  have hgap : 0 < 1 - germTime x - germTime (16 - x) := by
    have hle : ∀ {y : ℝ}, 0 ≤ y → y ≤ 16 → germTime y < 1 / 2 := fun {y} h0 h16 => by
      rw [germTime, div_lt_iff₀ (endDen_pos (by linarith))]
      norm_num [startScale]
      linarith
    linarith [hle hx.1 hx.2, hle (show 0 ≤ 16 - x by linarith [hx.2]) (by linarith [hx.1])]
  obtain ⟨h0, h1'⟩ := farShare_mem x
  simp only [Function.comp_apply]
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; nlinarith
  · nlinarith [mul_pos h hq, mul_nonneg (sub_nonneg.2 h1') hp.le, mul_nonneg hm hgap.le]

theorem strictMonoOn_startTime : StrictMonoOn startTime (Icc 0 16) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 16) (fun x hx => (contDiffAt_startTime
    (Icc_subset_Icc (by norm_num) (by norm_num) hx)).continuousAt.continuousWithinAt)
    fun x hx => deriv_startTime_pos (interior_subset hx)

theorem startTime_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    startTime x ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ (1 - 2 * startTime x) * (8 - x) := by
  have h0 : startTime 0 = 0 := by rw [(startTime_close zero_le_one).1, germTime]; simp
  have h1 : startTime 16 = 1 := by
    have := startTime_rev 0
    rwa [sub_zero, h0, sub_zero] at this
  have hm := strictMonoOn_startTime.monotoneOn
  refine ⟨⟨h0 ▸ hm (left_mem_Icc.2 (by norm_num)) hx hx.1,
    h1 ▸ hm hx (right_mem_Icc.2 (by norm_num)) hx.2⟩, ?_⟩
  rcases le_total x 8 with h | h
  · have := hm hx ⟨by norm_num, by norm_num⟩ h
    rw [startTime_half] at this
    exact mul_nonneg (by linarith) (by linarith)
  · have := hm (⟨by norm_num, by norm_num⟩ : (8 : ℝ) ∈ Icc (0 : ℝ) 16) hx h
    rw [startTime_half] at this
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-! ### Derivatives of the picture -/

variable (B : AffineBasis (Fin 4) ℝ E)

/-- The derivative of the picture. -/
theorem hasFDerivAt_stereoMap {z : Fin 5 → ℝ} (hd : 0 < stereoDepth z) :
    ∃ D : (Fin 5 → ℝ) →L[ℝ] E, HasFDerivAt (stereoMap B) D z ∧ ∀ h, D h =
      (stereoDepth z)⁻¹ • stereoLinear B h -
        ((20 * ∑ u, z u * h u / √(20 * ∑ u, z u ^ 2) - 5 * h 0) / stereoDepth z ^ 2) •
          stereoLinear B z := by
  have hne : 20 * ∑ u, z u ^ 2 ≠ 0 := fun h0 => by
    have h := hd
    rw [stereoDepth, h0, Real.sqrt_zero] at h
    have := (sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg (z u)).1
      (by linarith) 0 (Finset.mem_univ 0)
    nlinarith
  have hu : ∀ u, HasFDerivAt (fun w : Fin 5 → ℝ => w u)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) u) z := fun u => hasFDerivAt_apply u z
  have hS := (HasFDerivAt.fun_sum (u := (univ : Finset (Fin 5))) fun u _ =>
    (hu u).fun_mul (hu u)).const_mul (20 : ℝ)
  have hD := (hS.sqrt (by simpa only [← sq] using hne)).fun_sub ((hu 0).const_mul (5 : ℝ))
  have hL := (LinearMap.toContinuousLinearMap (stereoLinear B)).hasFDerivAt (x := z)
  have hd' : √(20 * ∑ u, z u * z u) - 5 * z 0 ≠ 0 := by
    simp only [← sq]; exact hd.ne'
  have h := ((((hasFDerivAt_inv hd').comp z hD)).smul hL).const_add (stereoNode B 0)
  refine ⟨_, h.congr_of_eventuallyEq (.of_forall fun w => ?_), fun v => ?_⟩
  · simp [stereoMap, stereoDepth, sq]
  · simp only [← sq, Function.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, sub_apply,
      _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.toSpanSingleton_apply, LinearMap.coe_toContinuousLinearMap', stereoDepth,
      ← sum_div, ← two_mul, ← mul_sum]
    module

/-- The change of a node chart from its centre. -/
def nodeShift (f : Fin 5) : E →ₗ[ℝ] Fin 5 → ℝ where
  toFun x := f.insertNth 0 (nodeCoord x)
  map_add' h h' := funext fun u => by
    rcases Fin.eq_self_or_eq_succAbove f u with rfl | ⟨m, rfl⟩
    · simp
    · simp only [Pi.add_apply, Fin.insertNth_apply_succAbove]
      fin_cases m <;> simp [nodeCoord] <;> ring
  map_smul' c h := funext fun u => by
    rcases Fin.eq_self_or_eq_succAbove f u with rfl | ⟨m, rfl⟩
    · simp
    · simp only [Pi.smul_apply, Fin.insertNth_apply_succAbove, RingHom.id_apply]
      fin_cases m <;> simp [nodeCoord] <;> ring

/-- The derivative of a node chart in the picture. -/
def nodeJet (f : Fin 5) : E →ₗ[ℝ] E :=
  if f = 0 then (1 / 2 : ℝ) • (stereoLinear B ∘ₗ nodeShift f)
  else (4 / 3 : ℝ) • (stereoLinear B ∘ₗ nodeShift f + (5 : ℝ) •
    ((LinearMap.proj 0).comp (nodeShift f)).smulRight (stereoNode B f - stereoNode B 0))

theorem nodePoint_eq_add_nodeShift (f : Fin 5) (x : E) :
    (fun u => nodePoint f x u - 1 / 5) =
      (1 / 20 : ℝ) • centreDir f + nodeShift f x := funext fun u => by
  rcases Fin.eq_self_or_eq_succAbove f u with rfl | ⟨m, rfl⟩
  · simp [nodePoint_self, nodeShift, centreDir]
    norm_num
  · simp [nodePoint_succAbove, nodeShift, centreDir, Fin.succAbove_ne]
    ring

/-- The picture of a node chart has the node jet as derivative at the centre. -/
theorem hasFDerivAt_stereoMap_nodePoint (f : Fin 5) :
    HasFDerivAt (fun x => stereoMap B fun u => nodePoint f x u - 1 / 5)
      (LinearMap.toContinuousLinearMap (nodeJet B f)) 0 := by
  have hA : HasFDerivAt (fun x => (fun u => nodePoint f x u - 1 / 5 : Fin 5 → ℝ))
      (LinearMap.toContinuousLinearMap (nodeShift f)) 0 := by
    rw [funext (nodePoint_eq_add_nodeShift f)]
    exact (LinearMap.toContinuousLinearMap (nodeShift f)).hasFDerivAt.const_add _
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_stereoMap B (z := fun u => nodePoint f 0 u - 1 / 5)
    (stereoDepth_nodePoint_pos f (x := 0) (by simp))
  refine (hD.comp 0 hA).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', hDv]
  have hz : (fun u => nodePoint f 0 u - 1 / 5) = (1 / 20 : ℝ) • centreDir f := by
    rw [nodePoint_eq_add_nodeShift, map_zero, add_zero]
  have hdot : ∑ u, (nodePoint f 0 u - 1 / 5) * nodeShift f h u = 0 := by
    simp only [congrFun hz, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succAbove _ f]
    simp [nodeShift, centreDir, Fin.succAbove_ne, ← mul_sum, sum_nodeCoord]
  have hdep : stereoDepth (fun u => nodePoint f 0 u - 1 / 5) = if f = 0 then 2 else 3 / 4 := by
    rw [hz, stereoDepth_smul (by norm_num), stereoDepth, sum_sq_centreDir,
      Real.sqrt_mul_self (by norm_num)]
    by_cases h0 : f = 0
    · simp [h0, centreDir]; norm_num
    · simp [h0, centreDir, Ne.symm h0]; norm_num
  rw [← sum_div, hdot, zero_div, mul_zero, hdep, hz, map_smul, stereoLinear_centreDir, nodeJet]
  by_cases h0 : f = 0
  · simp only [h0, ↓reduceIte, LinearMap.smul_apply, LinearMap.comp_apply, sub_self, smul_zero]
    module
  · simp only [if_neg h0, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply]
    module

/-! ### The first stage -/

/-- The facet of the node at an end of a tube. -/
def startFace (j : Fin 10) (e : Bool) : Fin 5 := fingerFace true (arcEnd true j e).1

theorem startFace_spec (j : Fin 10) :
    startFace j false ≠ startFace j true ∧ Function.Injective (arcTriangle j) := by
  unfold startFace; revert j; decide

theorem startFace_notMem (j : Fin 10) (e : Bool) :
    startFace j e ∉ Set.range (arcTriangle j) := fun ⟨i, hi⟩ =>
  fingerFace_arcEnd true j e i hi.symm

/-- The direction of a point of a tube of the first stage. -/
def startDir (j : Fin 10) (p : E) : Fin 5 → ℝ :=
  chordDir (startFace j false) (startFace j true) (arcTriangle j)
    (startTime (p 0), startRadius (p 0) • tubeAcross p)

theorem stereoDepth_startDir_pos (j : Fin 10) {p : E} (hp : p ∈ tubeDomain) :
    0 < stereoDepth (startDir j p) := by
  refine stereoDepth_chordDir_pos (startFace_spec j).1 (startFace_notMem j false)
    (startFace_notMem j true) (startFace_spec j).2 _ ?_
  have hx := abs_lt.1 hp.1
  obtain ⟨h0, h1⟩ := startRadius_mem (x := p 0) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [norm_smul, Real.norm_of_nonneg h0.le]
  nlinarith [hp.2, norm_nonneg (tubeAcross p)]

theorem contDiffAt_startDir (j : Fin 10) {p : E} (hp : p 0 ∈ Icc (-1 : ℝ) 17) :
    ContDiffAt ℝ ∞ (startDir j) p := by
  have h0 : ContDiff ℝ ∞ fun p : E => p 0 := by fun_prop
  have hw : ContDiff ℝ ∞ tubeAcross := by
    have : tubeAcross = fun p : E => (p 1 : ℝ) • (1 : ℂ) + (p 2 : ℝ) • Complex.I :=
      funext fun p => by simp [tubeAcross, Complex.ext_iff]
    rw [this]; fun_prop
  have hA : ∀ a b q, ContDiff ℝ ∞ (chordDir a b q) := fun a b q => by
    have e : chordDir a b q = fun p => centreDir a + chordDeriv a b q p := funext fun p =>
      funext fun u => by
        simp only [chordDir, chordDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, Pi.add_apply]
        ring
    rw [e]
    exact contDiff_const.add (chordDeriv a b q).contDiff
  have hs : ContDiffAt ℝ ∞ (fun p : E => startTime (p 0)) p :=
    (contDiffAt_startTime hp).comp p (f := fun p : E => p 0) h0.contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun p : E => startRadius (p 0)) p :=
    (contDiffAt_startRadius hp).comp p (f := fun p : E => p 0) h0.contDiffAt
  exact ContDiffAt.comp (g := chordDir _ _ _) p (hA _ _ _).contDiffAt
    (hs.prodMk (hr.smul hw.contDiffAt))

theorem tubePoint_sub_fifth {a b : Fin 5} {q : Fin 3 → Fin 5} (hq : Function.Injective q)
    {p : ℝ × ℂ} (hd : 0 < stereoDepth (chordDir a b q p)) :
    stereoMap baseNodes (fun u => tubePoint a b q p u - 1 / 5) =
      stereoMap baseNodes (chordDir a b q p) := by
  obtain ⟨hlt, -, he⟩ := exists_boundary_smul (z := chordDir a b q p) (sum_chordDir hq p)
    (fun h => by simp [h, stereoDepth] at hd)
  rw [show (fun u => tubePoint a b q p u - 1 / 5) =
      (1 - 5 * least fun u => 1 / 5 + chordDir a b q p u)⁻¹ • chordDir a b q p from he]
  exact stereoMap_smul (inv_pos.2 (by linarith)) _

/-- The exact parameters near an end of a tube are the coordinates of the node chart. -/
theorem germTime_node {x : ℝ} (hx : -1 ≤ x) (v : E) (w : ℂ) (f : ℂ → E)
    (hf : ∀ r : ℝ, f (r • w) = r • f w) :
    (20 - 25 * germTime x)⁻¹ • ((5 / 2 * germTime x) • v + f (germRadius x • w)) =
      startScale • (x • v + f w) := by
  have h := endDen_pos hx
  have e : 20 - 25 * germTime x = 20 / (1 + 10 * startScale * x) := by
    rw [germTime, eq_div_iff h.ne', sub_mul, mul_assoc 25, div_mul_cancel₀ _ h.ne']; ring
  rw [hf, e, germTime, germRadius]
  match_scalars <;> field_simp
  ring

theorem legSection_smul (m : Fin 4) (r : ℝ) (w : ℂ) :
    legSection m (r • w) = r • legSection m w := by
  rw [legSection_eq m (r • w), legSection_eq m w, smul_add, smul_smul, smul_smul, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, smul_eq_mul]

/-- The first stage. -/
def startStage : BlockStage where
  node k x := stereoMap baseNodes fun u => nodePoint (fingerFace true k) (startScale • x) u - 1 / 5
  tube j p := stereoMap baseNodes (startDir j p)
  contDiffOn_node k := fun x hx => by
    refine ContDiffAt.contDiffWithinAt ?_
    have hn : ‖startScale • x‖ < 1 / 4 := by
      rw [norm_smul, startScale, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.1 hx]
    refine ContDiffAt.comp (g := stereoMap baseNodes) x
      (contDiffAt_stereoMap baseNodes (stereoDepth_nodePoint_pos _ hn)) ?_
    rw [funext fun y => nodePoint_eq_add_nodeShift (fingerFace true k) (startScale • y)]
    exact contDiffAt_const.add ((LinearMap.toContinuousLinearMap (nodeShift _)).contDiff.comp
      (contDiff_const_smul startScale)).contDiffAt
  contDiffOn_tube j := fun p hp => by
    refine ContDiffAt.contDiffWithinAt ?_
    have hx := abs_lt.1 hp.1
    exact (contDiffAt_stereoMap baseNodes (stereoDepth_startDir_pos j hp)).comp p
      (contDiffAt_startDir j ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  tube_eq_node j e := by
    have hc : Continuous fun p : E => ‖tubeAcross p‖ := by
      have : tubeAcross = fun p : E => (p 1 : ℝ) • (1 : ℂ) + (p 2 : ℝ) • Complex.I :=
        funext fun p => by simp [tubeAcross, Complex.ext_iff]
      rw [this]; fun_prop
    have h1 : ∀ᶠ p : E in 𝓝 0, p 0 ∈ Ioo (-1 / 2 : ℝ) 1 :=
      ((show Continuous fun p : E => p 0 by fun_prop).tendsto' 0 0 rfl).eventually
        (Ioo_mem_nhds (by norm_num) (by norm_num))
    have h2 : ∀ᶠ p : E in 𝓝 0, ‖tubeAcross p‖ < 1 / 4 :=
      (hc.tendsto' 0 0 (by simp [tubeAcross, Complex.norm_def, Complex.normSq])).eventually
        (gt_mem_nhds (by norm_num))
    filter_upwards [h1, h2] with p hp hw
    set x := p 0 with hx
    have hx1 : -1 ≤ x := by linarith [hp.1]
    set w := germRadius x • tubeAcross p with hwdef
    have hw1 : ‖w‖ ≤ 1 / 2 := by
      obtain ⟨h0, h4⟩ := germRadius_mem hx1
      rw [hwdef, norm_smul, Real.norm_of_nonneg h0.le]
      nlinarith [norm_nonneg (tubeAcross p)]
    have hs : germTime x ≤ 1 / 2 := by
      rw [germTime, div_le_iff₀ (endDen_pos hx1)]
      norm_num [startScale]
      linarith [hp.2]
    have hd := stereoDepth_chordDir_pos (startFace_spec j).1 (startFace_notMem j false)
      (startFace_notMem j true) (startFace_spec j).2
      (if e then 1 - germTime x else germTime x) (w := w) (by linarith)
    obtain ⟨e1, e2, e3, e4⟩ := startTime_close hp.2.le
    have hpt : ∀ m, (20 - 25 * germTime x)⁻¹ • ((5 / 2 * germTime x) • legDir m + legSection m w) =
        startScale • legPoint m p := fun m =>
      germTime_node hx1 (legDir m) (tubeAcross p) (legSection m) fun r => legSection_smul m r _
    cases e
    · have h := tubePoint_eq_nodePoint j false hs hw1
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h hd
      rw [hpt] at h
      show stereoMap baseNodes (startDir j (fromEnd false p)) = _
      rw [show startDir j (fromEnd false p) = chordDir (startFace j false) (startFace j true)
        (arcTriangle j) (germTime x, w) by
          simp [startDir, fromEnd, tubeAcross, hwdef, ← hx, e1, e3],
        ← tubePoint_sub_fifth (startFace_spec j).2 hd]
      simp only [startFace]
      rw [h, endSlot]
    · have h := tubePoint_eq_nodePoint j true hs hw1
      simp only [Bool.not_true, ↓reduceIte] at h hd
      rw [hpt, ← tubePoint_swap, sub_eq_add_neg] at h
      show stereoMap baseNodes (startDir j (fromEnd true p)) = _
      rw [show startDir j (fromEnd true p) = chordDir (startFace j false) (startFace j true)
        (arcTriangle j) (1 - germTime x, w) by
          simp [startDir, fromEnd, tubeAcross, stageLength, hwdef, ← hx, e2, e4],
        ← tubePoint_sub_fifth (startFace_spec j).2 hd]
      simp only [startFace, sub_eq_add_neg] at hd ⊢
      rw [h, endSlot]

/-! ### The first waypoint -/

/-- The vertices on an edge of a triangle, as shares of it. -/
def triangleShare (i : ℕ) : ℝ :=
  [0, 2 / 75, 4 / 75, 6 / 75, 1 / 5, 2 / 5, 3 / 5, 4 / 5].getD i 1

/-- The vertices on a segment from the centroid, as shares of it. -/
def segmentShare (i : ℕ) : ℝ :=
  [0, 3, 6, 9, 16, 23, 30, 37, 44, 51, 58, 65, 70, 76, 84, 92].getD i 100 / 100

/-- The vertices of the first waypoint. -/
def firstVertex (j : Fin 10) (i : ℕ) : E :=
  if startFace j false = 0 then
    AffineMap.lineMap (stereoNode baseNodes 0) (stereoNode baseNodes (startFace j true))
      (segmentShare i)
  else if startFace j true = 0 then
    AffineMap.lineMap (stereoNode baseNodes 0) (stereoNode baseNodes (startFace j false))
      (segmentShare (16 - i))
  else if i ≤ 8 then
    AffineMap.lineMap (stereoNode baseNodes (startFace j false))
      (chordApex baseNodes (startFace j false) (startFace j true)) (triangleShare i)
  else
    AffineMap.lineMap (stereoNode baseNodes (startFace j true))
      (chordApex baseNodes (startFace j false) (startFace j true)) (triangleShare (16 - i))

/-- The turns at the two ends of the tubes of the first waypoint. -/
def firstTurnEnd (j : Fin 10) : Bool → ℂ
  | false => ![-Complex.I, 1, Complex.I, -1, Complex.I, -1, -1, -1, -Complex.I, -1] j
  | true => ![Complex.I, 1, -Complex.I, -1, -Complex.I, -1, -1, -1, -1, -1] j

/-- The turns of the first waypoint: those of the ends, and in between that of the middle. -/
def firstTurn (j : Fin 10) (i : ℕ) : ℂ :=
  if i ≤ 2 then firstTurnEnd j false else if 14 ≤ i then firstTurnEnd j true
  else if j = 1 then 1 else -1

theorem frameMap_nodeJet (f : Fin 5) (x : E) :
    frameMap (fun i => startScale • nodeJet baseNodes f (EuclideanSpace.single i 1)) x =
      startScale • nodeJet baseNodes f x := by
  have hx : x = ∑ i, x i • (EuclideanSpace.single i 1 : E) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  conv_rhs => rw [hx, map_sum, smul_sum, Fin.sum_univ_three]
  simp [frameMap, map_smul, smul_comm startScale]

/-- The first edge of a tube in the picture. -/
theorem nodeJet_legDir (f : Fin 5) (m : Fin 4) :
    nodeJet B f (legDir m) = if f = 0 then
        (3 : ℝ) • (stereoNode B (f.succAbove (strandFace true m)) - stereoNode B 0)
      else if f.succAbove (strandFace true m) = 0 then
        (-8 : ℝ) • (stereoNode B f - stereoNode B 0)
      else (8 : ℝ) • (stereoNode B (f.succAbove (strandFace true m)) - stereoNode B 0) +
        (16 / 3 : ℝ) • (stereoNode B f - stereoNode B 0) := by
  set o := f.succAbove (strandFace true m)
  have hS : nodeShift f (legDir m) =
      (2 / 5 : ℝ) • centreDir o + (1 / 10 : ℝ) • centreDir f := funext fun u => by
    rcases Fin.eq_self_or_eq_succAbove f u with rfl | ⟨i, rfl⟩
    · simp [nodeShift, centreDir, o, (Fin.succAbove_ne u (strandFace true m)).symm]
      norm_num
    · simp only [nodeShift, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_succAbove,
        nodeCoord_legDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, centreDir, o,
        Fin.succAbove_right_injective.eq_iff, Fin.succAbove_ne, ↓reduceIte]
      split_ifs <;> norm_num
  by_cases h0 : f = 0
  · rw [nodeJet, if_pos h0, if_pos h0, LinearMap.smul_apply, LinearMap.comp_apply, hS, map_add,
      map_smul, map_smul, stereoLinear_centreDir, stereoLinear_centreDir, h0]
    module
  · simp only [nodeJet, if_neg h0, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, hS, map_add, map_smul,
      stereoLinear_centreDir, smul_eq_mul]
    by_cases ho : o = 0
    · rw [if_pos ho, ho]
      simp only [centreDir, ↓reduceIte, if_neg (Ne.symm h0)]
      module
    · rw [if_neg ho]
      simp only [centreDir, if_neg (Ne.symm h0), if_neg (Ne.symm ho)]
      module

/-- The first waypoint. -/
def firstWaypoint : BlockWaypoint where
  centre k := stereoNode baseNodes (fingerFace true k)
  frame k i := startScale • nodeJet baseNodes (fingerFace true k) (EuclideanSpace.single i 1)
  vertex := firstVertex
  turn := firstTurn
  vertex_end j e := by
    have hne := (startFace_spec j).1
    cases e <;>
      simp only [endIndex, Bool.false_eq_true, ↓reduceIte, firstVertex, startFace] at hne ⊢ <;>
      split_ifs <;> simp_all [triangleShare, segmentShare, AffineMap.lineMap_apply_module']
  vertex_next j e := by
    have hne := (startFace_spec j).1
    have ho : (fingerFace true (arcEnd true j e).1).succAbove (strandFace true (endSlot j e)) =
        fingerFace true (arcEnd true j (!e)).1 := (succAbove_strandFace j e).1.symm
    rw [frameMap_nodeJet, nodeJet_legDir, ho]
    cases e <;>
      simp only [nextIndex, Bool.false_eq_true, ↓reduceIte, firstVertex, startFace, Bool.not_false,
        Bool.not_true, startScale, chordApex] at hne ⊢ <;>
      split_ifs <;>
      simp_all [triangleShare, segmentShare, AffineMap.lineMap_apply_module'] <;> module
  turn_end j e := by cases e <;> simp [endIndex, nextIndex, firstTurn]

end Canon.CraneYetter

end
