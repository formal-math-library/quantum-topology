/-
A braiding changes the class of the standard marking of the pair of pants.
-/
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Surface.MappingClassGroup
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Lifting

/-!
# The braided marking is not isotopic to the standard one

An isotopy fixing the boundary would carry the seam between the two holes onto its image under
the half twist, so the two arcs would be homotopic with fixed ends in the plane without the
point `1`.  Continuous logarithms of the two arcs agree at one end and differ by `2πi` at the
other.

## Main result

* `Surface.PantsModel.twistedSeams_ne_image`.
-/

open scoped Manifold Topology
open Metric Set Complex

noncomputable section

namespace Surface.PantsModel

open Planar (profile turn halfTwist leftPoint rightPoint outerPoint standardSeams)

/-- The point of the segment between the holes with parameter `t`, read from the left. -/
def seamPoint (t : ℝ) : ℂ :=
  AffineMap.lineMap leftPoint rightPoint t

theorem seamPoint_re (t : ℝ) : (seamPoint t).re = 2 * t - 1 := by
  simp [seamPoint, AffineMap.lineMap_apply_module, leftPoint, rightPoint]
  ring

theorem seamPoint_im (t : ℝ) : (seamPoint t).im = -1 / 2 := by
  simp [seamPoint, AffineMap.lineMap_apply_module, leftPoint, rightPoint]
  ring

theorem continuous_seamPoint : Continuous seamPoint :=
  AffineMap.lineMap_continuous

theorem seamPoint_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : seamPoint t ∈ pants.carrier := by
  have hmem : seamPoint t ∈ segment ℝ leftPoint rightPoint := by
    rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ht
  exact (seams_subset Planar.isPantsSeams_standardSeams (by simp [standardSeams])).1 hmem

theorem halfTwist_seamPoint_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    halfTwist (seamPoint t) ∈ pants.carrier := by
  have hmem : seamPoint t ∈ segment ℝ leftPoint rightPoint := by
    rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ht
  exact (seams_subset Planar.isPantsSeams_standardSeams.halfTwist
    (mem_image_of_mem _ (show segment ℝ leftPoint rightPoint ∈ standardSeams by
      simp [standardSeams]))).1 (mem_image_of_mem _ hmem)

/-- A continuous logarithm of `1 - h` on the seam, `h` the half twist. -/
def logTwisted (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then
    log (seamPoint t + 1) + ((-Real.pi * profile (1 / 2) (3 / 5) ‖seamPoint t + 1‖ : ℝ) : ℂ) * I
  else log (turn 1 (-Real.pi) (1 / 2) (3 / 5) (seamPoint t) + 1)

/-- A continuous logarithm of `1 - z` on the seam read backwards. -/
def logStraight (t : ℝ) : ℂ :=
  log (-(seamPoint (1 - t) - 1))

theorem norm_seamPoint_sq (t : ℝ) : ‖seamPoint t‖ ^ 2 = (2 * t - 1) ^ 2 + 1 / 4 := by
  rw [Complex.sq_norm, normSq_apply, seamPoint_re, seamPoint_im]; ring

theorem turn_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : t ≤ 1 / 2) :
    1 - halfTwist (seamPoint t) =
      exp (log (seamPoint t + 1) +
        ((-Real.pi * profile (1 / 2) (3 / 5) ‖seamPoint t + 1‖ : ℝ) : ℂ) * I) := by
  set z := seamPoint t
  have hne : z + 1 ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp [z, seamPoint_im] at this
  have hfar : 3 / 5 ≤ ‖z - 1‖ := by
    have := Complex.abs_re_le_norm (z - 1)
    rw [sub_re, seamPoint_re, one_re, abs_of_nonpos (by linarith)] at this
    linarith
  set w := turn (-1) (-Real.pi) (1 / 2) (3 / 5) z with hw
  have hwn : ‖w‖ ≤ 8 / 5 := by
    rcases le_total ‖z + 1‖ (3 / 5) with hc | hc
    · have h1 := norm_add_le (w - -1) (-1 : ℂ)
      rw [sub_add_cancel, hw, Planar.norm_turn_sub, norm_neg, norm_one, sub_neg_eq_add] at h1
      rw [hw]
      linarith
    · rw [hw, Planar.turn_of_ge (by norm_num) (by rwa [sub_neg_eq_add])]
      nlinarith [norm_seamPoint_sq t, norm_nonneg z, ht.1]
  rw [halfTwist, Function.comp_apply, Function.comp_apply, Planar.turn_of_ge (by norm_num) hfar,
    ← hw, Planar.turn_pi_of_le hwn, sub_neg_eq_add, hw, turn, sub_neg_eq_add, Complex.exp_add,
    Complex.exp_log hne]
  ring

theorem turn_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : 1 / 2 ≤ t) :
    1 - halfTwist (seamPoint t) = turn 1 (-Real.pi) (1 / 2) (3 / 5) (seamPoint t) + 1 ∧
      0 < (turn 1 (-Real.pi) (1 / 2) (3 / 5) (seamPoint t) + 1).re := by
  set z := seamPoint t
  set w := turn 1 (-Real.pi) (1 / 2) (3 / 5) z with hw
  rcases le_total ‖z - 1‖ (3 / 5) with hc | hc
  · have h1 : ‖w - 1‖ ≤ 3 / 5 := by rw [hw, Planar.norm_turn_sub]; exact hc
    have hre := Complex.abs_re_le_norm (w - 1)
    rw [sub_re, one_re, abs_le] at hre
    have hfar : 3 / 5 ≤ ‖w - -1‖ := by
      have := Complex.re_le_norm (w - -1)
      rw [sub_re, neg_re, one_re] at this
      linarith [hre.1]
    have hwn : ‖w‖ ≤ 8 / 5 := by
      have := norm_add_le (w - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one] at this
      linarith
    refine ⟨?_, by rw [add_re, one_re]; linarith [hre.1]⟩
    rw [halfTwist, Function.comp_apply, Function.comp_apply, ← hw,
      Planar.turn_of_ge (by norm_num) hfar, Planar.turn_pi_of_le hwn]
    ring
  · have e : w = z := Planar.turn_of_ge (by norm_num) hc
    have hfar : 3 / 5 ≤ ‖w - -1‖ := by
      have := Complex.re_le_norm (w - -1)
      rw [e, sub_re, neg_re, one_re, seamPoint_re] at this
      rw [e]
      linarith
    have hwn : ‖w‖ ≤ 8 / 5 := by
      rw [e]
      nlinarith [norm_seamPoint_sq t, norm_nonneg z, ht.2]
    refine ⟨?_, by rw [e, add_re, one_re, seamPoint_re]; linarith⟩
    rw [halfTwist, Function.comp_apply, Function.comp_apply, ← hw,
      Planar.turn_of_ge (by norm_num) hfar, Planar.turn_pi_of_le hwn]
    ring

theorem exp_logTwisted {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    exp (logTwisted t) = 1 - halfTwist (seamPoint t) := by
  rw [logTwisted]
  split_ifs with h
  · exact (turn_left ht h).symm
  · obtain ⟨e, hre⟩ := turn_right ht (not_le.1 h).le
    rw [e, exp_log fun h0 => by rw [h0] at hre; simp at hre]

theorem continuousOn_logTwisted : ContinuousOn logTwisted (Icc (0 : ℝ) 1) := by
  have hs := continuous_seamPoint
  refine ContinuousOn.if (fun t ht => ?_) ?_ ?_
  · have e : t = 1 / 2 := by
      have := (frontier_le_subset_eq continuous_id continuous_const ht.2 : _)
      exact this
    have hz : seamPoint t = -I / 2 := by
      apply Complex.ext <;> simp [seamPoint_re, seamPoint_im, e]
    have h1 : profile (1 / 2) (3 / 5) ‖seamPoint t + 1‖ = 0 := by
      refine Planar.profile_eq_zero (by norm_num) ?_
      have := Complex.re_le_norm (seamPoint t + 1)
      rw [add_re, seamPoint_re, one_re, e] at this
      rw [e]
      linarith
    have h2 : turn 1 (-Real.pi) (1 / 2) (3 / 5) (seamPoint t) = seamPoint t := by
      refine Planar.turn_of_ge (by norm_num) ?_
      have := Complex.abs_re_le_norm (seamPoint t - 1)
      rw [sub_re, seamPoint_re, one_re, e] at this
      norm_num at this
      rw [e]
      linarith
    rw [h1, h2]
    simp
  · refine (ContinuousOn.add ?_ ?_).mono inter_subset_right
    · refine ContinuousOn.clog (hs.add continuous_const).continuousOn fun t _ => ?_
      exact Or.inr (by simp [seamPoint_im])
    · exact ((Complex.continuous_ofReal.comp (continuous_const.mul
        ((Planar.continuous_profile _ _).comp (hs.add continuous_const).norm))).mul
          continuous_const).continuousOn
  · have hcl : closure {t : ℝ | ¬ t ≤ 1 / 2} ⊆ Ici (1 / 2) :=
      closure_minimal (fun t ht => (not_le.1 ht).le) isClosed_Ici
    refine ContinuousOn.mono (ContinuousOn.clog
      (((Planar.continuous_turn 1 _ _ _).comp hs).add continuous_const).continuousOn
      fun t ht => Or.inl (turn_right ht.1 (hcl ht.2)).2) subset_rfl

theorem exp_logStraight {t : ℝ} : exp (logStraight t) = 1 - seamPoint (1 - t) := by
  rw [logStraight, exp_log, neg_sub]
  intro h
  have := congrArg Complex.im h
  simp [seamPoint_im] at this

theorem continuous_logStraight : Continuous logStraight := by
  refine Continuous.clog (by unfold seamPoint; fun_prop) fun t => Or.inr ?_
  simp [seamPoint_im]

/-- The non-zero complex number `1 - z` of a point of the pair of pants. -/
def oneSub : C(Pants, {z : ℂ // z ≠ 0}) :=
  ⟨fun p => ⟨1 - (p : ℂ), fun h => by
    have h1 : (p : ℂ) = 1 := (sub_eq_zero.1 h).symm
    have h2 := p.2 2
    simp [CircleDomain.defining, pants, h1] at h2⟩, by fun_prop⟩

/-- The straight seam from right to left. -/
def straightPath : C(unitInterval, Pants) :=
  ⟨fun t => ⟨seamPoint (1 - t), seamPoint_mem (unitInterval.symm t).2⟩,
    by unfold seamPoint; fun_prop⟩

/-- The twisted seam from right to left. -/
def twistedPath : C(unitInterval, Pants) :=
  ⟨fun t => ⟨halfTwist (seamPoint t), halfTwist_seamPoint_mem t.2⟩,
    (Planar.halfTwistHomeo.continuous.comp (continuous_seamPoint.comp continuous_subtype_val)).subtype_mk _⟩

/-- The two seams are not homotopic with fixed ends in the pair of pants. -/
theorem not_homotopicRel :
    ¬ straightPath.HomotopicRel twistedPath ({0, 1} : Set unitInterval) := by
  intro h
  let f₀ : C(unitInterval, ℂ) := ⟨fun t => logStraight t,
    continuous_logStraight.comp continuous_subtype_val⟩
  let f₁ : C(unitInterval, ℂ) := ⟨fun t => logTwisted t,
    continuousOn_logTwisted.comp_continuous continuous_subtype_val fun t => t.2⟩
  have hend : f₀ 1 = f₁ 1 := by
    change logStraight 1 = logTwisted 1
    rw [logStraight, logTwisted, if_neg (by norm_num), sub_self]
    congr 1
    rw [show seamPoint 1 = rightPoint by simp [seamPoint],
      show seamPoint 0 = leftPoint by simp [seamPoint],
      Planar.turn_negPi_of_le (by simp [rightPoint])]
    simp only [leftPoint, rightPoint]; ring
  have hstart : f₀ 0 ≠ f₁ 0 := by
    intro e
    have e' := congrArg Complex.im e
    change (logStraight 0).im = (logTwisted 0).im at e'
    have hp : profile (1 / 2) (3 / 5) ‖(-1 - I / 2 : ℂ) + 1‖ = 1 := by
      refine Planar.profile_eq_one (by norm_num) ?_
      rw [show (-1 - I / 2 : ℂ) + 1 = -(I / 2) by ring]
      simp
    rw [logStraight, logTwisted, if_pos (by norm_num), sub_zero,
      show seamPoint 1 = rightPoint by simp [seamPoint],
      show seamPoint 0 = leftPoint by simp [seamPoint], leftPoint, rightPoint, hp] at e'
    rw [show -((1 : ℂ) - I / 2 - 1) = ((1 / 2 : ℝ) : ℂ) * I by push_cast; ring,
      show (-1 - I / 2 : ℂ) + 1 = ((1 / 2 : ℝ) : ℂ) * (-I) by push_cast; ring,
      Complex.add_im, Complex.log_im, Complex.log_im, Complex.arg_real_mul _ (by norm_num),
      Complex.arg_real_mul _ (by norm_num), Complex.arg_I, Complex.arg_neg_I] at e'
    simp at e'
    linarith [Real.pi_pos]
  have h' := h.comp_continuousMap oneSub
  have e₀ : oneSub.comp straightPath = ContinuousMap.comp ⟨_, isCoveringMap_exp.continuous⟩ f₀ := by
    ext t : 2
    exact exp_logStraight.symm
  have e₁ : oneSub.comp twistedPath = ContinuousMap.comp ⟨_, isCoveringMap_exp.continuous⟩ f₁ := by
    ext t : 2
    exact (exp_logTwisted t.2).symm
  rw [e₀, e₁] at h'
  obtain ⟨G⟩ := (isCoveringMap_exp.homotopicRel_iff_comp (f₀ := f₀) (f₁ := f₁)
    ⟨1, Or.inr rfl, hend⟩).2 h'
  exact hstart ((G.eq_fst 0 (Or.inl rfl)).symm.trans (G.eq_snd 0 (Or.inl rfl)))

theorem lift_endpoint {z : ℂ} (hz : z ∈ Planar.vertices 2 Planar.pantsHoles) :
    lift z ∈ (𝓡∂ 2).boundary Pants := by
  rw [boundary_eq, mem_preimage, val_lift (vertices_subset hz).1]
  exact vertices_subset hz

/-- No isotopy fixing the boundary carries the lifted standard seams onto the twisted ones. -/
theorem twistedSeams_ne_image {k : Homeomorph.fixing ((𝓡∂ 2).boundary Pants)}
    (hk : k ∈ Homeomorph.isotopicToOne (Homeomorph.fixing ((𝓡∂ 2).boundary Pants))) :
    (fun s => lift '' s) '' ((fun s => halfTwist '' s) '' standardSeams) ≠
      (fun A => (k : Pants ≃ₜ Pants) '' A) '' ((fun s => lift '' s) '' standardSeams) := by
  intro hseams
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    (Homeomorph.mem_isotopicToOne.1 hk)
  have hfix : ∀ p ∈ (𝓡∂ 2).boundary Pants, (k : Pants ≃ₜ Pants) p = p := fun p hp => k.2 p hp
  have hLv : leftPoint ∈ Planar.vertices 2 Planar.pantsHoles := by simp [vertices_eq]
  have hRv : rightPoint ∈ Planar.vertices 2 Planar.pantsHoles := by simp [vertices_eq]
  have hseg : segment ℝ leftPoint rightPoint ∈ standardSeams := by simp [standardSeams]
  have hA : (k : Pants ≃ₜ Pants) '' (lift '' segment ℝ leftPoint rightPoint) ∈
      (fun s => lift '' s) '' ((fun s => halfTwist '' s) '' standardSeams) := by
    rw [hseams]
    exact mem_image_of_mem _ (mem_image_of_mem _ hseg)
  obtain ⟨_, ⟨s, hs, rfl⟩, hks⟩ := hA
  beta_reduce at hks
  have hmem : ∀ v ∈ Planar.vertices 2 Planar.pantsHoles, v ∈ segment ℝ leftPoint rightPoint →
      v ∈ halfTwist '' s := by
    intro v hv hvs
    have hin : lift v ∈ (k : Pants ≃ₜ Pants) '' (lift '' segment ℝ leftPoint rightPoint) :=
      ⟨lift v, mem_image_of_mem _ hvs, hfix _ (lift_endpoint hv)⟩
    rw [← hks, lift_image ((seams_subset Planar.isPantsSeams_standardSeams.halfTwist
      (mem_image_of_mem _ hs)).1), mem_preimage, val_lift (vertices_subset hv).1] at hin
    exact hin
  have hhinj : Function.Injective halfTwist := Planar.halfTwistHomeo.injective
  have hLs : leftPoint ∈ s := by
    obtain ⟨w, hw, hwe⟩ := hmem _ hRv (right_mem_segment ℝ _ _)
    rwa [hhinj (hwe.trans Planar.halfTwist_leftPoint.symm)] at hw
  have hRs : rightPoint ∈ s := by
    obtain ⟨w, hw, hwe⟩ := hmem _ hLv (left_mem_segment ℝ _ _)
    rwa [hhinj (hwe.trans Planar.halfTwist_rightPoint.symm)] at hw
  have hs_eq : s = segment ℝ leftPoint rightPoint := by
    have hne : leftPoint ≠ rightPoint := fun e => by
      have := congrArg Complex.re e
      simp [leftPoint, rightPoint] at this
      norm_num at this
    obtain ⟨A, B, C, hA', hB', hC', hAB, hAC, hBC, hT⟩ := Planar.isPantsSeams_standardSeams
    simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · rfl
    · exfalso
      rw [segment_eq_image_lineMap] at hRs
      obtain ⟨t, -, ht⟩ := hRs
      have h1 := congrArg Complex.re ht
      have h2 := congrArg Complex.im ht
      simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at h1 h2
      nlinarith
    · exfalso
      rw [segment_eq_image_lineMap] at hLs
      obtain ⟨t, -, ht⟩ := hLs
      have h1 := congrArg Complex.re ht
      have h2 := congrArg Complex.im ht
      simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at h1 h2
      nlinarith
  subst hs_eq
  let τ : unitInterval → ℝ := fun t =>
    ((Planar.halfTwistHomeo.symm ((k : Pants ≃ₜ Pants) (straightPath t) : ℂ)).re + 1) / 2
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 ∧
      ((k : Pants ≃ₜ Pants) (straightPath t) : ℂ) = halfTwist (seamPoint (τ t)) := by
    intro t
    have h1 : (k : Pants ≃ₜ Pants) (straightPath t) ∈
        (k : Pants ≃ₜ Pants) '' (lift '' segment ℝ leftPoint rightPoint) := by
      refine mem_image_of_mem _ ⟨seamPoint (1 - t), ?_, Subtype.ext ?_⟩
      · rw [segment_eq_image_lineMap]
        exact mem_image_of_mem _ (unitInterval.symm t).2
      · exact val_lift (seamPoint_mem (unitInterval.symm t).2)
    rw [← hks, lift_image ((seams_subset Planar.isPantsSeams_standardSeams.halfTwist
      (mem_image_of_mem _ hseg)).1), mem_preimage, segment_eq_image_lineMap] at h1
    obtain ⟨w, ⟨u, hu, rfl⟩, hwe⟩ := h1
    have e : τ t = u := by
      simp only [τ]
      rw [← hwe, ← Planar.coe_halfTwistHomeo, Homeomorph.symm_apply_apply]
      change ((seamPoint u).re + 1) / 2 = u
      rw [seamPoint_re]; ring
    exact ⟨e ▸ hu, e ▸ hwe.symm⟩
  have hτc : Continuous τ := by
    have hc : Continuous fun t : unitInterval => ((k : Pants ≃ₜ Pants) (straightPath t) : ℂ) :=
      continuous_subtype_val.comp ((k : Pants ≃ₜ Pants).continuous.comp straightPath.continuous)
    exact ((Complex.continuous_re.comp (Planar.halfTwistHomeo.symm.continuous.comp hc)).add
      continuous_const).div_const 2
  let c : C(unitInterval, Pants) := ((k : Pants ≃ₜ Pants) : C(Pants, Pants)).comp straightPath
  have hends : ∀ t : unitInterval, t ∈ ({0, 1} : Set unitInterval) →
      straightPath t ∈ (𝓡∂ 2).boundary Pants ∧ τ t = t := by
    intro t ht
    have hb : straightPath t ∈ (𝓡∂ 2).boundary Pants := by
      have e : straightPath t = lift (seamPoint (1 - t)) :=
        Subtype.ext (val_lift (seamPoint_mem (unitInterval.symm t).2)).symm
      rw [e]
      refine lift_endpoint ?_
      rcases ht with rfl | rfl <;> simp [seamPoint, vertices_eq]
    refine ⟨hb, ?_⟩
    simp only [τ, hfix _ hb]
    have e2 : ((straightPath t : Pants) : ℂ) = halfTwist (seamPoint t) := by
      change seamPoint (1 - t) = halfTwist (seamPoint t)
      rcases ht with rfl | rfl <;>
        simp [seamPoint, Planar.halfTwist_leftPoint, Planar.halfTwist_rightPoint]
    rw [e2, ← Planar.coe_halfTwistHomeo, Homeomorph.symm_apply_apply, seamPoint_re]
    ring
  have h1 : c.HomotopicRel straightPath ({0, 1} : Set unitInterval) := by
    refine ⟨{ toContinuousMap := F.comp ((ContinuousMap.id _).prodMap straightPath)
              map_zero_left := fun t => hF0 _
              map_one_left := fun t => hF1 _
              prop' := fun s t ht => ?_ }⟩
    obtain ⟨m, hm, hmF⟩ := hF s
    change F (s, straightPath t) = c t
    rw [← hmF, hm _ (hends t ht).1]
    exact (hfix _ (hends t ht).1).symm
  have h2 : c.HomotopicRel twistedPath ({0, 1} : Set unitInterval) := by
    let σ : unitInterval × unitInterval → ℝ := fun q => (1 - (q.1 : ℝ)) * τ q.2 + q.1 * (q.2 : ℝ)
    have hσ : ∀ q, σ q ∈ Icc (0 : ℝ) 1 := fun q =>
      ⟨by nlinarith [q.1.2.1, q.1.2.2, (hτ q.2).1.1, q.2.2.1],
        by nlinarith [q.1.2.1, q.1.2.2, (hτ q.2).1.2, q.2.2.2]⟩
    refine ⟨{ toFun := fun q => ⟨halfTwist (seamPoint (σ q)), halfTwist_seamPoint_mem (hσ q)⟩
              continuous_toFun := ?_
              map_zero_left := fun t => ?_
              map_one_left := fun t => ?_
              prop' := fun s t ht => ?_ }⟩
    · refine Continuous.subtype_mk (Planar.halfTwistHomeo.continuous.comp
        (continuous_seamPoint.comp ?_)) _
      fun_prop
    · apply Subtype.ext
      change halfTwist (seamPoint _) = _
      rw [show σ (0, t) = τ t by simp [σ]]
      exact (hτ t).2.symm
    · apply Subtype.ext
      change halfTwist (seamPoint _) = halfTwist _
      rw [show σ (1, t) = (t : ℝ) by simp [σ]]
    · apply Subtype.ext
      change halfTwist (seamPoint (σ (s, t))) = (c t : ℂ)
      rw [show σ (s, t) = τ t by simp [σ, (hends t ht).2]; ring]
      exact (hτ t).2.symm
  exact not_homotopicRel (h1.symm.trans h2)

end Surface.PantsModel
