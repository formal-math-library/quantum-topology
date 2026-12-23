import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BendPath
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples

/-!
# Exchanges about a circle of framing one

An exchange about the round circle with framing `m = ±1` is undone by two surgeries: deleting the
circle turns both links into isotopic ones, the twisted further arc bending back into the nearer.

## Main results

* `Canon.hasTrivialExchanges_circleTubeCoords`
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A smooth map which vanishes off a closed interval inside the period, made periodic. -/
private lemma contDiff_comp_fract {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : ℝ × ℝ → F} (hD : ContDiff ℝ ∞ D)
    (h0 : ∀ a v, v ≤ 1 / 8 ∨ 3 / 8 ≤ v → D (a, v) = 0) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => D (p.1, Int.fract p.2) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases (Int.fract_nonneg p.2).eq_or_lt with h | h
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    have hp : p.2 = ⌊p.2⌋ := by have := Int.fract_add_floor p.2; linarith
    filter_upwards [continuous_snd.continuousAt.eventually
      (Metric.ball_mem_nhds p.2 (show (0 : ℝ) < 1 / 16 by norm_num))] with q hq
    rw [Real.dist_eq, abs_lt] at hq
    refine h0 _ _ ?_
    rcases le_or_gt (⌊p.2⌋ : ℝ) q.2 with hle | hlt
    · left
      rw [Int.fract, Int.floor_eq_iff.2 ⟨hle, by linarith⟩]
      linarith
    · right
      rw [Int.fract, Int.floor_eq_iff.2 (show ((⌊p.2⌋ - 1 : ℤ) : ℝ) ≤ q.2 ∧ _ from
        ⟨by push_cast; linarith, by push_cast; linarith⟩)]
      push_cast; linarith
  · refine ((hD.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))) :
      ContDiff ℝ ∞ fun q : ℝ × ℝ => D (q.1, q.2 - ⌊p.2⌋)).contDiffAt.congr_of_eventuallyEq ?_
    have hI : p.2 ∈ Ioo (⌊p.2⌋ : ℝ) (⌊p.2⌋ + 1) :=
      ⟨by have := Int.fract_add_floor p.2; linarith, Int.lt_floor_add_one _⟩
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hI)] with q hq
    simp only [comp_apply, Int.fract, Int.floor_eq_iff.2 ⟨hq.1.le, hq.2⟩]

/-- The open tube of radius two of the coordinates about the circle. -/
def circleTubeTwo : Set E :=
  {p | 16 * (√(p 0 ^ 2 + p 1 ^ 2) - 1) ^ 2 + p 2 ^ 2 / 4 < 4}

lemma fullTwist_mem_circleTubeTwo_iff (k : ℤ) (p : E) :
    fullTwist k p ∈ circleTubeTwo ↔ p ∈ circleTubeTwo := by
  simp only [circleTubeTwo, mem_ofPred_eq, fullTwist_radius, fullTwist_apply_two]

/-- A point of the tube has coordinates in it. -/
lemma exists_circleTubeCoords_eq {m : ℤ} {p : E} (hp : p ∈ circleTubeTwo) :
    ∃ t w, ‖w‖ < 2 ∧ p = circleTubeCoords (1 / 4) 2 m t w := by
  set r := √(p 0 ^ 2 + p 1 ^ 2) with hr
  have hr0 : 0 < r := by
    by_contra h
    have h' : r = 0 := le_antisymm (not_lt.1 h) (Real.sqrt_nonneg _)
    simp only [circleTubeTwo, mem_ofPred_eq, ← hr, h'] at hp
    nlinarith [sq_nonneg (p 2)]
  have hne : (⟨p 0, p 1⟩ : ℂ) ≠ 0 := fun h => by
    simp [Complex.ext_iff] at h
    simp [hr, h.1, h.2] at hr0
  set t := Complex.arg ⟨p 0, p 1⟩ / (2 * π)
  have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = r := by rw [hr, Complex.norm_def, Complex.normSq_mk, sq, sq]
  set q : ℂ := ⟨4 * (r - 1), -(p 2 / 2)⟩ with hq
  refine ⟨t, q / planeSpin m t, ?_, ?_⟩
  · rw [norm_div, norm_planeSpin, div_one]
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_two ?_
    rw [Complex.sq_norm, hq, Complex.normSq_mk]
    simp only [circleTubeTwo, mem_ofPred_eq, ← hr] at hp
    nlinarith
  · have e : 2 * π * t = Complex.arg ⟨p 0, p 1⟩ := by
      simp only [t]; field_simp
    rw [circleTubeCoords, mul_div_cancel₀ _ (planeSpin_ne_zero t), circleLab, e]
    have hc := Complex.norm_mul_cos_arg (⟨p 0, p 1⟩ : ℂ)
    have hs := Complex.norm_mul_sin_arg (⟨p 0, p 1⟩ : ℂ)
    rw [hn] at hc hs
    simp only at hc hs
    ext j
    fin_cases j <;> simp [hq] <;> linarith

variable {m : ℤ}

/-- The bent arcs inside the bend lie in the tube. -/
lemma circleLab_bendPath_mem {s y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hy : |y| < 1)
    (hm : m = 1 ∨ m = -1) :
    uncurry (circleLab (1 / 4) 2) (bendPath m s y) ∈ circleTubeTwo := by
  have hg0 := arcBend_nonneg y
  have hg1 := arcBend_le_one y
  have hy2 : y ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one y).2 hy
  have hx : |(1 - 2 * s) * arcBend y| ≤ 1 :=
    abs_le.2 ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  show 16 * (√_ - 1) ^ 2 + _ / 4 < 4
  have e : ∀ t : ℝ, ((1 + 1 / 4 * ((1 - 2 * s) * arcBend y)) * cos t) ^ 2 +
      ((1 + 1 / 4 * ((1 - 2 * s) * arcBend y)) * sin t) ^ 2 =
      (1 + 1 / 4 * ((1 - 2 * s) * arcBend y)) ^ 2 := fun t => by
    linear_combination (1 + 1 / 4 * ((1 - 2 * s) * arcBend y)) ^ 2 * sin_sq_add_cos_sq t
  simp only [uncurry, circleLab, bendPath, Matrix.cons_val]
  rw [e, Real.sqrt_sq (by linarith [(abs_le.1 hx).1])]
  rcases hm with rfl | rfl <;> push_cast <;> nlinarith [(sq_le_one_iff_abs_le_one _).2 hx]

/-- Near the start of the deformation the twist does nothing. -/
lemma fullTwist_eventuallyEq_bendPath_zero (k : ℤ) (hm : m = 1 ∨ m = -1) (y : ℝ) :
    fullTwist k =ᶠ[𝓝 (uncurry (circleLab (1 / 4) 2) (bendPath m 0 y))] id := by
  set p := uncurry (circleLab (1 / 4) 2) (bendPath m 0 y) with hp
  have hr : p 0 ^ 2 + p 1 ^ 2 = (1 + 1 / 4 * arcBend y) ^ 2 := by
    simp [hp, uncurry, circleLab, bendPath]
    linear_combination (1 + 4⁻¹ * arcBend y) ^ 2 * sin_sq_add_cos_sq (2 * π * arcTurn y)
  rcases lt_or_ge |y| 1 with h | h
  · have hc : Continuous fun q : E => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 1 < p 0 ^ 2 + p 1 ^ 2 by
      rw [hr]; nlinarith [arcBend_pos h]))] with q hq
    exact fullTwist_of_one_le_radius k hq.le
  · refine fullTwist_eventuallyEq_id k (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hr, arcBend_eq_zero h]
    have hz : p 2 ^ 2 = 4 * y ^ 2 := by
      rcases hm with rfl | rfl <;> simp [hp, uncurry, circleLab, bendPath] <;> ring
    nlinarith [sq_abs y]

/-- Periods do not change the coordinates or their normal. -/
lemma circleTubeCoords_farArc_of_one_le {a b y : ℝ} (hy : 1 ≤ |y|) :
    uncurry (circleTubeCoords a b m) (farArc y) = uncurry (circleTubeCoords a b m) (nearArc y) ∧
      fderiv ℝ (uncurry (circleTubeCoords a b m)) (farArc y) (0, Complex.I) =
        fderiv ℝ (uncurry (circleTubeCoords a b m)) (nearArc y) (0, Complex.I) := by
  obtain ⟨k, hk⟩ := farArc_eq_nearArc_add hy
  rw [hk]
  refine ⟨by simp [uncurry, circleTubeCoords_add_int], ?_⟩
  obtain ⟨t, w⟩ := nearArc y
  rw [Prod.mk_add_mk, add_zero, fderiv_circleTubeCoords_plane, fderiv_circleTubeCoords_plane,
    planeSpin_add_int, fderiv_circleLab, fderiv_circleLab,
    show 2 * π * (t + k) = 2 * π * t + k * (2 * π) by ring, cos_add_int_mul_two_pi,
    sin_add_int_mul_two_pi]

/-- The twisted arcs and their normals are the two ends of the deformation. -/
lemma fullTwist_arcs (hm : m = 1 ∨ m = -1) (y : ℝ) :
    (fullTwist (-m) (uncurry (circleTubeCoords (1 / 4) 2 m) (nearArc y)) =
        uncurry (circleLab (1 / 4) 2) (bendPath m 0 y) ∧
      fderiv ℝ (fullTwist (-m)) (uncurry (circleTubeCoords (1 / 4) 2 m) (nearArc y))
          (tubeNormal (circleTubeCoords (1 / 4) 2 m) (nearArc y)) =
        fderiv ℝ (uncurry (circleLab (1 / 4) 2)) (bendPath m 0 y) (bendFrame m 0 y)) ∧
    fullTwist (-m) (uncurry (circleTubeCoords (1 / 4) 2 m) (farArc y)) =
        uncurry (circleLab (1 / 4) 2) (bendPath m 1 y) ∧
      fderiv ℝ (fullTwist (-m)) (uncurry (circleTubeCoords (1 / 4) 2 m) (farArc y))
          (tubeNormal (circleTubeCoords (1 / 4) 2 m) (farArc y)) =
        fderiv ℝ (uncurry (circleLab (1 / 4) 2)) (bendPath m 1 y) (bendFrame m 1 y) := by
  obtain ⟨h1, h2⟩ := nearArc_eq_bend (a := 1 / 4) (b := 2) hm y
  have hT := fullTwist_eventuallyEq_bendPath_zero (-m) hm y
  have hnear : fullTwist (-m) (uncurry (circleTubeCoords (1 / 4) 2 m) (nearArc y)) =
        uncurry (circleLab (1 / 4) 2) (bendPath m 0 y) ∧
      fderiv ℝ (fullTwist (-m)) (uncurry (circleTubeCoords (1 / 4) 2 m) (nearArc y))
          (tubeNormal (circleTubeCoords (1 / 4) 2 m) (nearArc y)) =
        fderiv ℝ (uncurry (circleLab (1 / 4) 2)) (bendPath m 0 y) (bendFrame m 0 y) := by
    rw [tubeNormal, h1, h2, hT.fderiv_eq, hT.eq_of_nhds]
    simp
  refine ⟨hnear, ?_⟩
  rcases lt_or_ge |y| 1 with hy | hy
  · exact fullTwist_farArc (by norm_num) (by norm_num) hm hy
  · simp only [tubeNormal] at hnear ⊢
    rw [bendPath_of_one_le hm 1 hy, bendFrame_of_one_le 1 hy,
        (circleTubeCoords_farArc_of_one_le hy).1,
      (circleTubeCoords_farArc_of_one_le hy).2]
    exact hnear

/-- The field along which the coordinates about the circle leave it has push-off linking `m`. -/
lemma hasPushOffLinking_frameField_circleTubeCoords (hm : m = 1 ∨ m = -1) :
    HasPushOffLinking HopfPair.horizontalCircle (frameField (circleTubeCoords (1 / 4) 2 m)) m := by
  have hbase : HasPushOffLinking HopfPair.horizontalCircle
      (frameField (circleTubeCoords 1 1 m)) m := by
    rcases hm with rfl | rfl
    · rw [frameField_circleTubeCoords_one]
      have := CircleFraming.plusUnknot.hasPushOffLinking_framingNumber (i := (⟨0,
          Nat.one_pos⟩ : Fin 1))
      erw [CircleFraming.framingNumber_plusUnknot] at this
      have ec : CircleFraming.plusUnknot.curve (⟨0, Nat.one_pos⟩ : Fin 1) =
          HopfPair.horizontalCircle := CircleFraming.curve_unlink_one _
      rwa [ec] at this
    · rw [frameField_circleTubeCoords_neg_one]
      exact CircleFraming.hasPushOffLinking_twistField
  set τ := Real.smoothTransition
  have hτ : ∀ u, 0 ≤ τ u ∧ τ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hfm := fun u => isFrameMap_circleTubeCoords (m := m)
    (show 0 < 1 - 3 / 4 * τ u by linarith [hτ u]) (show 0 < 1 + τ u by linarith [hτ u])
  have hc : (fun x => circleTubeCoords 1 1 m x 0) = HopfPair.horizontalCircle :=
    funext circleTubeCoords_axis
  have hfr : ∀ u, IsFraming HopfPair.horizontalCircle
      (frameField (circleTubeCoords (1 - 3 / 4 * τ u) (1 + τ u) m)) := fun u => by
    simpa [circleTubeCoords_axis] using (hfm u).isFraming_frameField
  have hWs : ContDiff ℝ ∞
      (uncurry fun u => frameField (circleTubeCoords (1 - 3 / 4 * τ u) (1 + τ u) m)) := by
    simp only [funext (frameField_circleTubeCoords (a := _) (b := _) (m := m))]
    refine contDiff_euclidean.2 fun k => ?_
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    fin_cases k <;> simp [uncurry] <;> fun_prop
  have hsm : ContDiff ℝ ∞ HopfPair.horizontalCircle :=
    hc ▸ (isFrameMap_circleTubeCoords (m := m) one_pos one_pos).contDiff_axis
  have := HasPushOffLinking.of_family (Γ := fun _ => HopfPair.horizontalCircle)
    (W := fun u => frameField (circleTubeCoords (1 - 3 / 4 * τ u) (1 + τ u) m))
    (k := m) (hsm.comp contDiff_snd) hWs (fun _ => HopfPair.periodic_horizontalCircle)
    (fun _ s t hst => (isFrameMap_circleTubeCoords (m := m) one_pos one_pos).injective_axis s t (by
      simpa only [circleTubeCoords_axis] using hst))
    (fun _ t => hc ▸ (isFrameMap_circleTubeCoords
        (m := m) one_pos one_pos).deriv_axis_ne_zero t) hfr
    (by simpa [τ] using hbase)
  simpa [τ, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
    show (1 : ℝ) + 1 = 2 by norm_num] using this

/-- The first coordinates off a wall miss it on the two arcs. -/
lemma circleLab_bendPath_notMem_twistWall (hm : m = 1 ∨ m = -1) {s y : ℝ} (hs : s = 0 ∨ s = 1) :
    uncurry (circleLab (1 / 4) 2) (bendPath m s y) ∉ twistWall := by
  intro hw
  rcases lt_or_ge |y| 1 with hy | hy
  · have h1 := hw.1
    simp [circleLab, bendPath] at h1
    have e : (1 + 4⁻¹ * ((1 - 2 * s) * arcBend y)) ^ 2 = 1 := by
      linear_combination h1 - (1 + 4⁻¹ * ((1 - 2 * s) * arcBend y)) ^ 2 *
        sin_sq_add_cos_sq (2 * π * ((1 - s) * arcTurn y + s * bendTurn m y))
    rcases hs with rfl | rfl <;> nlinarith [arcBend_pos hy, arcBend_le_one y]
  · have h2 := hw.2
    simp [circleLab, bendPath, abs_mul] at h2
    rcases hm with rfl | rfl <;> simp at h2 <;> linarith

/-- A point of the wall lies in the tube. -/
lemma mem_circleTubeTwo_of_mem_twistWall {p : E} (hp : p ∈ twistWall) : p ∈ circleTubeTwo := by
  show 16 * (√_ - 1) ^ 2 + _ / 4 < 4
  rw [hp.1, Real.sqrt_one]
  nlinarith [(sq_le_one_iff_abs_le_one (p 2)).2 hp.2]

/-- A periodic map takes at a time the value at its fractional part. -/
private lemma apply_fract {F : Type*} {f : ℝ → F} (hf : Periodic f 1) (t : ℝ) :
    f t = f (Int.fract t) := by
  rw [← Int.self_sub_floor]
  simpa using (hf.sub_int_mul_eq ⌊t⌋ (x := t)).symm

namespace SpatialFramedLink

variable {L L' : SpatialFramedLink}

/-- Deleting the circle by surgery. -/
lemma isFennRourkeEquivalent_fullTwisted {n : ℕ} {ej : Option (Fin n) ≃ Fin L.numComponents}
    (hm : m = 1 ∨ m = -1) (hc : L.curve (ej none) = HopfPair.horizontalCircle)
    (hf : L.framingNumber (ej none) = m) (hw : ∀ k t, L.curve (ej (some k)) t ∉ twistWall) :
    L.IsFennRourkeEquivalent (L.fullTwisted (-m) n ej hw) := by
  have hB : L.IsUnitCircleSurgery (L.fullTwisted (-m) n ej hw) := by
    refine ⟨ej, m, hm, ?_, hf, fun k t => ?_⟩
    · exact (congrArg Set.range hc).trans SurgeryExamples.range_horizontalCircle
    · exact ⟨hw k t, fullTwisted_curve L (-m) n ej hw k t, fullTwisted_framing L (-m) n ej hw k t⟩
  exact .rel _ _ (Or.inr (Or.inl ⟨L, _, (isIsotopic_refl L).isIsotopicUnoriented, hB,
    (isIsotopic_refl _).isIsotopicUnoriented⟩))

/-- Two links that differ in one component, which runs along the two ends of the bend in one half
of the period and keeps out of the tube in the other, are isotopic. -/
theorem isIsotopic_of_bend (hm : m = 1 ∨ m = -1) {B B' : SpatialFramedLink}
    (e : Fin B.numComponents ≃ Fin B'.numComponents) (i₀ : Fin B.numComponents) {σ : ℝ}
    (hσ : σ ≠ 0)
    (hothers : ∀ k, k ≠ i₀ → B'.curve (e k) = B.curve k ∧ B'.framing (e k) = B.framing k)
    (havoid : ∀ k, k ≠ i₀ → ∀ t, B.curve k t ∉ circleTubeTwo)
    (hout : ∀ t, 1 / 2 < Int.fract t → B.curve i₀ t ∉ circleTubeTwo ∧
      B'.curve (e i₀) t = B.curve i₀ t ∧ B'.framing (e i₀) t = B.framing i₀ t)
    (hBi : ∀ t, Int.fract t ≤ 1 / 2 →
      B.curve i₀ t = uncurry (circleLab (1 / 4) 2) (bendPath m 0 (8 * Int.fract t - 2)) ∧
      B.framing i₀ t = σ • fderiv ℝ (uncurry (circleLab (1 / 4) 2))
        (bendPath m 0 (8 * Int.fract t - 2)) (bendFrame m 0 (8 * Int.fract t - 2)) ∧
      B'.curve (e i₀) t = uncurry (circleLab (1 / 4) 2) (bendPath m 1 (8 * Int.fract t - 2)) ∧
      B'.framing (e i₀) t = σ • fderiv ℝ (uncurry (circleLab (1 / 4) 2))
        (bendPath m 1 (8 * Int.fract t - 2)) (bendFrame m 1 (8 * Int.fract t - 2))) :
    B.IsIsotopic B' := by
  set lab := uncurry (circleLab (1 / 4) 2) with hlab
  -- the deformation of the twisted component
  set P : ℝ × ℝ → ℝ × ℂ := fun q => bendPath m (smoothTransition q.1) (8 * q.2 - 2) with hP
  set F : ℝ × ℝ → ℝ × ℂ := fun q => bendFrame m (smoothTransition q.1) (8 * q.2 - 2) with hF
  have hst : ContDiff ℝ ∞ fun q : ℝ × ℝ => (smoothTransition q.1, 8 * q.2 - 2) :=
    (smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have hPs : ContDiff ℝ ∞ P := (contDiff_bendPath (m := m)).comp hst
  have hFs : ContDiff ℝ ∞ F := (contDiff_bendFrame (m := m)).comp
    (f := fun q : ℝ × ℝ => (smoothTransition q.1, 8 * q.2 - 2)) hst
  set D : ℝ × ℝ → E := fun q => lab (P q) - lab (P (0, q.2))
  set DW : ℝ × ℝ → E := fun q =>
    σ • (fderiv ℝ lab (P q) (F q) - fderiv ℝ lab (P (0, q.2)) (F (0, q.2)))
  have hlabs : ContDiff ℝ ∞ lab := contDiff_circleLab
  have hq0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0 : ℝ), q.2) := contDiff_const.prodMk contDiff_snd
  have hfl : ∀ a v, v ≤ 1 / 8 ∨ 3 / 8 ≤ v → P (a, v) = P (0, v) ∧ F (a, v) = F (0, v) := by
    intro a v hv
    have hy : 1 ≤ |8 * v - 2| := le_abs.2 (hv.symm.imp (fun _ => by linarith) fun _ => by linarith)
    simp only [hP, hF]
    exact ⟨(bendPath_of_one_le hm _ hy).trans (bendPath_of_one_le hm _ hy).symm,
      (bendFrame_of_one_le _ hy).trans (bendFrame_of_one_le _ hy).symm⟩
  have hDs : ContDiff ℝ ∞ fun q : ℝ × ℝ => D (q.1, Int.fract q.2) :=
    contDiff_comp_fract ((hlabs.comp hPs).sub (hlabs.comp (hPs.comp hq0))) fun a v hv => by
      simp only [D, (hfl a v hv).1, sub_self]
  have hDWs : ContDiff ℝ ∞ fun q : ℝ × ℝ => DW (q.1, Int.fract q.2) := by
    have hd := fun {f g : ℝ × ℝ → ℝ × ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) =>
      ((hlabs.fderiv_right (m := ∞) (by simp)).comp hf).clm_apply hg
    refine contDiff_comp_fract (((hd hPs hFs).sub (hd (hPs.comp hq0) (hFs.comp hq0))).const_smul σ)
      fun a v hv => ?_
    simp only [DW, (hfl a v hv).1, (hfl a v hv).2, sub_self, smul_zero]
  set C : ℝ → ℝ → E := fun a t => B.curve i₀ t + D (a, Int.fract t) with hC
  set W : ℝ → ℝ → E := fun a t => B.framing i₀ t + DW (a, Int.fract t) with hW
  have hP0 : ∀ v, bendPath m 0 (8 * v - 2) = P (0, v) := fun v => by simp [hP]
  have hF0 : ∀ v, bendFrame m 0 (8 * v - 2) = F (0, v) := fun v => by simp [hF]
  have hCin : ∀ a t, Int.fract t ≤ 1 / 2 → C a t = lab (P (a, Int.fract t)) ∧
      W a t = σ • fderiv ℝ lab (P (a, Int.fract t)) (F (a, Int.fract t)) := fun a t ht => by
    obtain ⟨b1, b2, -, -⟩ := hBi t ht
    rw [hP0] at b1 b2
    rw [hF0] at b2
    simp only [hC, hW, D, DW, b1, b2, smul_sub]
    constructor <;> abel
  have hCout : ∀ a t, 3 / 8 ≤ Int.fract t ∨ Int.fract t ≤ 1 / 8 →
      C a t = B.curve i₀ t ∧ W a t = B.framing i₀ t := fun a t ht => by
    simp only [hC, hW, D, DW, (hfl a _ ht.symm).1, (hfl a _ ht.symm).2, sub_self, smul_zero,
      add_zero, and_self]
  have hCs : ContDiff ℝ ∞ (uncurry C) := ((B.smooth i₀).comp contDiff_snd).add hDs
  have hWs : ContDiff ℝ ∞ (uncurry W) := ((B.isFraming i₀).smooth.comp contDiff_snd).add hDWs
  have hfit : ∀ a, FitsAt B i₀ (C a) (W a) := by
    intro a
    have hCa : ContDiff ℝ ∞ (C a) := hCs.comp (contDiff_prodMk_right a)
    have hsa : smoothTransition a ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothTransition.nonneg a, smoothTransition.le_one a⟩
    have hsplit : ∀ t : ℝ, (3 / 8 ≤ Int.fract t ∨ Int.fract t ≤ 1 / 8) ∨
        |8 * Int.fract t - 2| < 1 := fun t => by
      rcases lt_or_ge |8 * Int.fract t - 2| 1 with h' | h'
      · exact Or.inr h'
      · exact Or.inl ((le_abs.1 h').imp (fun _ => by linarith) fun _ => by linarith)
    have hmid : ∀ t : ℝ, |8 * Int.fract t - 2| < 1 → ∀ k s, Int.fract t ≤ 1 / 2 ∧
        (C a t = B.curve k s → k = i₀ ∧ (3 / 8 ≤ Int.fract s ∨ Int.fract s ≤ 1 / 8) → False) ∧
        (k ≠ i₀ → C a t ≠ B.curve k s) := by
      intro t ht k s
      have hh : Int.fract t ≤ 1 / 2 := by linarith [(abs_lt.1 ht).2]
      have hmem : C a t ∈ circleTubeTwo := by
        rw [(hCin a t hh).1]; exact circleLab_bendPath_mem hsa ht hm
      refine ⟨hh, fun hts ⟨hk, hs⟩ => ?_, fun hk hts => ?_⟩
      · subst hk
        rcases le_or_gt (Int.fract s) (1 / 2) with hs2 | hs2
        · have he := congrArg (fun p : E => p 2) hts
          simp only [(hCin a t hh).1, (hBi s hs2).1] at he
          simp [hlab, hP, circleLab, bendPath] at he
          rcases hm with rfl | rfl <;> simp at he <;>
            rcases hs with hs | hs <;> linarith [(abs_lt.1 ht).1, (abs_lt.1 ht).2]
        · exact (hout s hs2).1 (hts ▸ hmem)
      · exact havoid k hk s (hts ▸ hmem)
    have hdrv : ∀ t : ℝ, (C a =ᶠ[𝓝 t] B.curve i₀ ∧ W a t = B.framing i₀ t) ∨
        (0 < Int.fract t ∧ Int.fract t < 1 / 2) := fun t => by
      rcases lt_or_ge (Int.fract t) (1 / 2) with h1 | h1
      · rcases (Int.fract_nonneg t).eq_or_lt with h0 | h0
        · refine Or.inl ⟨?_, (hCout a t (Or.inr (by linarith))).2⟩
          have hp : t = ⌊t⌋ := by have := Int.fract_add_floor t; linarith
          filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / 16 by norm_num)] with q hq
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hq
          refine (hCout a q ?_).1
          rcases le_or_gt (⌊t⌋ : ℝ) q with hle | hlt
          · right
            rw [Int.fract, Int.floor_eq_iff.2 ⟨hle, by linarith⟩]
            linarith
          · left
            rw [Int.fract, Int.floor_eq_iff.2 (show ((⌊t⌋ - 1 : ℤ) : ℝ) ≤ q ∧ _ from
              ⟨by push_cast; linarith, by push_cast; linarith⟩)]
            push_cast; linarith
        · exact Or.inr ⟨h0, h1⟩
      · refine Or.inl ⟨?_, (hCout a t (Or.inl (by linarith))).2⟩
        have hI : t ∈ Ioo ((⌊t⌋ : ℝ) + 3 / 8) (⌊t⌋ + 1) :=
          ⟨by have := Int.fract_add_floor t; linarith, Int.lt_floor_add_one t⟩
        filter_upwards [isOpen_Ioo.mem_nhds hI] with q hq
        refine (hCout a q (Or.inl ?_)).1
        rw [Int.fract, Int.floor_eq_iff.2 ⟨by linarith [hq.1], hq.2⟩]
        linarith [hq.1]
    have hvel : ∀ t : ℝ, 0 < Int.fract t → Int.fract t < 1 / 2 → deriv (C a) t =
        (8 : ℝ) • fderiv ℝ lab (P (a, Int.fract t))
          (deriv (bendPath m (smoothTransition a)) (8 * Int.fract t - 2)) := fun t h0 h1 => by
      have hu : HasDerivAt (fun q : ℝ => 8 * (q - ⌊t⌋) - 2) 8 t := by
        simpa using (((hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)).const_mul 8).sub_const 2
      have hd := ((hasDerivAt_bendPath (m := m) (smoothTransition a)
        (8 * Int.fract t - 2)).scomp_of_eq t hu (by rw [Int.fract]))
      have hd' := (hlabs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd
      rw [← map_smul]
      refine (hd'.congr_of_eventuallyEq ?_).deriv.trans ?_
      · have hI : t ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1 / 2) :=
          ⟨by have := Int.fract_add_floor t; linarith,
           by have := Int.fract_add_floor t; linarith⟩
        filter_upwards [isOpen_Ioo.mem_nhds hI] with q hq
        have hfq : Int.fract q = q - ⌊t⌋ := by
          rw [Int.fract, Int.floor_eq_iff.2 ⟨hq.1.le, by linarith [hq.2]⟩]
        rw [(hCin a q (by rw [hfq]; linarith [hq.2])).1, hfq]
        rfl
      · rfl
    have hinj : ∀ t : ℝ, Injective (fderiv ℝ lab (P (a, Int.fract t))) := fun t => by
      refine injective_fderiv_circleLab (by norm_num) (by norm_num) ?_
      show 1 + 1 / 4 * ((1 - 2 * smoothTransition a) * arcBend (8 * Int.fract t - 2)) ≠ 0
      nlinarith [arcBend_nonneg (8 * Int.fract t - 2), arcBend_le_one (8 * Int.fract t - 2),
        hsa.1, hsa.2]
    refine ⟨hCa, fun t => by simp [hC, B.periodic i₀ t], fun t => ?_, fun s t hst => ?_,
      fun k hk s t => ?_, ⟨hWs.comp (contDiff_prodMk_right a),
        fun t => by simp [hW, (B.isFraming i₀).periodic t], fun t c hc => ?_⟩⟩
    · rcases hdrv t with ⟨he, -⟩ | ⟨h0, h1⟩
      · rw [he.deriv_eq]; exact B.deriv_ne_zero i₀ t
      · rw [hvel t h0 h1]
        intro hz
        have hz' := (smul_eq_zero.1 hz).resolve_left (by norm_num)
        have := hinj t (hz'.trans (map_zero _).symm)
        rw [deriv_bendPath] at this
        have := congrArg (fun p : ℝ × ℂ => p.2.im) this
        rcases hm with rfl | rfl <;> simp at this
    · rcases hsplit s with hs | hs <;> rcases hsplit t with ht | ht
      · rw [(hCout a s hs).1, (hCout a t ht).1] at hst
        exact (B.eq_imp _ _ s t hst).2
      · exact ((hmid t ht i₀ s).2.1 (hst.symm.trans (hCout a s hs).1) ⟨rfl, hs⟩).elim
      · exact ((hmid s hs i₀ t).2.1 (hst.trans (hCout a t ht).1) ⟨rfl, ht⟩).elim
      · have he := congrArg (fun p : E => p 2) hst
        simp only [(hCin a s (hmid s hs i₀ s).1).1, (hCin a t (hmid t ht i₀ t).1).1] at he
        simp [hlab, hP, circleLab, bendPath] at he
        refine ⟨⌊t⌋ - ⌊s⌋, ?_⟩
        have hst' : Int.fract s = Int.fract t := by
          rcases hm with rfl | rfl <;> simp at he <;> linarith
        simp only [Int.fract] at hst'
        push_cast; linarith
    · rcases hsplit s with hs | hs
      · rw [(hCout a s hs).1]; exact fun he => hk (B.eq_imp _ _ _ _ he).1.symm
      · exact (hmid s hs k t).2.2 hk
    · rcases hdrv t with ⟨he, hwt⟩ | ⟨h0, h1⟩
      · rw [hwt, he.deriv_eq] at hc
        exact (B.isFraming i₀).ne_smul_deriv t c hc
      · rw [(hCin a t h1.le).2, hvel t h0 h1, smul_smul, ← map_smul, ← map_smul] at hc
        refine bendFrame_ne_smul hm (smoothTransition a) (8 * Int.fract t - 2) (c * 8 / σ) ?_
        have := congrArg (fun v : ℝ × ℂ => σ⁻¹ • v) (hinj t hc)
        simp only [smul_smul, inv_mul_cancel₀ hσ, one_smul] at this
        rw [show c * 8 / σ = σ⁻¹ * (c * 8) by ring]
        exact this
  have hend : C 1 = B'.curve (e i₀) ∧ W 1 = B'.framing (e i₀) := by
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩ <;>
      rcases le_or_gt (Int.fract t) (1 / 2) with ht | ht
    · rw [(hCin 1 t ht).1, (hBi t ht).2.2.1]; simp [hP]
    · rw [(hCout 1 t (Or.inl (by linarith))).1, (hout t ht).2.1]
    · rw [(hCin 1 t ht).2, (hBi t ht).2.2.2]; simp [hP, hF]
    · rw [(hCout 1 t (Or.inl (by linarith))).2, (hout t ht).2.2]
  refine ⟨e, isIsotopicVia_of_family (F := B) (G := B') e
    (H := fun k a => update B.curve i₀ (C a) k) (W := fun k a => update B.framing i₀ (W a) k)
    (fun k => ?_) (fun k => ?_) (fun k a => (replace (hfit a)).periodic k)
    (fun k a => (replace (hfit a)).deriv_ne_zero k) (fun a => (replace (hfit a)).eq_imp)
    (fun k a => (replace (hfit a)).isFraming k) (fun k => ?_) (fun k => ?_) (fun k => ?_)
    fun k => ?_⟩ <;> rcases eq_or_ne k i₀ with rfl | hk <;>
    (first | simp only [update_self] | simp only [update_of_ne hk])
  exacts [hCs, (B.smooth k).comp contDiff_snd, hWs, (B.isFraming k).smooth.comp contDiff_snd,
    funext fun t => by simp [hC, D], funext fun t => by simp [hW, DW], hend.1,
    (hothers k hk).1.symm, hend.2, (hothers k hk).2.symm]

/-- Exchanges in standard coordinates about the circle keep the Fenn–Rourke class. -/
theorem IsTubeExchange.isFennRourkeEquivalent_circle (hm : m = 1 ∨ m = -1)
    (h : IsTubeExchange (circleTubeCoords (1 / 4) 2 m) L L') : L.IsFennRourkeEquivalent L' := by
  obtain ⟨e, i, j, σ, h⟩ := h
  have hcj : L.curve j = HopfPair.horizontalCircle := by
    rw [h.axis]; exact funext circleTubeCoords_axis
  have hfj : L.framingNumber j = m := by
    refine L.framingNumber_eq_of_hasPushOffLinking j ?_
    obtain ⟨W, hW, hWf, hW0, hW1⟩ := h.axis_framing.symm
    have := HasPushOffLinking.of_family (Γ := fun _ => L.curve j) (W := W) (k := m)
      ((L.smooth j).comp contDiff_snd) hW (fun _ => L.periodic j)
      (fun _ s t hst => (L.eq_imp j j s t hst).2) (fun _ t => L.deriv_ne_zero j t) hWf
      (by rw [hW0, hcj]; exact hasPushOffLinking_frameField_circleTubeCoords hm)
    rwa [hW1] at this
  have harc := fun t : ℝ => fullTwist_arcs (m := m) hm (8 * Int.fract t - 2)
  have hu : ∀ t, Int.fract t ≤ 1 / 2 → Int.fract t ∈ Icc (0 : ℝ) (1 / 2) :=
    fun t ht => ⟨Int.fract_nonneg t, ht⟩
  have hout : ∀ t, 1 / 2 < Int.fract t → L.curve i t ∉ circleTubeTwo ∧
      L'.curve (e i) t = L.curve i t ∧ L'.framing (e i) t = L.framing i t := fun t ht => by
    rw [apply_fract (L.periodic i) t, apply_fract (L'.periodic (e i)) t,
      apply_fract (L.isFraming i).periodic t, apply_fract (L'.isFraming (e i)).periodic t]
    refine ⟨fun hp => ?_, h.outside _ ⟨ht.le, (Int.fract_lt_one t).le⟩⟩
    obtain ⟨x, w, hw, hx⟩ := exists_circleTubeCoords_eq (m := m) hp
    exact h.outside_avoids _ ⟨ht, Int.fract_lt_one t⟩ x w hw hx
  have havoid : ∀ k, k ≠ i → k ≠ j → ∀ t, L.curve k t ∉ circleTubeTwo := fun k hki hkj t hp => by
    obtain ⟨x, w, hw, ht⟩ := exists_circleTubeCoords_eq (m := m) hp
    exact h.avoids k hki hkj t x w hw ht
  have hwi : ∀ t, L.curve i t ∉ twistWall ∧ L'.curve (e i) t ∉ twistWall := fun t => by
    rcases le_or_gt (Int.fract t) (1 / 2) with ht | ht
    · rw [apply_fract (L.periodic i) t, apply_fract (L'.periodic (e i)) t, (h.inside _ (hu t ht)).1,
        (h.inside' _ (hu t ht)).1, ← fullTwist_mem_twistWall_iff (-m), (harc t).1.1,
        ← fullTwist_mem_twistWall_iff (-m) (uncurry _ (farArc _)), (harc t).2.1]
      exact ⟨circleLab_bendPath_notMem_twistWall hm (Or.inl rfl),
        circleLab_bendPath_notMem_twistWall hm (Or.inr rfl)⟩
    · rw [(hout t ht).2.1, and_self]
      exact fun hw => (hout t ht).1 (mem_circleTubeTwo_of_mem_twistWall hw)
  -- the indices of the components that stay
  let n := Fintype.card {k // k ≠ j}
  let ej : Option (Fin n) ≃ Fin L.numComponents :=
    (Equiv.optionCongr (Fintype.equivFin _).symm).trans (Equiv.optionSubtypeNe j)
  have hej : ej none = j := rfl
  have hne : ∀ k, ej (some k) ≠ j := fun k hk => by
    simpa using ej.injective (hk.trans hej.symm)
  have hw : ∀ k t, L.curve (ej (some k)) t ∉ twistWall := fun k t => by
    rcases eq_or_ne (ej (some k)) i with he | he
    · rw [he]; exact (hwi t).1
    · exact fun hc => havoid _ he (hne k) t (mem_circleTubeTwo_of_mem_twistWall hc)
  have hw' : ∀ k t, L'.curve ((ej.trans e) (some k)) t ∉ twistWall := fun k t => by
    rw [Equiv.trans_apply]
    rcases eq_or_ne (ej (some k)) i with he | he
    · rw [he]; exact (hwi t).2
    · rw [(h.others _ he).1]; exact hw k t
  obtain ⟨hoj, hojf⟩ := h.others j h.ne.symm
  have hfj' : L'.framingNumber (e j) = m := by
    refine L'.framingNumber_eq_of_hasPushOffLinking _ ?_
    rw [hoj, hojf, ← hfj]
    exact L.hasPushOffLinking_framingNumber (i := j)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ej (some i₀) = i := by
    cases hq : ej.symm i with
    | none => exact absurd (hej ▸ (ej.symm_apply_eq.1 hq)) h.ne
    | some k => exact ⟨k, (ej.symm_apply_eq.1 hq).symm⟩
  have hne₀ : ∀ k, k ≠ i₀ → ej (some k) ≠ i := fun k hk he =>
    hk (Option.some_injective _ (ej.injective (he.trans hi₀.symm)))
  refine .trans _ _ _ (isFennRourkeEquivalent_fullTwisted hm (hej ▸ hcj) (hej ▸ hfj) hw) <|
    .trans _ _ _ (IsIsotopic.isFennRourkeEquivalent ?_) <| .symm _ _ <|
      isFennRourkeEquivalent_fullTwisted (ej := ej.trans e) hm
        (by rw [Equiv.trans_apply, hej, hoj, hcj]) (by rw [Equiv.trans_apply, hej, hfj']) hw'
  refine isIsotopic_of_bend hm (B := L.fullTwisted (-m) n ej hw)
    (B' := L'.fullTwisted (-m) n (ej.trans e) hw') (Equiv.refl (Fin n)) i₀
    (σ := σ) (by rcases h.sign with rfl | rfl <;> norm_num) (fun k hk => ?_) (fun k hk t => ?_)
    (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨h1, h2⟩ := h.others (ej (some k)) (hne₀ k hk)
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · show fullTwist (-m) (L'.curve (e (ej (some k))) t) = fullTwist (-m) (L.curve (ej (some k)) t)
      rw [h1]
    · show fderiv ℝ (fullTwist (-m)) (L'.curve (e (ej (some k))) t)
        (L'.framing (e (ej (some k))) t) =
          fderiv ℝ (fullTwist (-m)) (L.curve (ej (some k)) t) (L.framing (ej (some k)) t)
      rw [h1, h2]
  · show fullTwist (-m) (L.curve (ej (some k)) t) ∉ _
    rw [fullTwist_mem_circleTubeTwo_iff]
    exact havoid _ (hne₀ k hk) (hne k) t
  · show fullTwist (-m) (L.curve (ej (some i₀)) t) ∉ _ ∧
      fullTwist (-m) (L'.curve (e (ej (some i₀))) t) = fullTwist (-m) (L.curve (ej (some i₀)) t) ∧
      fderiv ℝ (fullTwist (-m)) (L'.curve (e (ej (some i₀))) t) (L'.framing (e (ej (some i₀))) t) =
        fderiv ℝ (fullTwist (-m)) (L.curve (ej (some i₀)) t) (L.framing (ej (some i₀)) t)
    rw [hi₀, fullTwist_mem_circleTubeTwo_iff, (hout t ht).2.1, (hout t ht).2.2]
    exact ⟨(hout t ht).1, rfl, rfl⟩
  · show fullTwist (-m) (L.curve (ej (some i₀)) t) = _ ∧
      fderiv ℝ (fullTwist (-m)) (L.curve (ej (some i₀)) t) (L.framing (ej (some i₀)) t) = _ ∧
      fullTwist (-m) (L'.curve (e (ej (some i₀))) t) = _ ∧
      fderiv ℝ (fullTwist (-m)) (L'.curve (e (ej (some i₀))) t)
        (L'.framing (e (ej (some i₀))) t) = _
    rw [hi₀, apply_fract (L.periodic i) t, apply_fract (L'.periodic (e i)) t,
      apply_fract (L.isFraming i).periodic t, apply_fract (L'.isFraming (e i)).periodic t,
      (h.inside _ (hu t ht)).1, (h.inside _ (hu t ht)).2, (h.inside' _ (hu t ht)).1,
      (h.inside' _ (hu t ht)).2, map_smul, map_smul, (harc t).1.2, (harc t).2.2]
    exact ⟨(harc t).1.1, rfl, (harc t).2.1, rfl⟩

end SpatialFramedLink

/-- Exchanges about the circle of framing number `m = ±1` keep the Fenn–Rourke class. -/
theorem hasTrivialExchanges_circleTubeCoords (hm : m = 1 ∨ m = -1) :
    HasTrivialExchanges (circleTubeCoords 1 1 m) := by
  intro r hr L L' h
  set s := min r (1 / 4)
  have hs : 0 < s := lt_min hr (by norm_num)
  have hs4 : s ≤ 1 / 4 := min_le_right _ _
  obtain ⟨A, A', hA, hA', hAA⟩ :=
    h.exists_shrink (isFrameMap_circleTubeCoords one_pos one_pos) hs (min_le_left _ _)
  set τ := Real.smoothTransition
  have hτ : ∀ u, 0 ≤ τ u ∧ τ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hab : ∀ u, 0 < (1 - τ u) * s + τ u * (1 / 4) ∧ (1 - τ u) * s + τ u * (1 / 4) ≤ 1 / 4 ∧
      0 < (1 - τ u) * s + τ u * 2 := fun u => by
    obtain ⟨h0, h1⟩ := hτ u
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hF : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ =>
      circleTubeCoords ((1 - τ y.1) * s + τ y.1 * (1 / 4)) ((1 - τ y.1) * s + τ y.1 * 2)
          m y.2.1 y.2.2 := by
    have hu : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => τ y.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hw : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => planeSpin m y.2.1 * y.2.2 :=
      (contDiff_planeSpin.comp contDiff_snd.fst).mul contDiff_snd.snd
    have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => (planeSpin m y.2.1 * y.2.2).re :=
      Complex.reCLM.contDiff.comp hw
    have h2 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => (planeSpin m y.2.1 * y.2.2).im :=
      Complex.imCLM.contDiff.comp hw
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [circleTubeCoords, circleLab, -Complex.mul_re,
        -Complex.mul_im] <;> fun_prop
  obtain ⟨B, B', hB, hB', hBB⟩ := SpatialFramedLink.IsTubeExchange.exists_of_family
    (L := A) (L' := A')
    (G := fun u => circleTubeCoords ((1 - τ u) * s + τ u * (1 / 4)) ((1 - τ u) * s + τ u * 2) m)
    hF (fun u x w => by simpa using circleTubeCoords_add_int x 1 w)
    (fun u _ => isEmbeddedNear_circleTubeCoords (hab u).1 (hab u).2.2 (by linarith [(hab u).2.1]))
    (isFrameMap_circleTubeCoords (hab 1).1 (hab 1).2.2)
    (by convert hAA using 1
        funext x w
        simpa [τ, scaledTube] using
          (scaled_circleTubeCoords (a := 1) (b := 1) (m := m) s x w).symm)
  exact .trans _ _ _ (hA.trans hB).isFennRourkeEquivalent <| .trans _ _ _
    (SpatialFramedLink.IsTubeExchange.isFennRourkeEquivalent_circle hm (by simpa [τ] using hBB))
    (.symm _ _ (hA'.trans hB').isFennRourkeEquivalent)

end Canon
