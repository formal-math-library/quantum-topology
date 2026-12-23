/-
The plane maps that parametrise the translates of the graph of a resolved point.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.RadialProfile

/-!
# The plane maps of the translates

The translate by `u` of the graph of a resolved point lives over the outside of a curve about the
origin.  Turning the directions towards the shifted centre and moving radially carries the outside
of the unit circle onto it, the point `conj z` of the circle to `(z - u)⁻¹`; the maps are the
identity from radius `3` on.

## Main results

* `FarTopology.Rank.Base.pushPlane_spec`, `pullPlane_spec`: inverse maps.
* `FarTopology.Rank.Base.pushPlane_conj`: the value on the circle.
-/

open Metric Set
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Rank.Base

/-- The weight of the turn of the directions: `1` on the unit circle, `0` from radius `3` on. -/
def turnWeight (r : ℝ) : ℝ := min 1 (max 0 ((3 - r) / 2))

/-- The weight lies between zero and one. -/
theorem turnWeight_mem (r : ℝ) : turnWeight r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- The weighted shift stays in the disc of radius one half. -/
theorem norm_turnWeight_mul_lt {u : ℂ} (hu : ‖u‖ < 1 / 2) (r : ℝ) :
    ‖(turnWeight r : ℂ) * u‖ < 1 / 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (turnWeight_mem r).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (turnWeight_mem r).2).trans_lt hu

/-- The direction seen from the shifted centre. -/
def aim (u ω : ℂ) : ℂ := conj ω / ‖ω‖ - turnWeight ‖ω‖ * u

/-- The conjugate direction is a unit. -/
theorem norm_conj_div {ω : ℂ} (hω : ω ≠ 0) : ‖conj ω / (‖ω‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 hω)]

/-- The direction seen from a shifted centre in the disc of radius one half is not zero. -/
theorem aim_ne_zero {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (hω : ω ≠ 0) : aim u ω ≠ 0 := fun h => by
  have h' := sub_eq_zero.1 h
  have := norm_turnWeight_mul_lt hu ‖ω‖
  rw [← h', norm_conj_div hω] at this
  norm_num at this

/-- Turning the directions towards a shifted centre, at constant radius. -/
def turnPhase (u ω : ℂ) : ℂ := (‖ω‖ : ℂ) * (conj (aim u ω) / ‖aim u ω‖)

/-- Turning the directions back. -/
def backPhase (u ω : ℂ) : ℂ :=
  (‖ω‖ : ℂ) * conj (conj ω / ‖ω‖ * (reach (turnWeight ‖ω‖ * u * ω / ‖ω‖) : ℂ) +
    turnWeight ‖ω‖ * u)

/-- Turning keeps the radius. -/
theorem norm_turnPhase {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (hω : ω ≠ 0) : ‖turnPhase u ω‖ = ‖ω‖ := by
  rw [turnPhase, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
    norm_norm, norm_norm, div_self (norm_ne_zero_iff.2 (aim_ne_zero hu hω)), mul_one]

/-- Turning back keeps the radius. -/
theorem norm_backPhase {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (hω : ω ≠ 0) : ‖backPhase u ω‖ = ‖ω‖ := by
  have hn : (‖ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hω)
  set v := (turnWeight ‖ω‖ : ℂ) * u * ω / ‖ω‖ with hv_def
  have hv : ‖v‖ < 1 / 2 :=
    (norm_mul_div_norm (u := (turnWeight ‖ω‖ : ℂ) * u) hω).trans_lt (norm_turnWeight_mul_lt hu _)
  have h1 : ‖(reach v : ℂ) + v‖ = 1 :=
    (norm_add_eq_one_iff hv (by linarith [(reach_mem hv).1])).2 rfl
  have e : conj ω / ‖ω‖ * (reach v : ℂ) + turnWeight ‖ω‖ * u =
      conj ω / ‖ω‖ * ((reach v : ℂ) + v) := by
    rw [mul_add, hv_def]
    congr 1
    field_simp
    rw [show (turnWeight ‖ω‖ : ℂ) * u * conj ω * ω = turnWeight ‖ω‖ * u * (ω * conj ω) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [backPhase, e, norm_mul, Complex.norm_conj, norm_mul, h1, norm_conj_div hω,
    Complex.norm_real, norm_norm]
  ring

/-- Turning back undoes the turn. -/
theorem backPhase_turnPhase {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (hω : ω ≠ 0) :
    backPhase u (turnPhase u ω) = ω := by
  have hb := aim_ne_zero hu hω
  have hn : (‖ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hω)
  have hn' : (‖aim u ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)
  set b := aim u ω with hb_def
  set s := (turnWeight ‖ω‖ : ℂ) * u with hs
  have e1 : conj (turnPhase u ω) / (‖turnPhase u ω‖ : ℂ) = b / ‖b‖ := by
    rw [norm_turnPhase hu hω, turnPhase, map_mul, map_div₀, Complex.conj_ofReal,
      Complex.conj_ofReal,
      Complex.conj_conj, mul_div_cancel_left₀ _ hn]
  have e2 : s * turnPhase u ω / (‖turnPhase u ω‖ : ℂ) = s * (conj b / ‖b‖) := by
    rw [norm_turnPhase hu hω, turnPhase, mul_left_comm, mul_div_cancel_left₀ _ hn]
  have hv : ‖s * (conj b / ‖b‖)‖ < 1 / 2 := by
    rw [norm_mul, norm_conj_div hb, mul_one]
    exact norm_turnWeight_mul_lt hu _
  have key : ‖b‖ = reach (s * (conj b / ‖b‖)) := by
    refine (norm_add_eq_one_iff hv (norm_nonneg b)).1 ?_
    have e : (‖b‖ : ℂ) + s * (conj b / ‖b‖) = (b + s) * (conj b / ‖b‖) := by
      rw [add_mul]
      congr 1
      rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp
    rw [e, norm_mul, norm_conj_div hb, mul_one, hb_def, aim, hs, sub_add_cancel, norm_conj_div hω]
  rw [backPhase, norm_turnPhase hu hω]
  rw [norm_turnPhase hu hω] at e1 e2
  rw [e1, e2, ← key, div_mul_cancel₀ _ hn', hb_def, aim, sub_add_cancel, map_div₀,
    Complex.conj_conj, Complex.conj_ofReal, mul_div_cancel₀ _ hn]

/-- Turning undoes the turn back. -/
theorem turnPhase_backPhase {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (hω : ω ≠ 0) :
    turnPhase u (backPhase u ω) = ω := by
  have hn : (‖ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hω)
  set t := reach (turnWeight ‖ω‖ * u * ω / ‖ω‖) with ht
  have hv := (norm_mul_div_norm (u := (turnWeight ‖ω‖ : ℂ) * u) hω).trans_lt
    (norm_turnWeight_mul_lt hu _)
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (reach_mem hv).1
  have e : aim u (backPhase u ω) = conj ω / ‖ω‖ * (t : ℂ) := by
    rw [aim, norm_backPhase hu hω, backPhase, map_mul, Complex.conj_ofReal, Complex.conj_conj,
      mul_div_cancel_left₀ _ hn, ← ht, add_sub_cancel_right]
  rw [turnPhase, norm_backPhase hu hω, e, norm_mul, norm_conj_div hω, one_mul, Complex.norm_real,
    Real.norm_of_nonneg ht0.le, map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal,
    Complex.conj_ofReal, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 ht0.ne'),
    mul_div_cancel₀ _ hn]

/-- The plane map from the model domain onto the domain of the translate by `u`. -/
def pushPlane (u ω : ℂ) : ℂ := radialShift 1 (edgeRadius u (turnPhase u ω)) (turnPhase u ω)

/-- The plane map from the domain of the translate by `u` onto the model domain. -/
def pullPlane (u ω : ℂ) : ℂ := backPhase u (radialShift (edgeRadius u ω) 1 ω)

/-- A turned point is off the origin. -/
theorem turnPhase_ne_zero {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (hω : ω ≠ 0) : turnPhase u ω ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_turnPhase hu hω]; exact norm_ne_zero_iff.2 hω)

/-- The push lands outside the edge of the translate, and the pull undoes it. -/
theorem pushPlane_spec {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (h1 : 1 ≤ ‖ω‖) :
    pushPlane u ω ≠ 0 ∧ edgeRadius u (pushPlane u ω) ≤ ‖pushPlane u ω‖ ∧
      pullPlane u (pushPlane u ω) = ω := by
  have hω : ω ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
  have hω' := turnPhase_ne_zero hu hω
  have h1' : 1 ≤ ‖turnPhase u ω‖ := by rwa [norm_turnPhase hu hω]
  obtain ⟨hl, hh⟩ := edgeRadius_mem hu hω'
  have hb : 0 < edgeRadius u (turnPhase u ω) := by linarith
  have h3 : edgeRadius u (turnPhase u ω) < 3 := by linarith
  have hle := le_norm_radialShift (by norm_num) hb h3 hω' h1'
  have hedge := radialShift_edge (u := u) (by norm_num : (1 : ℝ) < 3) hb hω' h1'
  refine ⟨norm_pos_iff.1 (hb.trans_le hle), by rw [pushPlane, hedge]; exact hle, ?_⟩
  rw [pullPlane, pushPlane, hedge, radialShift_radialShift (by norm_num) hb h3 hω' h1',
    backPhase_turnPhase hu hω]

/-- The pull lands outside the unit circle, and the push undoes it. -/
theorem pullPlane_spec {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (hω : ω ≠ 0)
    (hle : edgeRadius u ω ≤ ‖ω‖) : 1 ≤ ‖pullPlane u ω‖ ∧ pushPlane u (pullPlane u ω) = ω := by
  obtain ⟨hl, hh⟩ := edgeRadius_mem hu hω
  have h3 : edgeRadius u ω < 3 := by linarith
  have h1 := le_norm_radialShift h3 one_pos (by norm_num) hω hle
  have hne := norm_pos_iff.1 (one_pos.trans_le h1)
  refine ⟨by rwa [pullPlane, norm_backPhase hu hne], ?_⟩
  rw [pushPlane, pullPlane, turnPhase_backPhase hu hne, radialShift_edge h3 one_pos hω hle,
    radialShift_radialShift h3 one_pos (by norm_num) hω hle]

/-- The push fixes the points of norm at least three. -/
theorem pushPlane_of_three_le {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (h : 3 ≤ ‖ω‖) : pushPlane u ω = ω := by
  have hω : ω ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h)
  rw [pushPlane, radialShift_of_three_le _ _ (by rwa [norm_turnPhase hu hω]), turnPhase, aim,
    turnWeight, max_eq_left (by linarith), min_eq_right zero_le_one, Complex.ofReal_zero, zero_mul,
    sub_zero, norm_conj_div hω, Complex.ofReal_one, div_one, map_div₀, Complex.conj_conj,
    Complex.conj_ofReal, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hω))]

/-- The pull fixes the points of norm at least three. -/
theorem pullPlane_of_three_le {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (h : 3 ≤ ‖ω‖) : pullPlane u ω = ω := by
  have hω : ω ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h)
  have h1 : (1 : ℝ) ≤ ‖ω‖ := le_trans (by norm_num) h
  have e := (pushPlane_spec hu h1).2.2
  rwa [pushPlane_of_three_le hu h] at e

/-- On the circle the push is the inversion about the shifted centre. -/
theorem pushPlane_conj {u : ℂ} (hu : ‖u‖ < 1 / 2) {z : ℂ} (hz : ‖z‖ = 1) :
    pushPlane u (conj z) = (z - u)⁻¹ := by
  set c := z - u with hc
  have hz0 : conj z ≠ 0 := norm_ne_zero_iff.1 (by rw [Complex.norm_conj, hz]; exact one_ne_zero)
  have hn₁ : 1 / 2 < ‖c‖ := by linarith [norm_sub_norm_le z u]
  have hn₂ : ‖c‖ < 3 / 2 := by linarith [norm_sub_le z u]
  have hpos : 0 < ‖c‖ := by linarith
  have haim : aim u (conj z) = c := by
    rw [aim, Complex.norm_conj, hz, Complex.conj_conj, turnWeight]
    norm_num
    rfl
  have hT : turnPhase u (conj z) = (‖c‖ : ℂ) * c⁻¹ := by
    rw [turnPhase, haim, Complex.norm_conj, hz, Complex.inv_def, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  have hi0 : c⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.1 hpos)
  have hgraph : graphFun c⁻¹ = c := by
    rw [graphFun_eq_inv (by rw [norm_inv, le_inv_comm₀ (by norm_num) hpos]; linarith)
      (by rw [norm_inv, inv_le_comm₀ hpos (by norm_num)]; linarith), inv_inv]
  have hedge : edgeRadius u c⁻¹ = ‖c⁻¹‖ := by
    refine ((norm_graph_eq_one_iff hu hi0).1 ?_).symm
    rw [hgraph, hc, sub_add_cancel, hz]
  have hnT : ‖turnPhase u (conj z)‖ = 1 := by rw [norm_turnPhase hu hz0, Complex.norm_conj, hz]
  rw [pushPlane, radialShift, hnT, hT, edgeRadius_smul hpos, hedge, ← mul_assoc, norm_inv]
  norm_num
  field_simp [(norm_pos_iff.1 hpos), Complex.ofReal_ne_zero.2 hpos.ne']

/-- The weighted shift is continuous in the shift and the point. -/
theorem continuous_turnWeight_mul :
    Continuous fun p : ℂ × ℂ => (turnWeight ‖p.2‖ : ℂ) * p.1 := by
  unfold turnWeight
  fun_prop

/-- The direction is continuous off the origin. -/
theorem continuousOn_aim : ContinuousOn (fun p : ℂ × ℂ => aim p.1 p.2) {p | p.2 ≠ 0} := by
  have hn : Continuous fun p : ℂ × ℂ => (‖p.2‖ : ℂ) :=
    Complex.continuous_ofReal.comp continuous_snd.norm
  have hq := ((Complex.continuous_conj.comp (continuous_snd (X := ℂ) (Y := ℂ))).continuousOn
    (s := {p : ℂ × ℂ | p.2 ≠ 0})).div hn.continuousOn
    fun p hp => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)
  exact hq.sub continuous_turnWeight_mul.continuousOn

/-- The turn is continuous off the origin for small shifts. -/
theorem continuousOn_turnPhase :
    ContinuousOn (fun p : ℂ × ℂ => turnPhase p.1 p.2) {p | ‖p.1‖ < 1 / 2 ∧ p.2 ≠ 0} := by
  set S := {p : ℂ × ℂ | ‖p.1‖ < 1 / 2 ∧ p.2 ≠ 0}
  have hn : Continuous fun p : ℂ × ℂ => (‖p.2‖ : ℂ) :=
    Complex.continuous_ofReal.comp continuous_snd.norm
  have haim : ContinuousOn (fun p : ℂ × ℂ => aim p.1 p.2) S :=
    continuousOn_aim.mono fun p hp => hp.2
  have h1 : ContinuousOn (fun p : ℂ × ℂ => conj (aim p.1 p.2)) S :=
    Complex.continuous_conj.comp_continuousOn haim
  have h2 : ContinuousOn (fun p : ℂ × ℂ => (‖aim p.1 p.2‖ : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn haim.norm
  have h3 := h1.div h2 fun p hp =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (aim_ne_zero hp.1 hp.2))
  exact hn.continuousOn.mul h3

/-- The turn back is continuous off the origin. -/
theorem continuousOn_backPhase :
    ContinuousOn (fun p : ℂ × ℂ => backPhase p.1 p.2) {p | p.2 ≠ 0} := by
  set S := {p : ℂ × ℂ | p.2 ≠ 0}
  have hn : Continuous fun p : ℂ × ℂ => (‖p.2‖ : ℂ) :=
    Complex.continuous_ofReal.comp continuous_snd.norm
  have hne : ∀ p ∈ S, (‖p.2‖ : ℂ) ≠ 0 := fun p hp =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)
  have hreach : Continuous reach := by
    unfold reach
    exact ((continuous_const.sub (Complex.continuous_im.pow 2)).sqrt).sub Complex.continuous_re
  have h1 : ContinuousOn (fun p : ℂ × ℂ => conj p.2 / (‖p.2‖ : ℂ)) S :=
    (Complex.continuous_conj.comp continuous_snd).continuousOn.div hn.continuousOn hne
  have h2 : ContinuousOn (fun p : ℂ × ℂ =>
      (turnWeight ‖p.2‖ : ℂ) * p.1 * p.2 / (‖p.2‖ : ℂ)) S :=
    (continuous_turnWeight_mul.mul continuous_snd).continuousOn.div hn.continuousOn hne
  have h3 : ContinuousOn (fun p : ℂ × ℂ =>
      (reach ((turnWeight ‖p.2‖ : ℂ) * p.1 * p.2 / (‖p.2‖ : ℂ)) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (hreach.comp_continuousOn h2)
  exact hn.continuousOn.mul (Complex.continuous_conj.comp_continuousOn
    ((h1.mul h3).add continuous_turnWeight_mul.continuousOn))

/-- The push is continuous outside the unit circle for small shifts. -/
theorem continuousOn_pushPlane :
    ContinuousOn (fun p : ℂ × ℂ => pushPlane p.1 p.2) {p | ‖p.1‖ < 1 / 2 ∧ 1 ≤ ‖p.2‖} := by
  set S := {p : ℂ × ℂ | ‖p.1‖ < 1 / 2 ∧ 1 ≤ ‖p.2‖}
  have h0 : ∀ p ∈ S, p.2 ≠ 0 := fun p hp => norm_pos_iff.1 (one_pos.trans_le hp.2)
  have hT : ContinuousOn (fun p : ℂ × ℂ => turnPhase p.1 p.2) S :=
    continuousOn_turnPhase.mono fun p hp => ⟨hp.1, h0 p hp⟩
  have hE : ContinuousOn (fun p : ℂ × ℂ => edgeRadius p.1 (turnPhase p.1 p.2)) S :=
    continuousOn_edgeRadius.comp (f := fun p : ℂ × ℂ => (p.1, turnPhase p.1 p.2))
      (continuousOn_fst.prodMk hT) fun p hp => ⟨hp.1, turnPhase_ne_zero hp.1 (h0 p hp)⟩
  exact continuousOn_radialShift.comp
    (f := fun p : ℂ × ℂ => ((1, edgeRadius p.1 (turnPhase p.1 p.2)), turnPhase p.1 p.2))
    ((continuousOn_const.prodMk hE).prodMk hT)
    fun p hp => ⟨by show (1 : ℝ) < 3; norm_num, turnPhase_ne_zero hp.1 (h0 p hp)⟩

/-- The pull is continuous outside the edges for small shifts. -/
theorem continuousOn_pullPlane :
    ContinuousOn (fun p : ℂ × ℂ => pullPlane p.1 p.2)
      {p | ‖p.1‖ < 1 / 2 ∧ p.2 ≠ 0 ∧ edgeRadius p.1 p.2 ≤ ‖p.2‖} := by
  set S := {p : ℂ × ℂ | ‖p.1‖ < 1 / 2 ∧ p.2 ≠ 0 ∧ edgeRadius p.1 p.2 ≤ ‖p.2‖}
  have h3 : ∀ p ∈ S, edgeRadius p.1 p.2 < 3 := fun p hp => by
    linarith [(edgeRadius_mem hp.1 hp.2.1).2]
  have hY : ContinuousOn (fun p : ℂ × ℂ => radialShift (edgeRadius p.1 p.2) 1 p.2) S :=
    continuousOn_radialShift.comp (f := fun p : ℂ × ℂ => ((edgeRadius p.1 p.2, 1), p.2))
      (((continuousOn_edgeRadius.mono fun p hp => ⟨hp.1, hp.2.1⟩).prodMk continuousOn_const).prodMk
        continuous_snd.continuousOn) fun p hp => ⟨h3 p hp, hp.2.1⟩
  exact continuousOn_backPhase.comp
    (f := fun p : ℂ × ℂ => (p.1, radialShift (edgeRadius p.1 p.2) 1 p.2))
    (continuousOn_fst.prodMk hY) fun p hp => norm_pos_iff.1 (one_pos.trans_le
      (le_norm_radialShift (h3 p hp) one_pos (by norm_num) hp.2.1 hp.2.2))

end FarTopology.Rank.Base

end
