import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.CrossingSigns

/-!
# The crossings with the meridians

The meridian of a letter meets the spots in five of them, one for each role, in the order of the
code. A piece or a component passes such a spot at the parameter that the spot tells, running along
the first handle coordinate in the direction that gives the sign of the code.

## Main definitions

* `Canon.SurgeryDiagram.crossingSpot`: the five spots;
* `Canon.SurgeryDiagram.lowerParam`: their places on the meridian.

## Main results

* `Canon.SurgeryDiagram.eq_crossingSpot_of_meridian`: there are no other crossings;
* `Canon.SurgeryDiagram.pairwise_lowerParam`: their order on the meridian;
* `Canon.SurgeryDiagram.exists_local_pieceLoop`, `Canon.SurgeryDiagram.exists_local_trackLoop`: the
  upper circles at a crossing.
-/

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace Canon.SurgeryDiagram

open BraidSurgery (Role tunnel stop pieceSteps overPos underPos flow isPositiveRole meridianRoles)

variable {n : ℕ} (w : BraidWord (n + 1))

/-- The spot of a crossing with the meridian of a letter. -/
def crossingSpot (t : Fin (codeWord w).length) (r : Role) : Spot w := .handle t (some r) 0

/-- The height of the crossing of a role on the meridian, in the second handle coordinate. -/
def crossingLevel (t : Fin (codeWord w).length) (r : Role) : ℝ :=
  roleLevel (handleSign (codeWord w) t) r

theorem abs_crossingLevel_lt (t : Fin (codeWord w).length) (r : Role) :
    |crossingLevel w t r| < 3 / 5 ∧ crossingLevel w t r ^ 2 ≤ 3 / 10 := by
  have h : crossingLevel w t r ^ 2 ≤ 3 / 10 := by
    have h2 := handleSign_sq (codeWord w) t
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 10 by norm_num)
    cases r <;> simp only [crossingLevel, roleLevel, sideSign, mul_pow, neg_sq, h2, h3] <;> norm_num
  refine ⟨?_, h⟩
  rw [← abs_of_pos (show (0 : ℝ) < 3 / 5 by norm_num)]
  exact sq_lt_sq.1 (by linarith)

variable [NeZero w.length]

/-- The meridian meets no other spots. -/
theorem eq_crossingSpot_of_meridian {t : Fin (codeWord w).length} {θ : ℝ} {S : Spot w}
    (hS : S.IsValid w) (e : S.point w = stripPoint w (toStrip w (t : ℕ) (meridianLoop w t θ))) :
    ∃ r, S = crossingSpot w t r ∧ meridianLoop w t θ = (0, crossingLevel w t r, 0) := by
  cases S with
  | lane t' q r u => exact absurd e (Spot.point_lane_ne_box hS (inBox_meridianLoop w t θ))
  | handle t' ro p =>
    obtain ⟨rfl, hP⟩ := Spot.box_inj hS (inBox_meridianLoop w t θ) e
    set ε := handleSign (codeWord w) t'
    have hX : (modelPoint ε ro p).1 = 0 := by rw [hP]; exact (sq_meridianLoop_le w t' θ).1
    rcases ro with - | r
    · exfalso
      set z := RegularFunction.unitLoop (ε * θ + meridianStart w t')
      have h1 := overHeight_add_sq p
      have h2 := three_halves_le_overLevel (p ^ 2)
      have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans (norm_unitLoop _).le)
      have hy : (meridianDisc z).2.2 + (meridianDisc z).2.1 ^ 2 = (1 + z.re) / 4 := by
        simp [meridianDisc]
      change ((0 : ℝ), p, overHeight p) = meridianDisc z at hP
      rw [← hP] at hy
      change overHeight p + p ^ 2 = _ at hy
      linarith [hre.2]
    · have hp : p = 0 := by
        cases r
        · exact capX_eq_zero_iff.1 hX
        · exact capX_eq_zero_iff.1 hX
        all_goals exact hX
      subst hp
      exact ⟨r, rfl, by rw [← hP, modelPoint_zero]; rfl⟩

/-- The parameter of a crossing on its meridian. -/
def lowerParam (t : Fin (codeWord w).length) (r : Role) : ℝ :=
  Int.fract (handleSign (codeWord w) t *
    (meridianTime (crossingLevel w t r) - meridianStart w t))

omit [NeZero w.length] in
theorem meridianLoop_eq_iff (t : Fin (codeWord w).length) (r : Role) (θ : ℝ) :
    meridianLoop w t θ = (0, crossingLevel w t r, 0) ↔ Int.fract θ = lowerParam w t r := by
  obtain ⟨-, hm⟩ := meridian_zero_height (abs_crossingLevel_lt w t r).1.le
  set ε := handleSign (codeWord w) t
  have hε := handleSign_sq (codeWord w) t
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (z : ℝ) = ε := by
    simp only [ε, handleSign]
    split_ifs
    exacts [⟨1, Int.cast_one⟩, ⟨-1, by simp⟩]
  rw [lowerParam, Int.fract_eq_fract, meridianLoop, ← hm]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := RegularFunction.unitLoop_injective_mod (injective_meridianDisc h)
    refine ⟨-(z * j), ?_⟩
    push_cast
    rw [hz]
    linear_combination -ε * hj - θ * hε
  · rintro ⟨j, hj⟩
    congr 1
    rw [show ε * θ + meridianStart w t =
      meridianTime (crossingLevel w t r) + (z * j : ℤ) * (1 : ℝ) by
      push_cast
      rw [hz]
      linear_combination ε * hj + (meridianTime (crossingLevel w t r) - meridianStart w t) * hε]
    exact RegularFunction.periodic_unitLoop.int_mul _ _

omit [NeZero w.length] in
theorem lowerParam_mem (t : Fin (codeWord w).length) (r : Role) :
    lowerParam w t r ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

omit [NeZero w.length] in
/-- The five crossings follow the meridian in the order of the code. -/
theorem pairwise_lowerParam (t : Fin (codeWord w).length) :
    (meridianRoles ((codeWord w).get t).2).Pairwise
      fun r r' => lowerParam w t r < lowerParam w t r' := by
  have hmem : ∀ {x : ℝ}, |x| < 3 / 5 → x ∈ Icc (-(3 / 5) : ℝ) (3 / 5) := fun h =>
    ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
  have hT : ∀ {x : ℝ}, |x| < 3 / 5 → meridianTime x ∈ Ioo (0 : ℝ) 1 := fun h =>
    (meridian_zero_height h.le).1
  have hq : |√(3 / 10 : ℝ)| < 3 / 5 ∧ 1 / 2 < √(3 / 10 : ℝ) := by
    refine ⟨?_, Real.lt_sqrt (by norm_num) |>.2 (by norm_num)⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' (by norm_num)]
    norm_num
  have mono : ∀ {x y : ℝ}, |x| < 3 / 5 → |y| < 3 / 5 → x < y → meridianTime x < meridianTime y :=
    fun hx hy h => strictMonoOn_meridianTime (hmem hx) (hmem hy) h
  set q := √(3 / 10 : ℝ) with hq'
  obtain ⟨hq1, hq2⟩ := hq
  have hnq : |-q| < 3 / 5 := by rwa [abs_neg]
  have h8 : |(1 / 8 : ℝ)| < 3 / 5 ∧ |(-1 / 8 : ℝ)| < 3 / 5 ∧ |(0 : ℝ)| < 3 / 5 := by norm_num
  obtain ⟨h8, hn8, h0⟩ := h8
  have e1 := mono hnq hn8 (by linarith)
  have e2 := mono hn8 h0 (by norm_num)
  have e3 := mono h0 h8 (by norm_num)
  have e4 := mono h8 hq1 (by linarith)
  obtain ⟨a1, b1⟩ := hT hnq
  obtain ⟨a5, b5⟩ := hT hq1
  have hneg : ∀ {x : ℝ}, -1 < x → x < 0 → Int.fract x = x + 1 := fun h1 h2 =>
    Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by push_cast; ring⟩
  cases hb : ((codeWord w).get t).2
  · have hε : handleSign (codeWord w) t = -1 := by
      rw [handleSign, if_neg (by rw [hb]; simp)]
    have hs : meridianStart w t = meridianTime (-q) := by rw [meridianStart, hε, neg_one_mul]
    have hv : ∀ r, lowerParam w t r = Int.fract (meridianTime (-q) -
        meridianTime (roleLevel (-1) r)) := fun r => by
      rw [lowerParam, crossingLevel, hε, hs]
      congr 1
      ring
    have v1 : lowerParam w t .old = 0 := by rw [hv]; simp [roleLevel, hq']
    have v2 : lowerParam w t .new = meridianTime (-q) - meridianTime q + 1 := by
      rw [hv]; simp only [roleLevel, neg_one_mul, neg_neg, ← hq']
      exact hneg (by linarith) (by linarith)
    have v3 : lowerParam w t .left = meridianTime (-q) - meridianTime (1 / 8) + 1 := by
      rw [hv]; simp only [roleLevel, sideSign]
      exact hneg (by linarith) (by linarith)
    have v4 : lowerParam w t .centre = meridianTime (-q) - meridianTime 0 + 1 := by
      rw [hv]; simp only [roleLevel, sideSign, zero_div]
      exact hneg (by linarith) (by linarith)
    have v5 : lowerParam w t .right = meridianTime (-q) - meridianTime (-1 / 8) + 1 := by
      rw [hv]; simp only [roleLevel, sideSign]
      exact hneg (by linarith) (by linarith)
    simp only [meridianRoles, cond_false, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, List.Pairwise.nil,
      and_true, v1, v2, v3, v4, v5]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩  <;> linarith
  · have hε : handleSign (codeWord w) t = 1 := by rw [handleSign, if_pos hb]
    have hs : meridianStart w t = meridianTime q := by rw [meridianStart, hε, one_mul]
    have hv : ∀ r, lowerParam w t r = Int.fract (meridianTime (roleLevel 1 r) -
        meridianTime q) := fun r => by
      rw [lowerParam, crossingLevel, hε, hs, one_mul]
    have v1 : lowerParam w t .old = 0 := by rw [hv]; simp [roleLevel, hq']
    have v2 : lowerParam w t .new = meridianTime (-q) - meridianTime q + 1 := by
      rw [hv]; simp only [roleLevel, one_mul, ← hq']
      exact hneg (by linarith) (by linarith)
    have v3 : lowerParam w t .right = meridianTime (-1 / 8) - meridianTime q + 1 := by
      rw [hv]; simp only [roleLevel, sideSign]
      exact hneg (by linarith) (by linarith)
    have v4 : lowerParam w t .centre = meridianTime 0 - meridianTime q + 1 := by
      rw [hv]; simp only [roleLevel, sideSign, zero_div]
      exact hneg (by linarith) (by linarith)
    have v5 : lowerParam w t .left = meridianTime (1 / 8) - meridianTime q + 1 := by
      rw [hv]; simp only [roleLevel, sideSign]
      exact hneg (by linarith) (by linarith)
    simp only [meridianRoles, cond_true, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, List.Pairwise.nil,
      and_true, v1, v2, v3, v4, v5]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- At a handle under it a line of a piece runs on the handle. -/
theorem stripPoint_pieceSide_handle {t t' : Fin (codeWord w).length} {j : ℕ}
    (e : (flow (codeWord w) ^ j) (tunnel (codeWord w) t') = (t, underPos (codeWord w) t))
    {r : Role} (hr : IsLine r) {τ : ℝ} (hτ : |τ| ≤ 8) :
    stripPoint w (pieceSide w t' (sideSign r) (64 * (j : ℝ) + τ)) =
      stripPoint w (toStrip w (t : ℕ)
        (τ + handleSign (codeWord w) t * sideSign r / 8, sideSign r / 8, 0)) := by
  have hplace := placeAt_pieceStrand w t' j
  rw [e] at hplace
  have hcode : codeStep w ((t' : ℕ) + (j : ℤ)) = t := by
    rw [← placeAt_fst w (pieceStrand w t'), hplace]
  have hu : 1 / 2 + handleScale * τ ∈ Icc (0 : ℝ) 1 := by
    rw [abs_le] at hτ
    norm_num [handleScale]
    constructor <;> linarith
  have h := Spot.point_ofHandle (w := w) (t := t) (q := underPos (codeWord w) t) (r := r)
    (.inr ⟨rfl, hr⟩) hτ
  simp only [Spot.handleCurve, if_neg (BraidSurgery.underPos_ne_overPos (v := codeWord w) t),
    modelPoint_line _ hr] at h
  rw [h, pieceSide, show ((t' : ℕ) : ℝ) + 1 / 2 + handleScale * (64 * (j : ℝ) + τ) =
    (((t' : ℕ) + (j : ℤ) : ℤ) : ℝ) + (1 / 2 + handleScale * τ) by
      simp only [handleScale]; push_cast; ring,
    strandsOf_laneOf w _ _ hu, hplace, hcode, stripPoint_step, hcode]
  rfl

/-- A piece at a crossing: the parameter, and the curve in handle coordinates with its speed. -/
theorem exists_local_pieceLoop {t t' : Fin (codeWord w).length} {r : Role} {ρ : ℝ}
    (h : IsPieceSpot w t' (crossingSpot w t r) ρ) :
    ∃ (c : ℝ → ℝ × ℝ × ℝ) (e : ℝ),
      (fun s => stripPoint w (pieceLoop w t' s)) =ᶠ[𝓝 ρ]
        (fun s => stripPoint w (toStrip w (t : ℕ) (c s))) ∧
      c ρ = (0, crossingLevel w t r, 0) ∧ HasDerivAt c (e, 0, 0) ρ ∧ e ≠ 0 ∧
      (0 < handleSign (codeWord w) t * e ↔ isPositiveRole ((codeWord w).get t).2 r = true) := by
  have hN := sixtyFour_le_pieceSpan w t'
  obtain ⟨h0, h1⟩ := sign_bounds w t'
  rw [abs_le] at h0 h1
  have hR : stopParam w t' = pieceSpan w t' - 2 + (stopSign w t' - startSign w t') / 8 := rfl
  rcases h with ⟨hr, ht, hp⟩ | ⟨hr, ht, hp⟩ | ⟨j, r', hr, hj0, hjK, e, hρ⟩
  · obtain rfl := Option.some.inj hr
    subst ht
    have hρ0 : ρ = 0 := (mul_eq_zero.1 hp.symm).resolve_left (handleSign_ne_zero _ _)
    subst hρ0
    refine ⟨fun s => capCurve (-startSign w t) (startSign w t * s),
      startSign w t * (48 / 5), ?_, ?_, ?_,
      mul_ne_zero (handleSign_ne_zero _ _) (by norm_num), ?_⟩
    · filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
        with s hs
      rw [(pieceLoop_cases w t s).1 ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      rfl
    · simp [capCurve_zero, crossingLevel, roleLevel, startSign]
    · exact ((hasDerivAt_capCurve_zero (s := -startSign w t)).scomp_of_eq (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).const_mul (startSign w t)) (by simp)).congr_deriv (by simp)
    · rw [startSign, ← mul_assoc, ← sq, handleSign_sq]
      simp [isPositiveRole]
  · obtain rfl := Option.some.inj hr
    subst ht
    have hρ0 : ρ = stopParam w t' := by
      have := (mul_eq_zero.1 (neg_eq_zero.1 hp.symm)).resolve_left (handleSign_ne_zero _ _)
      linarith
    subst hρ0
    refine ⟨fun s => capCurve (stopSign w t') (-(stopSign w t' * (s - stopParam w t'))),
      -(stopSign w t' * (48 / 5)), ?_, ?_, ?_,
      neg_ne_zero.2 (mul_ne_zero (handleSign_ne_zero _ _) (by norm_num)), ?_⟩
    · filter_upwards [Ioo_mem_nhds (show stopParam w t' - 1 < stopParam w t' by linarith)
        (show stopParam w t' < stopParam w t' + 1 by linarith)] with s hs
      rw [(pieceLoop_cases w t' s).2.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩, capStop,
        stripPoint_toStrip, codeStep_stop]
    · simp [capCurve_zero, crossingLevel, roleLevel, stopSign]
    · exact ((hasDerivAt_capCurve_zero (s := stopSign w t')).scomp_of_eq (stopParam w t')
        ((((hasDerivAt_id' (stopParam w t')).sub_const (stopParam w t')).const_mul
          (stopSign w t')).neg) (by simp)).congr_deriv (by simp)
    · rw [stopSign, mul_neg, ← mul_assoc, ← sq, handleSign_sq]
      norm_num [isPositiveRole]
  · obtain rfl := Option.some.inj hr
    have hε := abs_le.1 (abs_handleSign (codeWord w) t).le
    have hspan : pieceSpan w t' = 64 * (pieceSteps (codeWord w) t' : ℝ) := rfl
    have hjK' : (j : ℝ) + 1 ≤ pieceSteps (codeWord w) t' := by exact_mod_cast hjK
    have hj0' : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    rcases hρ with ⟨rfl, hρ⟩ | ⟨rfl, hρ⟩
    · simp only [sideSign, mul_one, add_zero] at hρ
      refine ⟨fun s => (forthTime w t' s - 64 * j + handleSign (codeWord w) t * 1 / 8, 1 / 8, 0),
        1, ?_, ?_, ?_, one_ne_zero, ?_⟩
      · filter_upwards [Ioo_mem_nhds (show ρ - 1 < ρ by linarith) (show ρ < ρ + 1 by linarith)]
          with s hs
        have hρ' := hρ
        unfold forthTime at hρ'
        rw [(pieceLoop_cases w t' s).2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩]
        have h := stripPoint_pieceSide_handle w e (r := .left) (.inl rfl)
          (τ := forthTime w t' s - 64 * j) (by
            rw [abs_le]; unfold forthTime; constructor <;> linarith [hs.1, hs.2])
        simpa [sideSign] using h
      · simp only [hρ, crossingLevel, roleLevel, sideSign, Prod.mk.injEq, and_true]
        ring
      · exact (((((hasDerivAt_id' ρ).add_const _).add_const _).sub_const _).add_const _).prodMk
          ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
      · rw [mul_one, isPositiveRole]
        rw [handleSign]
        cases ((codeWord w).get t).2 <;> simp
    · simp only [sideSign, mul_neg, mul_one, add_zero] at hρ
      refine ⟨fun s => (backTime w t' s - 64 * j + handleSign (codeWord w) t * (-1) / 8, -1 / 8, 0),
        -1, ?_, ?_, ?_, neg_ne_zero.2 one_ne_zero, ?_⟩
      · filter_upwards [Ioo_mem_nhds (show ρ - 1 < ρ by linarith) (show ρ < ρ + 1 by linarith)]
          with s hs
        have hρ' := hρ
        unfold backTime at hρ'
        have hP : piecePeriod w t' = 2 * pieceSpan w t' - 4 := rfl
        rw [(pieceLoop_cases w t' s).2.2.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩]
        have h := stripPoint_pieceSide_handle w e (r := .right) (.inr (.inr rfl))
          (τ := backTime w t' s - 64 * j) (by
            rw [abs_le]; unfold backTime; constructor <;> linarith [hs.1, hs.2])
        simpa [sideSign] using h
      · simp only [hρ, crossingLevel, roleLevel, sideSign, Prod.mk.injEq, and_true]
        ring
      · exact ((((((hasDerivAt_id' ρ).sub_const _).const_sub _).sub_const _).sub_const
          _).add_const _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
      · rw [mul_neg_one, isPositiveRole]
        rw [handleSign]
        cases ((codeWord w).get t).2 <;> simp

/-- A component at a crossing. -/
theorem exists_local_trackLoop {x : BraidSurgery.Place (codeWord w)}
    {t : Fin (codeWord w).length} {i : ℕ}
    (e : (flow (codeWord w) ^ i) x = (t, underPos (codeWord w) t)) :
    ∃ c : ℝ → ℝ × ℝ × ℝ,
      (fun s => stripPoint w (trackLoop w x s)) =ᶠ[𝓝 ((i : ℝ) + 1 / 2)]
        (fun s => stripPoint w (toStrip w (t : ℕ) (c s))) ∧
      c ((i : ℝ) + 1 / 2) = (0, crossingLevel w t .centre, 0) ∧
      HasDerivAt c (64, 0, 0) ((i : ℝ) + 1 / 2) := by
  refine ⟨fun s => (64 * (s - i - 1 / 2), 0, 0), ?_, by simp [crossingLevel, roleLevel, sideSign],
    ?_⟩
  · filter_upwards [Ioo_mem_nhds (show (i : ℝ) + 3 / 8 < i + 1 / 2 by linarith)
      (show (i : ℝ) + 1 / 2 < i + 5 / 8 by linarith)] with s hs
    set τ := 64 * (s - i - 1 / 2) with hτ
    have hτ8 : |τ| ≤ 8 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hus : 1 / 2 + handleScale * τ = s - i := by rw [hτ, handleScale]; ring
    have h := Spot.point_ofHandle (w := w) (t := t) (q := underPos (codeWord w) t)
      (r := Role.centre) (.inr ⟨rfl, .inr (.inl rfl)⟩) hτ8
    simp only [Spot.handleCurve, if_neg (BraidSurgery.underPos_ne_overPos (v := codeWord w) t), modelPoint,
      sideSign, mul_zero, zero_div, add_zero, zero_mul, hus] at h
    have hplace := placeAt_strandAt_add w x i
    rw [e] at hplace
    have hcode : codeStep w ((x.1 : ℕ) + (i : ℤ)) = t := by
      rw [← placeAt_fst w (strandAt w x), hplace]
    rw [h, trackLoop, show ((x.1 : ℕ) : ℝ) + s = (((x.1 : ℕ) + (i : ℤ) : ℤ) : ℝ) + (s - i) by
        push_cast; ring,
      strandsOf_laneOf w _ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, hplace, hcode,
      stripPoint_step, hcode, if_neg (BraidSurgery.underPos_ne_overPos (v := codeWord w) t)]
  · exact (((((hasDerivAt_id' _).sub_const _).sub_const _).const_mul 64).congr_deriv
      (mul_one _)).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))

end Canon.SurgeryDiagram
