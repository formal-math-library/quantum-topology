import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.CapNormalForm
import Canon.Other.Proofs.Lemmas.Knot.PlaneSum
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Existence of connected sums

Any two knots have a connected sum: one is put in cap normal form, the other in the same form
turned by a half turn, and the two are cut and joined along the plane `x = 0`, where both follow
the round circle. With the round circle as second knot nothing changes, so the unknot is neutral.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter

namespace Canon.Knot

open CapMoves

/-- A coordinate of the round circle, through the distance of the parameter from the integers. -/
lemma circle_curve_zero (t : ℝ) : unknot.curve t 0 = cos (2 * π * ‖(t : UnitAddCircle)‖) := by
  have h : cos (2 * π * t) = cos (2 * π * (t - round t)) := by
    rw [mul_sub, mul_comm (2 * π) (round t : ℝ), cos_periodic.sub_int_mul_eq]
  rw [UnitAddCircle.norm_eq, unknot_curve, show 2 * π * |t - round t| = |2 * π * (t - round t)| by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)], cos_abs, ← h]
  simp

lemma norm_coe_add_half (t : ℝ) :
    ‖((t + 1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 - ‖(t : UnitAddCircle)‖ := by
  obtain ⟨u, hu, k, rfl⟩ : ∃ u : ℝ, |u| ≤ 1 / 2 ∧ ∃ k : ℤ, t = u + k :=
    ⟨_, abs_sub_round t, round t, by ring⟩
  have hk : ∀ x : ℝ, ∀ n : ℤ, ((x + n : ℝ) : UnitAddCircle) = x := fun x n => by
    simp
  have he : ∀ x : ℝ, |x| ≤ 1 / 2 → ‖(x : UnitAddCircle)‖ = |x| := fun x hx =>
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hx)
  rw [hk, he u hu, show u + k + 1 / 2 = u + 1 / 2 + k by ring, hk]
  have h := abs_le.1 hu
  rcases le_total u 0 with h0 | h0
  · rw [he _ (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith),
      abs_of_nonpos h0]
    ring
  · rw [show u + 1 / 2 = u - 1 / 2 + ((1 : ℤ) : ℝ) by push_cast; ring, hk,
      he _ (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith), abs_of_nonneg h0]
    ring

lemma circle_curve_zero_sign (t : ℝ) :
    (‖(t : UnitAddCircle)‖ < 1 / 4 → 0 < unknot.curve t 0) ∧
      (1 / 4 < ‖(t : UnitAddCircle)‖ → unknot.curve t 0 < 0) := by
  have h0 := norm_nonneg (t : UnitAddCircle)
  have h1 : ‖(t : UnitAddCircle)‖ ≤ 1 / 2 := by
    simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := (t : UnitAddCircle))
  have := pi_pos
  rw [circle_curve_zero]
  refine ⟨fun h => cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩, fun h => ?_⟩
  exact cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)

/-- In cap normal form a knot follows the circle at distance at most `1/3` from the integers,
and is in `x < -1/2` elsewhere. -/
lemma IsCapped.apply {K : Knot} (hK : K.IsCapped) (t : ℝ) :
    (‖(t : UnitAddCircle)‖ ≤ 1 / 3 → K.curve t = unknot.curve t) ∧
      (1 / 3 < ‖(t : UnitAddCircle)‖ → K.curve t 0 < -(1 / 2)) := by
  have hp : ∀ (J : Knot) (n : ℤ) (u : ℝ), J.curve (u - n) = J.curve u := fun J n u => by
    simpa using (J.periodic_curve.int_mul n).sub_eq u
  rw [UnitAddCircle.norm_eq]
  refine ⟨fun h => by rw [← hp K (round t), hK.1 _ h, hp], fun h => ?_⟩
  have hu := abs_le.1 (abs_sub_round t)
  rcases lt_abs.1 h with h' | h'
  · rw [← hp K (round t)]
    exact hK.2 _ ⟨h', by linarith⟩
  · rw [← hp K (round t - 1)]
    push_cast
    exact hK.2 _ ⟨by linarith, by linarith⟩

/-- Two knots that follow the circle on overlapping arcs and are on opposite sides of `x = 0`
elsewhere are the summands of a plane sum. -/
lemma exists_isPlaneSum {A B : Knot}
    (hA : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 3 → A.curve t = unknot.curve t)
    (hA' : ∀ t : ℝ, 1 / 4 < ‖(t : UnitAddCircle)‖ → A.curve t 0 < 0)
    (hB : ∀ t : ℝ, 1 / 6 ≤ ‖(t : UnitAddCircle)‖ → B.curve t = unknot.curve t)
    (hB' : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ < 1 / 4 → 0 < B.curve t 0) :
    ∃ L : Knot, Link.IsPlaneSum A.1 B.1 L.1 ∧
      ∀ t : ℝ, L.curve t =
        if 1 / 4 ≤ ‖(t : UnitAddCircle)‖ then A.curve t else B.curve t := by
  classical
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    if 1 / 4 ≤ ‖(t : UnitAddCircle)‖ then A.curve t else B.curve t with hγ
  have hc : Continuous fun t : ℝ => ‖(t : UnitAddCircle)‖ :=
    (AddCircle.continuous_mk' 1).norm
  have hevA : ∀ t : ℝ, 1 / 6 < ‖(t : UnitAddCircle)‖ → γ =ᶠ[𝓝 t] A.curve := fun t ht => by
    filter_upwards [hc.continuousAt.eventually_const_lt ht] with s hs
    simp only [hγ]
    split_ifs with h
    · rfl
    · rw [hB s hs.le, hA s (by linarith)]
  have hevB : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ < 1 / 3 → γ =ᶠ[𝓝 t] B.curve := fun t ht => by
    filter_upwards [hc.continuousAt.eventually_lt_const ht] with s hs
    simp only [hγ]
    split_ifs with h
    · rw [hA s hs.le, hB s (by linarith)]
    · rfl
  have hper : Function.Periodic γ 1 := fun t => by
    simp only [hγ, AddCircle.coe_add_period, A.periodic_curve t, B.periodic_curve t]
  have hor : ∀ t : ℝ, γ =ᶠ[𝓝 t] A.curve ∨ γ =ᶠ[𝓝 t] B.curve := fun t => by
    rcases lt_or_ge (1 / 6 : ℝ) ‖(t : UnitAddCircle)‖ with h | h
    · exact .inl (hevA t h)
    · exact .inr (hevB t (by linarith))
  have hsm : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun t => by
    rcases hor t with h | h
    exacts [A.contDiff_curve.contDiffAt.congr_of_eventuallyEq h,
      B.contDiff_curve.contDiffAt.congr_of_eventuallyEq h]
  have hreg : ∀ t, deriv γ t ≠ 0 := fun t => by
    rcases hor t with h | h <;> rw [h.deriv_eq]
    exacts [A.deriv_curve_ne_zero t, B.deriv_curve_ne_zero t]
  have hneg : ∀ t : ℝ, 1 / 4 ≤ ‖(t : UnitAddCircle)‖ → A.curve t 0 ≤ 0 := fun t h => by
    rcases h.eq_or_lt with e | h'
    · rw [hA t (by linarith), circle_curve_zero, ← e, show 2 * π * (1 / 4) = π / 2 by ring,
        cos_pi_div_two]
    · exact (hA' t h').le
  have hxA : ∀ t : ℝ, γ t 0 < 0 ↔ 1 / 4 < ‖(t : UnitAddCircle)‖ := fun t => by
    refine ⟨fun h => ?_, fun h => by simp only [hγ, if_pos h.le]; exact hA' t h⟩
    by_contra h'
    push Not at h'
    rcases h'.eq_or_lt with e | e
    · simp only [hγ, e, le_refl, if_true, hA t (by linarith), circle_curve_zero] at h
      rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two] at h
      exact lt_irrefl 0 h
    · simp only [hγ, if_neg e.not_ge] at h
      linarith [hB' t e]
  have hxB : ∀ t : ℝ, 0 < γ t 0 ↔ ‖(t : UnitAddCircle)‖ < 1 / 4 := fun t => by
    refine ⟨fun h => ?_, fun h => by simp only [hγ, if_neg h.not_ge]; exact hB' t h⟩
    by_contra h'
    push Not at h'
    simp only [hγ, if_pos h'] at h
    linarith [hneg t h']
  have hinj : ∀ s t, γ s = γ t → (s : UnitAddCircle) = t := fun s t h => by
    have hs := hxB s
    have ht := hxB t
    rw [h] at hs
    by_cases hp : 0 < γ t 0
    · simp only [hγ, if_neg (hs.1 hp).not_ge, if_neg (ht.1 hp).not_ge] at h
      exact B.coe_eq_of_curve_eq h
    · simp only [hγ, if_pos (not_lt.1 fun x => hp (hs.2 x)),
        if_pos (not_lt.1 fun x => hp (ht.2 x))] at h
      exact A.coe_eq_of_curve_eq h
  set L := ofCurve γ hsm hper hreg hinj
  have hL : L.curve = γ := rfl
  have hdper : ∀ J : Knot, ∀ s t : ℝ, J.curve s = J.curve t →
      deriv J.curve s = deriv J.curve t := fun J s t h => by
    have hp : Function.Periodic (deriv J.curve) 1 := fun u => by
      have he : (fun v => J.curve (v + 1)) = J.curve := funext J.periodic_curve
      have := congrFun (congrArg deriv he) u
      rwa [deriv_comp_add_const] at this
    obtain ⟨-, k, hk⟩ := J.1.eq_imp _ _ s t h
    rw [hk]
    simpa using ((hp.int_mul k) s).symm
  have hclA : Link.IsPlanarClosure (-1) A.1 L.1 := by
    refine isPlanarClosure_iff.2 ⟨?_, fun s t h hpos => ⟨1, one_pos, ?_⟩, fun s h => ?_, ?_⟩
    · ext p
      simp only [mem_inter_iff, mem_range, mem_ofPred_eq, neg_mul, one_mul, neg_pos, hL]
      constructor
      · rintro ⟨⟨t, rfl⟩, hp⟩
        refine ⟨⟨t, if_pos ?_⟩, hp⟩
        by_contra h
        rw [hA t (by linarith [not_le.1 h])] at hp
        exact lt_asymm hp ((circle_curve_zero_sign t).1 (not_le.1 h))
      · rintro ⟨⟨t, rfl⟩, hp⟩
        exact ⟨⟨t, (if_pos ((hxA t).1 hp).le).symm⟩, hp⟩
    · rw [hL] at h hpos ⊢
      have ht := (hxA t).1 (by linarith)
      have he := hevA t (by linarith)
      rw [he.deriv_eq, one_smul]
      exact (hdper A s t (h.trans he.eq_of_nhds)).symm
    · have hs : ‖(s : UnitAddCircle)‖ ≤ 1 / 4 := not_lt.1 fun hs => by linarith [hA' s hs]
      rw [hA s (by linarith), unknot_curve]
      simp
    · refine ⟨1 / 2, ?_⟩
      have : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
        simpa using norm_coe_add_half 0
      linarith [hA' (1 / 2) (by linarith)]
  have hclB : Link.IsPlanarClosure 1 B.1 L.1 := by
    refine isPlanarClosure_iff.2 ⟨?_, fun s t h hpos => ⟨1, one_pos, ?_⟩, fun s h => ?_, ?_⟩
    · ext p
      simp only [mem_inter_iff, mem_range, mem_ofPred_eq, one_mul, hL]
      constructor
      · rintro ⟨⟨t, rfl⟩, hp⟩
        refine ⟨⟨t, if_neg fun h => ?_⟩, hp⟩
        rw [hB t (by linarith)] at hp
        rcases h.eq_or_lt with e | e
        · rw [circle_curve_zero, ← e, show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two] at hp
          exact lt_irrefl 0 hp
        · exact lt_asymm hp ((circle_curve_zero_sign t).2 e)
      · rintro ⟨⟨t, rfl⟩, hp⟩
        exact ⟨⟨t, (if_neg ((hxB t).1 hp).not_ge).symm⟩, hp⟩
    · rw [hL] at h hpos ⊢
      have ht := (hxB t).1 (by linarith)
      have he := hevB t (by linarith)
      rw [he.deriv_eq, one_smul]
      exact (hdper B s t (h.trans he.eq_of_nhds)).symm
    · have hs : 1 / 4 ≤ ‖(s : UnitAddCircle)‖ := not_lt.1 fun hs => by linarith [hB' s hs]
      rw [hB s (by linarith), unknot_curve]
      simp
    · exact ⟨0, by linarith [hB' 0 (by simp)]⟩
  have hzero : ∀ t : ℝ, γ t 0 = 0 → ‖(t : UnitAddCircle)‖ = 1 / 4 := fun t h => by
    rcases lt_trichotomy ‖(t : UnitAddCircle)‖ (1 / 4) with e | e | e
    · exact absurd h ((hxB t).2 e).ne'
    · exact e
    · exact absurd h ((hxA t).2 e).ne
  refine ⟨L, isPlaneSum_iff.2 ⟨?_, ?_, hclA, hclB⟩, fun t => rfl⟩
  · suffices ∀ t, γ t 0 = 0 ↔ unknot.curve t 0 = 0 by
      simp only [hL, this, setOf_unknot_curve_eq_zero]
      exact ncard_pair (by norm_num)
    refine fun t => ⟨fun h => ?_, fun h => ?_⟩
    · rw [circle_curve_zero, hzero t h, show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
    · have h4 : ‖(t : UnitAddCircle)‖ = 1 / 4 := by
        rcases lt_trichotomy ‖(t : UnitAddCircle)‖ (1 / 4) with e | e | e
        · exact absurd h ((circle_curve_zero_sign t).1 e).ne'
        · exact e
        · exact absurd h ((circle_curve_zero_sign t).2 e).ne
      simp only [hγ, h4, le_refl, if_true, hA t (by linarith), h]
  · intro s hs
    rw [hL] at hs ⊢
    have h4 := hzero s hs
    have he : γ =ᶠ[𝓝 s] unknot.curve := by
      filter_upwards [hevA s (by linarith), hc.continuousAt.eventually_lt_const
        (show ‖(s : UnitAddCircle)‖ < 1 / 3 by linarith)] with u hu hu'
      rw [hu, hA u hu'.le]
    have hd : HasDerivAt (fun u => unknot.curve u 0) (-sin (2 * π * s) * (2 * π)) s := by
      have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * π)
      simpa [unknot_curve] using ha.cos
    have he0 : (fun u => γ u 0) =ᶠ[𝓝 s] fun u => unknot.curve u 0 :=
      he.mono fun u hu => congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hu
    rw [he0.deriv_eq]
    rw [hd.deriv]
    intro h
    have hc0 : cos (2 * π * s) = 0 := by
      rw [he.eq_of_nhds] at hs
      simpa [unknot_curve] using hs
    have hs0 : sin (2 * π * s) = 0 := by simpa [pi_ne_zero] using h
    simpa [hc0, hs0] using sin_sq_add_cos_sq (2 * π * s)

/-- Two capped knots have a connected sum which is the first one in `x < 0` and the second,
after a half turn about the vertical axis and a shift of its parameter, in `0 < x`. -/
theorem exists_isConnectedSum_of_isCapped {A C : Knot} (hA : A.IsCapped) (hC : C.IsCapped) :
    ∃ L : Knot, IsConnectedSum A C L ∧ ∀ t : ℝ, L.curve t =
      if 1 / 4 ≤ ‖(t : UnitAddCircle)‖ then A.curve t
      else !₂[-C.curve (t + 1 / 2) 0, -C.curve (t + 1 / 2) 1, C.curve (t + 1 / 2) 2] := by
  set B : Knot := (C.reparam (CircleReparam.shift (1 / 2))).move halfTurn with hBdef
  have hBc : ∀ t, B.curve t =
      !₂[-C.curve (t + 1 / 2) 0, -C.curve (t + 1 / 2) 1, C.curve (t + 1 / 2) 2] := fun t => by
    rw [hBdef, move_curve_apply, reparam_curve, halfTurn_apply]; rfl
  have hcirc : ∀ t : ℝ, 1 / 6 ≤ ‖(t : UnitAddCircle)‖ → B.curve t = unknot.curve t := fun t ht => by
    rw [hBc, (hC.apply _).1 (by rw [norm_coe_add_half]; linarith), unknot_curve, unknot_curve,
      show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring]
    ext j; fin_cases j <;> simp
  obtain ⟨L, hL, hLc⟩ := exists_isPlaneSum (A := A) (B := B) (fun t h => (hA.apply t).1 h)
    (fun t h => by
      rcases le_or_gt ‖(t : UnitAddCircle)‖ (1 / 3) with h' | h'
      · rw [(hA.apply t).1 h']; exact (circle_curve_zero_sign t).2 h
      · linarith [(hA.apply t).2 h'])
    hcirc (fun t h => by
      rcases le_or_gt (1 / 6 : ℝ) ‖(t : UnitAddCircle)‖ with h' | h'
      · rw [hcirc t h']; exact (circle_curve_zero_sign t).1 h
      · have := (hC.apply (t + 1 / 2)).2 (by rw [norm_coe_add_half]; linarith)
        rw [hBc]; simp; linarith)
  refine ⟨L, ⟨A.1, B.1, L.1, Link.isIsotopic_refl _,
    (C.isIsotopic_reparam _).trans (Knot.isIsotopic_move _ _), Link.isIsotopic_refl _, hL⟩,
    fun t => ?_⟩
  rw [hLc, hBc]

/-- Any two knots have a connected sum. -/
theorem exists_isConnectedSum (K₁ K₂ : Knot) : ∃ K : Knot, IsConnectedSum K₁ K₂ K := by
  obtain ⟨A, hA₁, hA⟩ := K₁.exists_isCapped
  obtain ⟨C, hC₁, hC⟩ := K₂.exists_isCapped
  obtain ⟨L, ⟨M₁, M₂, M, h₁, h₂, h₃, h₄⟩, -⟩ := exists_isConnectedSum_of_isCapped hA hC
  exact ⟨L, M₁, M₂, M, hA₁.trans h₁, hC₁.trans h₂, h₃, h₄⟩

/-- The unknot, in either direction, is isotopic to the round circle. -/
lemma isIsotopic_circle_of_isUnknot {U : Knot} (h : U.1.IsUnknot) :
    U.1.IsIsotopic unknot.1 := by
  obtain ⟨r, hr⟩ := h
  have hU : U.1.numComponents = 1 := U.2
  set i : Fin U.1.numComponents := ⟨0, by omega⟩
  have hi : ∀ j, j = i := fun j => Fin.ext (by omega)
  cases hri : r i
  · have : U.1.reverseComponents r = U.1 := by
      simp only [Link.reverseComponents]
      congr 1
      funext j t
      simp [hi j, hri]
    rwa [this] at hr
  · obtain ⟨e, ψ, g, H⟩ := hr
    refine ((type_eq_iff (K := U) (K' := unknot)).1 (type_eq_of_ambientIsotopy
      (ψ.trans (rotate π)) (g i).flip fun t => ?_))
    have hH := H i (-t)
    simp only [Link.reverseComponents, hri, if_true, neg_neg] at hH
    change (rotate π).toFun 1 (ψ.toFun 1 (U.curve t)) = unknot.curve (-(g i).toFun (-t))
    have hv : ψ.toFun 1 (U.curve t) = unknot.curve ((g i).toFun (-t)) :=
      (congrArg (ψ.toFun 1) (congrFun (U.curve_apply i) t).symm).trans
        (hH.trans (congrFun (unknot.curve_apply (e i)) _))
    rw [hv, rotate_apply, cos_pi, sin_pi, unknot_curve, unknot_curve]
    ext j; fin_cases j <;> simp

/-- The unknot is neutral for connected sum. -/
theorem isConnectedSum_unknot {U : Knot} (hU : U.1.IsUnknot) (K : Knot) :
    IsConnectedSum K U K := by
  obtain ⟨A, hA₁, hA⟩ := K.exists_isCapped
  obtain ⟨L, hL, hLc⟩ := exists_isPlaneSum (A := A) (B := unknot) (fun t h => (hA.apply t).1 h)
    (fun t h => by
      rcases le_or_gt ‖(t : UnitAddCircle)‖ (1 / 3) with h' | h'
      · rw [(hA.apply t).1 h']; exact (circle_curve_zero_sign t).2 h
      · linarith [(hA.apply t).2 h'])
    (fun _ _ => rfl) (fun t h => (circle_curve_zero_sign t).1 h)
  have he : L.curve = A.curve := funext fun t => by
    rw [hLc]
    split_ifs with h
    · rfl
    · exact ((hA.apply t).1 (by linarith [not_le.1 h])).symm
  exact ⟨A.1, unknot.1, L.1, hA₁, isIsotopic_circle_of_isUnknot hU,
    hA₁.trans (type_eq_iff.1 (type_eq_of_curve_eq he.symm)), hL⟩

end Canon.Knot

end
