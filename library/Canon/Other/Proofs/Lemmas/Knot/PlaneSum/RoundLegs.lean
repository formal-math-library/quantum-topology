import Canon.Other.Proofs.Lemmas.Knot.PlaneSum.NormalForm
import Canon.Other.Proofs.Lemmas.Knot.Tie.Squeezed

/-!
# Every connected sum has round legs

The knots of a connected sum are isotopic to a plane sum in normal form: reparametrise and
straighten the crossings, then close each side by a half circle, the right side being obtained
from the left one by a half turn about the vertical axis.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter Function

namespace Canon.Knot

open CapMoves

lemma halfTurn_halfTurn (p : EuclideanSpace ℝ (Fin 3)) :
    halfTurn.toFun 1 (halfTurn.toFun 1 p) = p := by
  rw [halfTurn_apply, halfTurn_apply]; ext j; fin_cases j <;> simp

/-- The knot turned about the vertical axis, with the parameter moved by half a turn. -/
def turned (K : Knot) : Knot := (K.move halfTurn).reparam (CircleReparam.shift (1 / 2))

lemma turned_curve (K : Knot) (t : ℝ) :
    (turned K).curve t = halfTurn.toFun 1 (K.curve (t + 1 / 2)) := rfl

lemma turned_curve_zero (K : Knot) (t : ℝ) : (turned K).curve t 0 = -K.curve (t + 1 / 2) 0 := by
  rw [turned_curve, halfTurn_apply]; simp

lemma isIsotopic_turned (K : Knot) : K.1.IsIsotopic (turned K).1 :=
  (K.isIsotopic_move halfTurn).trans (Knot.isIsotopic_reparam _ _)

lemma unknot_add_half (t : ℝ) :
    halfTurn.toFun 1 (unknot.curve (t + 1 / 2)) = unknot.curve t := by
  rw [halfTurn_apply, unknot_curve, unknot_curve,
    show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring]
  ext j; fin_cases j <;> simp

/-- On `|t| ≤ 1/2` the parameter half a turn on is, modulo one, at distance `1/2 - |t|` from
zero. -/
lemma exists_add_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ∃ s, |s| = 1 / 2 - |t| ∧ |s| ≤ 1 / 2 ∧ ∀ K : Knot, K.curve (t + 1 / 2) = K.curve s := by
  rcases le_or_gt t 0 with h | h
  · refine ⟨t + 1 / 2, ?_, ?_, fun K => rfl⟩
    · rw [abs_of_nonpos h, abs_of_nonneg (by linarith [(abs_le.1 ht).1])]; ring
    · rw [abs_of_nonneg (by linarith [(abs_le.1 ht).1])]; linarith
  · refine ⟨t - 1 / 2, ?_, ?_, fun K => ?_⟩
    · rw [abs_of_pos h, abs_of_nonpos (by linarith [(abs_le.1 ht).2])]; ring
    · rw [abs_of_nonpos (by linarith [(abs_le.1 ht).2])]; linarith
    · rw [← K.periodic_curve (t - 1 / 2)]; congr 1; ring

/-- The straightening map commutes with the half turn. -/
lemma straightenMap_turned {η : ℝ} {K : Knot} (h : IsStraightenable η K)
    (p : EuclideanSpace ℝ (Fin 3)) :
    straightenMap η (turned K) (halfTurn.toFun 1 p) = halfTurn.toFun 1 (straightenMap η K p) := by
  obtain ⟨hη, hη1, hgap⟩ := h
  have hang : circleAngle (-p 0) = 1 / 2 - circleAngle (p 0) := by
    rw [circleAngle, circleAngle, arccos_neg]; field_simp
  have e1 : (turned K).curve (circleAngle (-p 0)) =
      halfTurn.toFun 1 (K.curve (-circleAngle (p 0))) := by
    rw [turned_curve, hang, ← K.periodic_curve (-circleAngle (p 0))]; congr 2; ring
  have e2 : (turned K).curve (-circleAngle (-p 0)) =
      halfTurn.toFun 1 (K.curve (circleAngle (p 0))) := by
    rw [turned_curve, hang]; congr 2; ring
  have heven : plateau (η / 2) η (-p 0) = plateau (η / 2) η (p 0) := by simp [plateau]
  rcases le_or_gt |p 0| η with hx | hx
  · have hg := (hgap (p 0) hx).ne'
    rw [legGap] at hg
    ext j
    simp only [straightenMap, sliceMap, legScale, legGap]
    fin_cases j <;>
      simp [halfTurn_apply, e1, e2, heven, sub_neg_eq_add, neg_add_eq_sub, neg_sq]
    all_goals
      rw [← sub_eq_zero]
      generalize K.curve (circleAngle (p 0)) 1 = a1 at hg ⊢
      generalize K.curve (-circleAngle (p 0)) 1 = b1 at hg ⊢
      generalize K.curve (circleAngle (p 0)) 2 = a2
      generalize K.curve (-circleAngle (p 0)) 2 = b2
      generalize plateau (η / 2) η (p 0) = ρ
      field_simp
      ring
  · have h0 : plateau (η / 2) η (p 0) = 0 :=
      plateau_eq_zero (a := η / 2) (b := η) (by positivity) (by linarith) hx.le
    ext j
    simp only [straightenMap, sliceMap, halfTurn_apply]
    fin_cases j <;> simp [heven, h0]

/-- The crossings of a knot that crosses a plane transversally twice in a period: one upwards and
one downwards. -/
lemma exists_updown (M : Knot) (hn : {s ∈ Ico (0 : ℝ) 1 | M.curve s 0 = 0}.ncard = 2)
    (ht : ∀ s, M.curve s 0 = 0 → deriv (fun u => M.curve u 0) s ≠ 0) :
    ∃ a b, a < b ∧ b < a + 1 ∧ M.curve a 0 = 0 ∧ M.curve b 0 = 0 ∧ 0 < deriv M.curve a 0 ∧
      deriv M.curve b 0 < 0 ∧ (∀ t ∈ Ioo a b, 0 < M.curve t 0) ∧
      ∀ t ∈ Ioo b (a + 1), M.curve t 0 < 0 := by
  obtain ⟨p, q, hne, hset⟩ := ncard_eq_two.1 hn
  wlog hpq : p < q generalizing p q
  · exact this q p hne.symm (hset.trans (pair_comm p q)) (lt_of_le_of_ne (not_lt.1 hpq) hne.symm)
  have hc : ∀ r, r = p ∨ r = q → r ∈ Ico (0 : ℝ) 1 ∧ M.curve r 0 = 0 := fun r hr =>
    (Set.ext_iff.1 hset r).2 (by simpa using hr)
  obtain ⟨⟨hp0, hp1⟩, hp⟩ := hc p (Or.inl rfl)
  obtain ⟨⟨hq0, hq1⟩, hq⟩ := hc q (Or.inr rfl)
  set f : ℝ → ℝ := fun u => M.curve u 0
  have hdf : Differentiable ℝ f := (M.contDiff_curve_apply 0).differentiable (by simp)
  have hper : Periodic f 1 := fun t => by simp only [f, M.periodic_curve t]
  have hzero : ∀ t ∈ Ioo p (p + 1), f t = 0 → t = q := fun t ht' h => by
    rcases lt_or_ge t 1 with h1 | h1
    · rcases (Set.ext_iff.1 hset t).1 ⟨⟨by linarith [ht'.1], h1⟩, h⟩ with e | e
      · exact absurd e ht'.1.ne'
      · exact e
    · have h2 : f (t - 1) = 0 := by rw [← h, ← hper (t - 1), sub_add_cancel]
      rcases (Set.ext_iff.1 hset (t - 1)).1 ⟨⟨by linarith, by linarith [ht'.2]⟩, h2⟩ with e | e
      · linarith [ht'.2]
      · rw [mem_singleton_iff] at e; linarith [ht'.2]
  have sign : ∀ u v, p ≤ u → v ≤ p + 1 → (∀ t ∈ Ioo u v, t ≠ q) → ∀ s ∈ Ioo u v, ∀ t ∈ Ioo u v,
      0 < f s → 0 < f t := by
    intro u v hu hv hav s hs t ht' hs0
    by_contra! h
    obtain ⟨w, hw, hw0⟩ := isPreconnected_Ioo.intermediate_value ht' hs
      hdf.continuous.continuousOn ⟨h, hs0.le⟩
    exact hav w hw (hzero w ⟨hu.trans_lt hw.1, hw.2.trans_le hv⟩ hw0)
  have neg : ∀ u v, p ≤ u → v ≤ p + 1 → (∀ t ∈ Ioo u v, t ≠ q) → ∀ s ∈ Ioo u v, f s < 0 →
      ∀ t ∈ Ioo u v, f t < 0 := fun u v hu hv hav s hs hs0 t ht' =>
    lt_of_le_of_ne (not_lt.1 fun h => (sign u v hu hv hav t ht' s hs h).not_gt hs0) fun e =>
      hav t ht' (hzero t ⟨hu.trans_lt ht'.1, ht'.2.trans_le hv⟩ e)
  have h1 : ∀ t ∈ Ioo p q, t ≠ q := fun t h => h.2.ne
  have h2 : ∀ t ∈ Ioo q (p + 1), t ≠ q := fun t h => h.1.ne'
  have hd : ∀ t, deriv f t = deriv M.curve t 0 := fun t => (M.hasDerivAt_curve_apply t 0).deriv
  rcases (ht p hp).lt_or_gt with h | h
  · -- downwards at `p`
    obtain ⟨s, hs, hsI⟩ := ((((eventually_sign hdf hp).2 h).1).and (Ioo_mem_nhdsGT hpq)).exists
    have hn1 := neg p q le_rfl (by linarith) h1 s hsI hs
    have hq' : 0 < deriv f q := by
      refine (ht q hq).lt_or_gt.resolve_left fun h' => ?_
      obtain ⟨w, hw, hwI⟩ := ((((eventually_sign hdf hq).2 h').2).and (Ioo_mem_nhdsLT hpq)).exists
      linarith [hn1 w hwI]
    obtain ⟨w, hw, hwI⟩ := ((((eventually_sign hdf hq).1 hq').1).and
      (Ioo_mem_nhdsGT (show q < p + 1 by linarith))).exists
    refine ⟨q, p + 1, by linarith, by linarith, hq, (hper p).trans hp, by rw [← hd]; exact hq', ?_,
      fun t ht' => sign q (p + 1) hpq.le le_rfl h2 w hwI t ht' hw, fun t ht' => ?_⟩
    · rw [M.periodic_velocity p, ← hd]; exact h
    · have := hn1 (t - 1) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      rwa [← hper (t - 1), sub_add_cancel] at this
  · obtain ⟨s, hs, hsI⟩ := ((((eventually_sign hdf hp).1 h).1).and (Ioo_mem_nhdsGT hpq)).exists
    have hp1' := fun t ht' => sign p q le_rfl (by linarith) h1 s hsI t ht' hs
    have hq' : deriv f q < 0 := by
      refine (ht q hq).lt_or_gt.resolve_right fun h' => ?_
      obtain ⟨w, hw, hwI⟩ := ((((eventually_sign hdf hq).1 h').2).and (Ioo_mem_nhdsLT hpq)).exists
      linarith [hp1' w hwI]
    obtain ⟨w, hw, hwI⟩ := ((((eventually_sign hdf hq).2 hq').1).and
      (Ioo_mem_nhdsGT (show q < p + 1 by linarith))).exists
    exact ⟨p, q, hpq, by linarith, hp, hq, by rw [← hd]; exact h, by rw [← hd]; exact hq', hp1',
      neg q (p + 1) hpq.le le_rfl h2 w hwI hw⟩

/-- Two halves following the round circle beyond the plane `x = 0` join to one knot, with the
points of each half on its side. -/
theorem exists_glue {A B : Knot} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 + δ → A.curve t = unknot.curve t)
    (hA' : ∀ t : ℝ, 1 / 4 < ‖(t : UnitAddCircle)‖ → A.curve t 0 < 0)
    (hB : ∀ t : ℝ, 1 / 4 - δ ≤ ‖(t : UnitAddCircle)‖ → B.curve t = unknot.curve t)
    (hB' : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ < 1 / 4 → 0 < B.curve t 0) :
    ∃ L : Knot, (∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 → L.curve t = B.curve t) ∧
      ∀ t : ℝ, 1 / 4 ≤ ‖(t : UnitAddCircle)‖ → L.curve t = A.curve t := by
  classical
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    if 1 / 4 ≤ ‖(t : UnitAddCircle)‖ then A.curve t else B.curve t with hγ
  have hc : Continuous fun t : ℝ => ‖(t : UnitAddCircle)‖ := (AddCircle.continuous_mk' 1).norm
  have hor : ∀ t : ℝ, γ =ᶠ[𝓝 t] A.curve ∨ γ =ᶠ[𝓝 t] B.curve := fun t => by
    rcases lt_or_ge (1 / 4 - δ) ‖(t : UnitAddCircle)‖ with h | h
    · left
      filter_upwards [hc.continuousAt.eventually_const_lt h] with s hs
      simp only [hγ]
      split_ifs with h'
      · rfl
      · rw [hB s hs.le, hA s (by linarith)]
    · right
      filter_upwards [hc.continuousAt.eventually_lt_const
        (show ‖(t : UnitAddCircle)‖ < 1 / 4 + δ by linarith)] with s hs
      simp only [hγ]
      split_ifs with h'
      · rw [hA s hs.le, hB s (by linarith)]
      · rfl
  have hper : Function.Periodic γ 1 := fun t => by
    simp only [hγ, AddCircle.coe_add_period, A.periodic_curve t, B.periodic_curve t]
  have hsm : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun t => by
    rcases hor t with h | h
    exacts [A.contDiff_curve.contDiffAt.congr_of_eventuallyEq h,
      B.contDiff_curve.contDiffAt.congr_of_eventuallyEq h]
  have hreg : ∀ t, deriv γ t ≠ 0 := fun t => by
    rcases hor t with h | h <;> rw [h.deriv_eq]
    exacts [A.deriv_curve_ne_zero t, B.deriv_curve_ne_zero t]
  have hnonpos : ∀ t : ℝ, 1 / 4 ≤ ‖(t : UnitAddCircle)‖ → A.curve t 0 ≤ 0 := fun t h => by
    rcases h.eq_or_lt with e | h'
    · rw [hA t (by linarith), circle_curve_zero, ← e, show 2 * π * (1 / 4) = π / 2 by ring,
        cos_pi_div_two]
    · exact (hA' t h').le
  have hside : ∀ t : ℝ, 0 < γ t 0 ↔ ¬ 1 / 4 ≤ ‖(t : UnitAddCircle)‖ := fun t => by
    refine ⟨fun h h' => ?_, fun h => ?_⟩
    · simp only [hγ, if_pos h'] at h; linarith [hnonpos t h']
    · simp only [hγ, if_neg h]; exact hB' t (not_le.1 h)
  have hinj : ∀ s t, γ s = γ t → (s : UnitAddCircle) = t := fun s t h => by
    have hiff : (¬ 1 / 4 ≤ ‖(s : UnitAddCircle)‖) ↔ ¬ 1 / 4 ≤ ‖(t : UnitAddCircle)‖ := by
      rw [← hside, ← hside, h]
    by_cases hp : 1 / 4 ≤ ‖(t : UnitAddCircle)‖
    · simp only [hγ, if_pos hp, if_pos (not_not.1 fun x => hiff.1 x hp)] at h
      exact A.coe_eq_of_curve_eq h
    · simp only [hγ, if_neg hp, if_neg (hiff.2 hp)] at h
      exact B.coe_eq_of_curve_eq h
  refine ⟨ofCurve γ hsm hper hreg hinj, fun t ht => ?_, fun t ht => ?_⟩
  · show γ t = B.curve t
    simp only [hγ]
    split_ifs with h
    · rw [hA t (by linarith), hB t (by linarith)]
    · rfl
  · show γ t = A.curve t
    simp only [hγ, if_pos ht]

/-- A knot in standard position at the plane: its summands and it are isotopic to a plane sum in
normal form, whose sum is the knot moved by an isotopy keeping the first coordinate and
reparametrised. -/
theorem exists_normalForm_of_standard {M M₁ M₂ : Knot} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (hMx : ∀ t, |(|t| - 1 / 4)| ≤ δ → M.curve t 0 = unknot.curve t 0)
    (hpos : ∀ t, |t| < 1 / 4 → 0 < M.curve t 0)
    (hneg : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → M.curve t 0 < 0)
    (hy : M.curve (-(1 / 4)) 1 < M.curve (1 / 4) 1)
    (h₁ : Link.IsPlanarClosure (-1) M₁.1 M.1) (h₂ : Link.IsPlanarClosure 1 M₂.1 M.1) :
    ∃ (A B L : Knot) (δ' : ℝ) (ψ : AmbientIsotopy) (g : CircleReparam),
      M₁.1.IsIsotopic A.1 ∧ M₂.1.IsIsotopic B.1 ∧ (∀ p, ψ.toFun 1 p 0 = p 0) ∧
      (∀ t, L.curve t = ψ.toFun 1 (M.curve (g.toFun t))) ∧ Tie.IsNormalForm A B L δ' := by
  have hq : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
  -- the turned knot is in standard position too
  have hTx : ∀ t, |(|t| - 1 / 4)| ≤ δ → (turned M).curve t 0 = unknot.curve t 0 := fun t ht => by
    obtain ⟨s, hs, hs2, hK⟩ := exists_add_half (t := t) (by linarith [(abs_le.1 ht).2])
    have := congrArg (· 0) (unknot_add_half t)
    simp only [halfTurn_apply, PiLp.toLp_apply, Matrix.cons_val_zero, hK unknot] at this
    rw [turned_curve_zero, hK M, hMx s (by rwa [hs, show 1 / 2 - |t| - 1 / 4 = -(|t| - 1 / 4) by
      ring, abs_neg]), this]
  have hTpos : ∀ t, |t| < 1 / 4 → 0 < (turned M).curve t 0 := fun t ht => by
    obtain ⟨s, hs, hs2, hK⟩ := exists_add_half (t := t) (by linarith)
    rw [turned_curve_zero, hK M]
    linarith [hneg s (by linarith) hs2]
  have hTneg : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → (turned M).curve t 0 < 0 := fun t ht ht' => by
    obtain ⟨s, hs, hs2, hK⟩ := exists_add_half ht'
    rw [turned_curve_zero, hK M]
    linarith [hpos s (by linarith)]
  have hTy : (turned M).curve (-(1 / 4)) 1 < (turned M).curve (1 / 4) 1 := by
    rw [turned_curve, turned_curve, halfTurn_apply, halfTurn_apply,
      show -(1 / 4) + 1 / 2 = (1 / 4 : ℝ) by ring,
      show M.curve (1 / 4 + 1 / 2) = M.curve (-(1 / 4)) by
        rw [← M.periodic_curve (-(1 / 4))]; congr 1; ring]
    simpa using hy
  have hT : Link.IsPlanarClosure (-1) (turned M₂).1 (turned M).1 := by
    have := isPlanarClosure_move halfTurn (e := -1) (by norm_num)
      (fun p => by rw [halfTurn_apply]; simp) (fun p hp => by rw [halfTurn_apply]; simpa using hp) h₂
    rw [one_mul] at this
    exact isPlanarClosure_reparam _ _ this
  obtain ⟨η, hA, hB, hηM, hηT⟩ :=
    ((exists_leftSummand hδ hδ' hMx hpos hneg hy h₁).and
    ((exists_leftSummand hδ hδ' hTx hTpos hTneg hTy hT).and
    ((eventually_isStraightenable M hy).and
    (eventually_isStraightenable (turned M) hTy)))).exists
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_straighten hηM
  obtain ⟨χ, hχ⟩ := exists_ambientIsotopy_straighten hηT
  obtain ⟨A, δA, hδA, hδA', hA1, hAC, hAneg, hAr⟩ := hA ψ hψ
  obtain ⟨C, δC, hδC, hδC', hC1, hCC, hCneg, hCr⟩ := hB χ hχ
  set B := turned C
  set d := min δA δC
  have hd : 0 < d := lt_min hδA hδC
  have fact : ∀ (t : ℝ), ∃ u, |u| ≤ 1 / 2 ∧ ‖(t : UnitAddCircle)‖ = |u| ∧
      ∀ K : Knot, K.curve t = K.curve u := fun t =>
    ⟨t - round t, abs_sub_round t, UnitAddCircle.norm_eq, fun K => by
      simpa using (K.periodic_curve.sub_int_mul_eq (x := t) (n := round t)).symm⟩
  have nA : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 + d → A.curve t = unknot.curve t := fun t ht => by
    obtain ⟨u, -, hu, hK⟩ := fact t
    rw [hK A, hK unknot, hAC u (by linarith [min_le_left δA δC])]
  have nA' : ∀ t : ℝ, 1 / 4 < ‖(t : UnitAddCircle)‖ → A.curve t 0 < 0 := fun t ht => by
    obtain ⟨u, hu2, hu, hK⟩ := fact t
    rw [hK A]; exact hAneg u (hu ▸ ht) hu2
  have nB : ∀ t : ℝ, 1 / 4 - d ≤ ‖(t : UnitAddCircle)‖ → B.curve t = unknot.curve t := fun t ht => by
    obtain ⟨u, hu2, hu, hK⟩ := fact t
    obtain ⟨s, hs, -, hs'⟩ := exists_add_half hu2
    rw [hK B, hK unknot, turned_curve, ← unknot_add_half, hs' C, hs' unknot,
      hCC s (by linarith [min_le_right δA δC])]
  have nB' : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ < 1 / 4 → 0 < B.curve t 0 := fun t ht => by
    obtain ⟨u, hu2, hu, hK⟩ := fact t
    obtain ⟨s, hs, hs2, hs'⟩ := exists_add_half hu2
    rw [hK B, turned_curve_zero, hs' C]
    linarith [hCneg s (by linarith) hs2]
  obtain ⟨L, hLB, hLA⟩ := exists_glue hd nA nA' nB nB'
  set N := M.move ψ
  have hN0 : ∀ t, N.curve t 0 = M.curve t 0 := fun t => by
    rw [move_curve_apply, hψ, straightenMap_zero]
  -- the straightened knot and the glued one have the same points
  have hBr : range B.curve ∩ {p | 0 < p 0} = range N.curve ∩ {p | 0 < p 0} := by
    have e : ∀ K : Knot, range (turned K).curve ∩ {p | 0 < p 0} =
        halfTurn.toFun 1 '' (range K.curve ∩ {p | p 0 < 0}) := fun K => by
      rw [turned, range_reparam, range_move]
      ext p
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hp⟩
        rw [mem_ofPred_eq, halfTurn_apply] at hp
        exact ⟨q, ⟨hq, by simpa using hp⟩, rfl⟩
      · rintro ⟨q, ⟨hq, (hp : q 0 < 0)⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by rw [mem_ofPred_eq, halfTurn_apply]; simpa using hp⟩
    rw [e, hCr, ← e ((turned M).move χ)]
    congr 1
    rw [turned, range_reparam, range_move, range_move, turned, range_reparam, range_move,
      range_move, ← image_comp, ← image_comp]
    refine image_congr fun q _ => ?_
    simp only [comp_apply]
    rw [hχ, straightenMap_turned hηM, halfTurn_halfTurn, hψ]
  have hN4 : ∀ s, |s| = 1 / 4 → N.curve s = unknot.curve s := fun s hs => by
    rw [move_curve_apply, hψ]
    refine straightenMap_eq_unknot hηM (by linarith) (hMx s (by rw [hs]; simpa using hδ.le)) ?_
    rw [hMx s (by rw [hs]; simpa using hδ.le)]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hs with rfl | rfl
    · rw [unknot_quarter.1]; simp; linarith [hηM.1]
    · rw [unknot_quarter.2]; simp; linarith [hηM.1]
  have hL4 : ∀ s, |s| = 1 / 4 → L.curve s = unknot.curve s := fun s hs => by
    have hn := Tie.norm_coe_of_abs_le (s := s) (by linarith)
    rw [hLA s (by linarith), nA s (by linarith)]
  have hLr : range L.curve = range N.curve := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      obtain ⟨u, hu2, hu, hK⟩ := fact t
      rcases lt_trichotomy |u| (1 / 4) with h | h | h
      · rw [hLB t (by linarith)]
        exact (hBr.le ⟨mem_range_self t, nB' t (hu.trans_lt h)⟩).1
      · rw [hK L, hL4 u h, ← hN4 u h]; exact mem_range_self u
      · rw [hLA t (by linarith)]
        exact (hAr.le ⟨mem_range_self t, nA' t (h.trans_eq hu.symm)⟩).1
    · rintro _ ⟨t, rfl⟩
      obtain ⟨u, hu2, hu, hK⟩ := fact t
      rw [hK N]
      rcases lt_trichotomy |u| (1 / 4) with h | h | h
      · obtain ⟨⟨s, hs⟩, (hp : 0 < N.curve u 0)⟩ :=
          hBr.symm.le ⟨mem_range_self u, by rw [mem_ofPred_eq, hN0]; exact hpos u h⟩
        refine ⟨s, (hLB s ?_).trans hs⟩
        by_contra hlt
        rw [← hs, nB s (by linarith)] at hp
        exact (circle_curve_zero_sign s).2 (not_le.1 hlt) |>.not_gt hp
      · exact ⟨u, (hL4 u h).trans (hN4 u h).symm⟩
      · obtain ⟨⟨s, hs⟩, (hp : N.curve u 0 < 0)⟩ :=
          hAr.symm.le ⟨mem_range_self u, by rw [mem_ofPred_eq, hN0]; exact hneg u h hu2⟩
        refine ⟨s, (hLA s ?_).trans hs⟩
        by_contra hlt
        rw [← hs, nA s (by linarith)] at hp
        exact (circle_curve_zero_sign s).1 (not_le.1 hlt) |>.not_gt hp
  have hray : SameRay ℝ (deriv N.curve (1 / 4)) (deriv L.curve (1 / 4)) := by
    have hh : ∀ J : Knot, (∀ᶠ t in 𝓝 (1 / 4 : ℝ), J.curve t = unknot.curve t) →
        deriv J.curve (1 / 4) = deriv unknot.curve (1 / 4) := fun J h => Filter.EventuallyEq.deriv_eq h
    rw [hh N ?_, hh L ?_]
    · filter_upwards [Metric.ball_mem_nhds (1 / 4 : ℝ) hd] with t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have := min_le_left δA δC
      have ht0 : 0 ≤ t := by linarith
      have hn := Tie.norm_coe_of_abs_le (s := t) (by rw [abs_of_nonneg ht0]; linarith)
      rw [abs_of_nonneg ht0] at hn
      rcases le_or_gt t (1 / 4) with h | h
      · rw [hLB t (by linarith), nB t (by linarith)]
      · rw [hLA t (by linarith), nA t (by linarith)]
    · have hx : ∀ᶠ t in 𝓝 (1 / 4 : ℝ), |M.curve t 0| < η / 2 :=
        (M.contDiff_curve_apply 0).continuous.abs.continuousAt.eventually_lt_const (by
          show |M.curve (1 / 4) 0| < η / 2
          rw [hMx _ (by rw [hq]; simpa using hδ.le), unknot_quarter.1]
          simp; linarith [hηM.1])
      filter_upwards [hx, Metric.ball_mem_nhds (1 / 4 : ℝ) hδ] with t h1 h2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h2
      have ht0 : 0 ≤ t := by linarith
      rw [move_curve_apply, hψ, straightenMap_eq_unknot hηM (by rw [abs_of_nonneg ht0]; linarith)
        (hMx t (by rw [abs_of_nonneg ht0]; exact abs_le.2 ⟨by linarith, by linarith⟩)) h1.le]
  obtain ⟨g, hg⟩ := exists_reparam_eq_of_range_eq hLr ((hL4 _ hq).trans (hN4 _ hq).symm) hray.symm
  refine ⟨A, B, L, d, ψ, g, hA1, ((isIsotopic_turned M₂).trans hC1).trans (isIsotopic_turned C),
    fun p => by rw [hψ, straightenMap_zero], fun t => by rw [hg, move_curve_apply],
    hd, (min_le_left _ _).trans hδA', nA, nA', nB, nB', hLB, hLA⟩

/-- A plane sum is moved to normal form by an isotopy keeping the first coordinate and a
reparametrisation, the summands keeping their types. -/
theorem exists_normalForm_of_isPlaneSum {M₁ M₂ M : Knot} (h : Link.IsPlaneSum M₁.1 M₂.1 M.1) :
    ∃ (A B L : Knot) (δ : ℝ) (χ : AmbientIsotopy) (g : CircleReparam),
      M₁.1.IsIsotopic A.1 ∧ M₂.1.IsIsotopic B.1 ∧ (∀ p, χ.toFun 1 p 0 = p 0) ∧
      (∀ t, L.curve t = χ.toFun 1 (M.curve (g.toFun t))) ∧ Tie.IsNormalForm A B L δ := by
  obtain ⟨hn, ht, hc₁, hc₂⟩ := isPlaneSum_iff.1 h
  obtain ⟨a, b, hab, hba, ha, hb, ha', hb', hpos, hneg⟩ := exists_updown M hn ht
  obtain ⟨g, ga, gb, δ₀, hδ₀, hgx⟩ := M.exists_reparam_crossing hab hba ha hb ha' hb'
  set N := M.reparam g
  set δ := min δ₀ (1 / 8)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hNx : ∀ t, |(|t| - 1 / 4)| ≤ δ → N.curve t 0 = unknot.curve t 0 := fun t ht =>
    hgx t (ht.trans (min_le_left _ _))
  have hNpos : ∀ t, |t| < 1 / 4 → 0 < N.curve t 0 := fun t ht =>
    hpos _ ⟨ga ▸ g.strictMono (abs_lt.1 ht).1, gb ▸ g.strictMono (abs_lt.1 ht).2⟩
  have hNneg : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → N.curve t 0 < 0 := fun t ht ht' => by
    have key : ∀ u ∈ Ioo (1 / 4 : ℝ) (-(1 / 4) + 1), M.curve (g.toFun u) 0 < 0 := fun u hu =>
      hneg _ ⟨gb ▸ g.strictMono hu.1, by rw [← ga, ← g.map_add_one]; exact g.strictMono hu.2⟩
    rw [reparam_curve]
    rcases abs_choice t with e | e <;> rw [e] at ht ht'
    · exact key t ⟨ht, by linarith⟩
    · have := key (t + 1) ⟨by linarith, by linarith⟩
      rwa [g.map_add_one, M.periodic_curve] at this
  have N₁ := isPlanarClosure_reparam .id g hc₁
  have N₂ := isPlanarClosure_reparam .id g hc₂
  have j₁ := M₁.isIsotopic_reparam .id
  have j₂ := M₂.isIsotopic_reparam .id
  -- the crossings differ in `y` only
  obtain ⟨hr₁, -, hz₁, -⟩ := isPlanarClosure_iff.1 N₁
  have hz : ∀ s, |s| = 1 / 4 → N.curve s 2 = 0 := fun s hs => by
    have hs0 : N.curve s 0 = 0 := by
      rw [hNx s (by rw [hs]; simpa using hδ.le)]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hs with rfl | rfl
      · rw [unknot_quarter.1]; simp
      · rw [unknot_quarter.2]; simp
    have hF : ∃ F : Filter ℝ, F.NeBot ∧ F ≤ 𝓝 s ∧ ∀ᶠ t in F, N.curve t 0 < 0 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hs with rfl | rfl
      · refine ⟨𝓝[>] (1 / 4), inferInstance, nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT (show (1 / 4 : ℝ) < 1 / 2 by norm_num)] with t ht
        exact hNneg t (ht.1.trans_le (le_abs_self t))
          (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩)
      · refine ⟨𝓝[<] (-(1 / 4)), inferInstance, nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (show -(1 / 2 : ℝ) < -(1 / 4) by norm_num)] with t ht
        exact hNneg t (lt_of_lt_of_le (by linarith [ht.2]) (neg_le_abs t))
          (abs_le.2 ⟨ht.1.le, by linarith [ht.2]⟩)
    obtain ⟨F, hFne, hF1, hF2⟩ := hF
    obtain ⟨u, c, -, hu, -⟩ := exists_param_at_crossing N₁ hF1 hF2
    rw [← hu]
    exact hz₁ u (by rw [hu, hs0]; simp)
  have hy : N.curve (-(1 / 4)) 1 ≠ N.curve (1 / 4) 1 := fun e => by
    have he : N.curve (-(1 / 4)) = N.curve (1 / 4) := by
      have hq : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
      ext k; fin_cases k
      · show N.curve (-(1 / 4)) 0 = N.curve (1 / 4) 0
        rw [hNx _ (by rw [abs_neg, hq]; simpa using hδ.le), hNx _ (by rw [hq]; simpa using hδ.le),
          unknot_quarter.1, unknot_quarter.2]
        simp
      · exact e
      · exact (hz _ (by rw [abs_neg, hq])).trans (hz _ hq).symm
    obtain ⟨-, k, hk⟩ := N.1.eq_imp _ _ _ _ he
    have h1 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    omega
  rcases hy.lt_or_gt with hy | hy
  · obtain ⟨A, B, L, d, ψ, k, a1, a2, hψ, a3, a4⟩ := exists_normalForm_of_standard hδ
      (min_le_right _ _) hNx hNpos hNneg hy N₁ N₂
    exact ⟨A, B, L, d, ψ, k.trans g, j₁.trans a1, j₂.trans a2, hψ, a3, a4⟩
  · -- turn about the first axis
    have r0 : ∀ p, (rotate π).toFun 1 p = !₂[p 0, -p 1, -p 2] := fun p => by
      rw [rotate_apply]; ext k; fin_cases k <;> simp
    have r1 : ∀ p, (rotate π).toFun 1 p 0 = 1 * p 0 := fun p => by rw [r0]; simp
    have r2 : ∀ p, p 2 = 0 → (rotate π).toFun 1 p 2 = 0 := fun p hp => by rw [r0]; simp [hp]
    have h0 : ∀ t, (N.move (rotate π)).curve t 0 = N.curve t 0 := fun t => by
      rw [move_curve_apply, r1, one_mul]
    obtain ⟨A, B, L, d, ψ, k, a1, a2, hψ, a3, a4⟩ :=
      exists_normalForm_of_standard hδ (min_le_right _ _)
      (M := N.move (rotate π)) (fun t ht => by rw [h0]; exact hNx t ht)
      (fun t ht => by rw [h0]; exact hNpos t ht) (fun t h h' => by rw [h0]; exact hNneg t h h')
      (by rw [move_curve_apply, move_curve_apply, r0, r0]; simpa using hy)
      (by simpa using isPlanarClosure_move (rotate π) (one_mul 1) r1 r2 N₁)
      (by simpa using isPlanarClosure_move (rotate π) (one_mul 1) r1 r2 N₂)
    refine ⟨A, B, L, d, (rotate π).trans ψ, k.trans g, (j₁.trans (Knot.isIsotopic_move _ _)).trans a1,
      (j₂.trans (Knot.isIsotopic_move _ _)).trans a2, fun p => ?_, fun t => ?_, a4⟩
    · show ψ.toFun 1 ((rotate π).toFun 1 p) 0 = _
      rw [hψ, r1, one_mul]
    · rw [a3 t, move_curve_apply]; rfl

/-- The three knots of a connected sum are isotopic to a plane sum in normal form. -/
theorem exists_normalForm {K₁ K₂ K : Knot} (h : IsConnectedSum K₁ K₂ K) :
    ∃ (A B L : Knot) (δ : ℝ), K₁.1.IsIsotopic A.1 ∧ K₂.1.IsIsotopic B.1 ∧ K.1.IsIsotopic L.1 ∧
      Tie.IsNormalForm A B L δ := by
  obtain ⟨L₁, L₂, L, i₁, i₂, i, hs⟩ := h
  have card : ∀ {J : Knot} {N : Link}, J.1.IsIsotopic N → N.IsKnot := fun {J N} ⟨e, _⟩ => by
    show N.numComponents = 1
    simpa using (Fintype.card_congr e).symm.trans
      ((Fintype.card_fin _).trans (J.2 : J.1.numComponents = 1))
  obtain ⟨A, B, L', δ, χ, g, a₁, a₂, -, hL, hN⟩ := exists_normalForm_of_isPlaneSum
    (M₁ := ⟨L₁, card i₁⟩) (M₂ := ⟨L₂, card i₂⟩) (M := ⟨L, card i⟩) hs
  refine ⟨A, B, L', δ, i₁.trans a₁, i₂.trans a₂, i.trans ?_, hN⟩
  set M : Knot := ⟨L, card i⟩
  exact ((M.isIsotopic_reparam g).trans ((M.reparam g).isIsotopic_move χ)).trans
    (type_eq_iff.1 (type_eq_of_curve_eq (funext fun t => by
      rw [hL, move_curve_apply, reparam_curve])))

end Canon.Knot
