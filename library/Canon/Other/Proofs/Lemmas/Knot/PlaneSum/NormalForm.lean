import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Lemmas.Knot.Closure.Planar
import Canon.Other.Proofs.Lemmas.Knot.Closure.PlanarTransport
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.StraightenCrossings
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumExists
import Canon.Other.Proofs.Lemmas.Knot.SameImage

/-!
# The normal form of a plane sum

The three knots of a connected sum are isotopic to a plane sum with round legs: the summands
follow the round circle on the far side of the plane and a little beyond it, and the sum follows
each summand on its side, parameter by parameter.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter Function

namespace Canon.Knot

open CapMoves

lemma unknot_quarter : unknot.curve (1 / 4) = !₂[0, 1, 0] ∧
    unknot.curve (-(1 / 4)) = !₂[0, -1, 0] := by
  rw [unknot_curve, unknot_curve, show 2 * π * -(1 / 4) = -(π / 2) by ring,
    show 2 * π * (1 / 4) = π / 2 by ring]
  constructor <;> simp

/-- The legs of two knots over `x ≤ 0` agree when the knots do past the quarter parameters. -/
lemma straightenMap_congr {η δ : ℝ} {K J : Knot}
    (hang : ∀ x, |x| ≤ η → x ≤ 0 → circleAngle x ≤ 1 / 4 + δ)
    (h : ∀ t, 1 / 4 ≤ |t| → |t| ≤ 1 / 4 + δ → K.curve t = J.curve t) (hη : 0 < η)
    (p : EuclideanSpace ℝ (Fin 3)) (hp : p 0 ≤ 0) :
    straightenMap η K p = straightenMap η J p := by
  rcases le_or_gt |p 0| η with hx | hx
  · have h1 : 1 / 4 ≤ circleAngle (p 0) := by
      rw [← circleAngle_zero, circleAngle, circleAngle]
      exact div_le_div_of_nonneg_right (arccos_le_arccos hp) (by positivity)
    have h0 : |circleAngle (p 0)| = circleAngle (p 0) := abs_of_nonneg (by linarith)
    have e1 := h (circleAngle (p 0)) (h0.symm ▸ h1) (h0.symm ▸ hang _ hx hp)
    have e2 := h (-circleAngle (p 0)) (by rw [abs_neg, h0]; exact h1)
      (by rw [abs_neg, h0]; exact hang _ hx hp)
    simp only [straightenMap, sliceMap, legScale, legGap, e1, e2]
  · simp only [straightenMap, sliceMap,
      plateau_eq_zero (a := η / 2) (b := η) (by positivity) (by linarith) hx.le, zero_mul]

@[simp] lemma straightenMap_zero (η : ℝ) (K : Knot) (p : EuclideanSpace ℝ (Fin 3)) :
    straightenMap η K p 0 = p 0 := sliceMap_zero _ _ _ _ p

/-- Two knots through a point at the same parameter, both with the first coordinate of the circle
there, agree on a side on which the second contains the points of the first. -/
lemma eventually_curve_eq {M N : Knot} {t₀ δ : ℝ} (ht₀ : t₀ = 1 / 4 ∨ t₀ = -(1 / 4)) (hδ : 0 < δ)
    (hM : ∀ t, |t - t₀| ≤ δ → M.curve t 0 = unknot.curve t 0)
    (hN : ∀ t, |t - t₀| ≤ δ → N.curve t 0 = unknot.curve t 0)
    (h₀ : M.curve t₀ = N.curve t₀) {F : Filter ℝ} (hF : F ≤ 𝓝 t₀)
    (hr : ∀ᶠ t in F, M.curve t ∈ range N.curve) : ∀ᶠ t in F, M.curve t = N.curve t := by
  obtain ⟨U, hU, τ, hτ, hτe⟩ := N.exists_local_parameter t₀
  obtain ⟨k, hk⟩ : ∃ k : ℤ, τ (N.curve t₀) = t₀ + k := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq.1 (hτe t₀ (mem_of_mem_nhds hU)).symm)
    exact ⟨k, by simp at hk; linarith⟩
  rw [← h₀] at hU hk
  have hc : ContinuousAt (fun t => τ (M.curve t) - k) t₀ :=
    (((hτ _ (mem_of_mem_nhds hU)).contDiffAt hU).continuousAt.comp
      M.contDiff_curve.continuous.continuousAt).sub continuousAt_const
  have hr0 : 0 < min δ (1 / 8) := lt_min hδ (by norm_num)
  have hval : τ (M.curve t₀) - k = t₀ := by rw [hk]; ring
  have h1 : ∀ᶠ t in 𝓝 t₀, M.curve t ∈ U ∧ |t - t₀| < min δ (1 / 8) ∧
      |τ (M.curve t) - k - t₀| < min δ (1 / 8) :=
    ((M.contDiff_curve.continuous.tendsto t₀).eventually_mem hU).and
      ((((continuous_id.sub continuous_const).abs.continuousAt).eventually_lt_const
        (by simpa using hr0)).and
      ((hc.sub continuousAt_const).abs.eventually_lt_const (by simpa [hval] using hr0)))
  filter_upwards [h1.filter_mono hF, hr] with t ⟨htU, ht, hs⟩ ⟨u, hu⟩
  set s := τ (M.curve t) - k
  have hcurve : N.curve s = M.curve t := by
    obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq.1 (hτe u (hu ▸ htU)))
    rw [hu] at hl
    simp at hl
    rw [← hu, show s = u - (l + k : ℤ) by simp only [s]; push_cast; linarith]
    simpa using N.periodic_curve.sub_int_mul_eq (x := u) (n := l + k)
  have hx : cos (2 * π * s) = cos (2 * π * t) := by
    have e := congrArg (· 0) hcurve
    rw [hN s (hs.le.trans (min_le_left _ _)), hM t (ht.le.trans (min_le_left _ _)),
      unknot_curve, unknot_curve] at e
    simpa using e
  have hs' := abs_lt.1 (hs.trans_le (min_le_right _ _))
  have ht' := abs_lt.1 (ht.trans_le (min_le_right _ _))
  have hst : s = t := by
    rcases ht₀ with rfl | rfl
    · have := congrArg circleAngle hx
      rwa [circleAngle_cos (by linarith) (by linarith),
        circleAngle_cos (by linarith) (by linarith)] at this
    · have := congrArg circleAngle hx
      rw [← cos_neg, ← cos_neg (2 * π * t), ← mul_neg, ← mul_neg,
        circleAngle_cos (by linarith) (by linarith),
        circleAngle_cos (by linarith) (by linarith)] at this
      linarith
  rw [← hst, hcurve, hst]

/-- A planar closure of the side `x < 0`, in the normal form of the sum: near the crossings and on
`x ≥ 0` it is the round circle, and on `x < 0` it has the points of the straightened sum. -/
theorem exists_leftSummand {M M₁ : Knot} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (hMx : ∀ t, |(|t| - 1 / 4)| ≤ δ → M.curve t 0 = unknot.curve t 0)
    (hpos : ∀ t, |t| < 1 / 4 → 0 < M.curve t 0)
    (hneg : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → M.curve t 0 < 0)
    (hy : M.curve (-(1 / 4)) 1 < M.curve (1 / 4) 1)
    (h : Link.IsPlanarClosure (-1) M₁.1 M.1) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ψ : AmbientIsotopy, (∀ p, ψ.toFun 1 p = straightenMap η M p) →
      ∃ (A : Knot) (δ' : ℝ), 0 < δ' ∧ δ' ≤ 1 / 8 ∧ M₁.1.IsIsotopic A.1 ∧
        (∀ t, |t| ≤ 1 / 4 + δ' → A.curve t = unknot.curve t) ∧
        (∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → A.curve t 0 < 0) ∧
        range A.curve ∩ {p | p 0 < 0} = range (M.move ψ).curve ∩ {p | p 0 < 0} := by
  have hq : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
  have hband : ∀ t, |(|t| - 1 / 4)| ≤ δ → |t - 1 / 4| ≤ δ ∨ |t - -(1 / 4)| ≤ δ := fun t ht => by
    rcases abs_choice t with e | e <;> rw [e] at ht
    · exact Or.inl ht
    · exact Or.inr (by rw [show t - -(1 / 4) = -(-t - 1 / 4) by ring, abs_neg]; exact ht)
  have h0 : M.curve (1 / 4) 0 = 0 ∧ M.curve (-(1 / 4)) 0 = 0 := by
    constructor
    · rw [hMx _ (by rw [hq]; simpa using hδ.le), unknot_quarter.1]; simp
    · rw [hMx _ (by rw [abs_neg, hq]; simpa using hδ.le), unknot_quarter.2]; simp
  have hd : ∀ t₀, (t₀ = 1 / 4 ∨ t₀ = -(1 / 4)) → ∀ J : Knot, ∀ δ : ℝ, 0 < δ →
      (∀ t, |(|t| - 1 / 4)| ≤ δ → J.curve t 0 = unknot.curve t 0) →
      deriv J.curve t₀ 0 = -sin (2 * π * t₀) * (2 * π) := by
    intro t₀ ht₀ J δ hδ hJ
    have habs : |t₀| = 1 / 4 := by rcases ht₀ with rfl | rfl <;> simp [abs_of_pos]
    have he : (fun u => J.curve u 0) =ᶠ[𝓝 t₀] fun u => cos (2 * π * u) := by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ] with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      rw [hJ u ((abs_le.2 ⟨?_, ?_⟩)), unknot_curve]
      · simp
      · linarith [abs_sub_abs_le_abs_sub t₀ u, abs_sub_comm t₀ u]
      · linarith [abs_sub_abs_le_abs_sub u t₀]
    have hc : HasDerivAt (fun u => cos (2 * π * u)) (-sin (2 * π * t₀) * (2 * π)) t₀ := by
      have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t₀ := by
        simpa using (hasDerivAt_id t₀).const_mul (2 * π)
      exact ha.cos
    rw [← deriv_coord, he.deriv_eq, hc.deriv]
  have hdM := hd (1 / 4) (Or.inl rfl) M δ hδ hMx
  have hdM' := hd (-(1 / 4)) (Or.inr rfl) M δ hδ hMx
  rw [show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two] at hdM
  rw [show 2 * π * -(1 / 4) = -(π / 2) by ring, sin_neg, sin_pi_div_two] at hdM'
  -- the closing arc and its parameters
  have hout : ∀ t ∈ Ioo (1 / 4 : ℝ) (-(1 / 4) + 1), M.curve t 0 < 0 := fun t ht => by
    rcases le_or_gt t (1 / 2) with h | h
    · exact hneg t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)
        (by rw [abs_of_pos (by linarith [ht.1])]; exact h)
    · rw [show M.curve t = M.curve (t - 1) by simpa using (M.periodic_curve (t - 1))]
      exact hneg _ (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
        (by rw [abs_of_neg (by linarith [ht.2])]; linarith)
  have hinI : ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4), 0 ≤ M.curve t 0 := fun t ht => by
    rcases (abs_le.2 ht).lt_or_eq with h | h
    · exact (hpos t h).le
    · rw [hMx t (by rw [h]; simpa using hδ.le), unknot_curve]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 h with rfl | rfl
      · rw [show 2 * π * (1 / 4) = π / 2 by ring]; simp
      · rw [show 2 * π * -(1 / 4) = -(π / 2) by ring]; simp
  obtain ⟨a, b, hab, hba, ea, eb, da, db, hge, hlt⟩ := exists_closingArc h
    (show -(1 / 4) < (1 / 4 : ℝ) by norm_num) (by norm_num) h0.2 h0.1
    (by rw [hdM']; nlinarith [pi_pos]) (by rw [hdM]; nlinarith [pi_pos]) hout hinI
  obtain ⟨g, ga, gb, δ₁, hδ₁, hNx⟩ := M₁.exists_reparam_crossing hab hba (ea ▸ h0.2) (eb ▸ h0.1)
    da db
  set N := M₁.reparam g with hN
  have hN4 : N.curve (1 / 4) = M.curve (1 / 4) := by rw [hN, reparam_curve, gb, eb]
  have hN4' : N.curve (-(1 / 4)) = M.curve (-(1 / 4)) := by rw [hN, reparam_curve, ga, ea]
  have hNge : ∀ t, |t| ≤ 1 / 4 → 0 ≤ N.curve t 0 := fun t ht => by
    rw [hN, reparam_curve]
    exact hge _ ⟨ga ▸ g.strictMono.monotone (abs_le.1 ht).1, gb ▸ g.strictMono.monotone (abs_le.1 ht).2⟩
  have hNlt : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → N.curve t 0 < 0 := fun t ht ht' => by
    rw [hN, reparam_curve]
    have key : ∀ u ∈ Ioo (1 / 4 : ℝ) (-(1 / 4) + 1), M₁.curve (g.toFun u) 0 < 0 := fun u hu =>
      hlt _ ⟨gb ▸ g.strictMono hu.1, by rw [← ga, ← g.map_add_one]; exact g.strictMono hu.2⟩
    rcases abs_choice t with e | e <;> rw [e] at ht ht'
    · exact key t ⟨ht, by linarith⟩
    · have := key (t + 1) ⟨by linarith, by linarith⟩
      rwa [g.map_add_one, M₁.periodic_curve] at this
  have hcl : Link.IsPlanarClosure (-1) N.1 M.1 := by
    have hid : M.reparam .id = M := Subtype.ext (by
      rcases M with ⟨⟨n, c, h1, h2, h3, h4⟩, (hn : n = 1)⟩
      subst hn
      simp only [reparam, ofCurve, curve, CircleReparam.id]
      congr 1
      funext i
      rw [Subsingleton.elim i ⟨0, by norm_num⟩])
    exact hid ▸ isPlanarClosure_reparam g .id h
  obtain ⟨hr, -, hz, -⟩ := isPlanarClosure_iff.1 hcl
  simp only [neg_mul, one_mul, neg_pos] at hr hz
  have hNz : ∀ t, |t| ≤ 1 / 4 → N.curve t 2 = 0 := fun t ht => hz t (by linarith [hNge t ht])
  -- the two parametrisations agree just past the crossings
  have hδm : 0 < min δ δ₁ := lt_min hδ hδ₁
  have near : ∀ t₀, (t₀ = 1 / 4 ∨ t₀ = -(1 / 4)) → ∀ t, |t - t₀| ≤ min δ δ₁ →
      |(|t| - 1 / 4)| ≤ min δ δ₁ := by
    intro t₀ ht₀ t ht
    have habs : |t₀| = 1 / 4 := by rcases ht₀ with rfl | rfl <;> simp [abs_of_pos]
    exact abs_le.2 ⟨by linarith [abs_sub_abs_le_abs_sub t₀ t, abs_sub_comm t₀ t],
      by linarith [abs_sub_abs_le_abs_sub t t₀]⟩
  have side : ∀ t₀, (t₀ = 1 / 4 ∨ t₀ = -(1 / 4)) → ∀ (F : Filter ℝ), F ≤ 𝓝 t₀ →
      (∀ᶠ t in F, 1 / 4 < |t|) → M.curve t₀ = N.curve t₀ → ∀ᶠ t in F, M.curve t = N.curve t := by
    intro t₀ ht₀ F hF habs he
    refine eventually_curve_eq ht₀ hδm
      (fun t ht => hMx t ((near t₀ ht₀ t ht).trans (min_le_left _ _)))
      (fun t ht => hNx t ((near t₀ ht₀ t ht).trans (min_le_right _ _))) he hF ?_
    have hh : ∀ᶠ t in F, |t| ≤ 1 / 2 := by
      refine (continuous_abs.continuousAt.eventually_lt_const
        (show |t₀| < 1 / 2 by rcases ht₀ with rfl | rfl <;> norm_num [abs_of_pos])).filter_mono
        hF |>.mono fun t ht => ht.le
    filter_upwards [habs, hh] with t h1 h2
    exact (hr.symm.le ⟨mem_range_self t, hneg t h1 h2⟩).1
  obtain ⟨δ₂, hδ₂, hMN⟩ : ∃ δ₂ > 0, ∀ t, 1 / 4 ≤ |t| → |t| ≤ 1 / 4 + δ₂ →
      M.curve t = N.curve t := by
    have hP := side (1 / 4) (Or.inl rfl) _ nhdsWithin_le_nhds
      (eventually_mem_nhdsWithin.mono fun t (ht : (1 / 4 : ℝ) < t) => ht.trans_le (le_abs_self t))
      hN4.symm
    have hQ := side (-(1 / 4)) (Or.inr rfl) _ nhdsWithin_le_nhds
      (eventually_mem_nhdsWithin.mono fun t (ht : t < -(1 / 4 : ℝ)) =>
        lt_of_lt_of_le (by linarith) (neg_le_abs t)) hN4'.symm
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hP
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hQ
    refine ⟨min (u - 1 / 4) (-(1 / 4) - l) / 2,
      half_pos (lt_min (sub_pos.2 hu) (sub_pos.2 hl)), fun t h1 h2 => ?_⟩
    have := min_le_left (u - 1 / 4) (-(1 / 4) - l)
    have := min_le_right (u - 1 / 4) (-(1 / 4) - l)
    have : 0 < min (u - 1 / 4) (-(1 / 4) - l) := lt_min (sub_pos.2 hu) (sub_pos.2 hl)
    rcases h1.eq_or_lt with e | e
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 e.symm with rfl | rfl
      · exact hN4.symm
      · exact hN4'.symm
    · rcases abs_choice t with a | a <;> rw [a] at e h2
      · exact hu' ⟨e, by linarith⟩
      · exact hl' ⟨by linarith, by linarith⟩
  have hang : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x, |x| ≤ η → x ≤ 0 → circleAngle x ≤ 1 / 4 + δ₂ := by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1
      (((continuous_arccos.div_const (2 * π)).continuousAt (x := 0)).eventually_lt_const
        (show arccos 0 / (2 * π) < 1 / 4 + δ₂ by
          rw [← circleAngle, circleAngle_zero]; linarith))
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with η hη x hx _
    exact (hb (by rw [Real.dist_eq, sub_zero]; linarith)).le
  filter_upwards [eventually_isStraightenable M hy,
    eventually_isStraightenable N (by rw [hN4, hN4']; exact hy), hang] with η hηM hηN hηa ψ hψ
  obtain ⟨χ, hχ⟩ := exists_ambientIsotopy_straighten hηN
  have hagree : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 ≤ 0 → ψ.toFun 1 p = χ.toFun 1 p := fun p hp => by
    rw [hψ, hχ]; exact straightenMap_congr hηa hMN hηM.1 p hp
  set N' := N.move χ with hN'
  have hN'0 : ∀ t, N'.curve t 0 = N.curve t 0 := fun t => by
    rw [hN', move_curve_apply, hχ, straightenMap_zero]
  set δ₃ := min (min (1 / 8) δ₁) (η / (4 * π)) with hδ₃
  have hη := hηN.1
  have hδ₃0 : 0 < δ₃ := lt_min (lt_min (by norm_num) hδ₁) (by positivity)
  have hδ₃1 : δ₃ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hC : ∀ t, |(|t| - 1 / 4)| ≤ δ₃ → N'.curve t = unknot.curve t := fun t ht => by
    have hx := hNx t (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 : |t| ≤ 1 / 2 := by linarith [(abs_le.1 ht).2]
    have hsmall : |N.curve t 0| ≤ η / 2 := by
      rw [hx, unknot_curve]
      simp only [Matrix.cons_val_zero]
      rw [show cos (2 * π * t) = cos (2 * π * |t|) by
        rw [← cos_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]]
      calc |cos (2 * π * |t|)| = |cos (2 * π * |t|) - cos (π / 2)| := by simp
        _ ≤ |2 * π * |t| - π / 2| := abs_cos_sub_cos_le _ _
        _ = 2 * π * |(|t| - 1 / 4)| := by
          rw [show 2 * π * |t| - π / 2 = 2 * π * (|t| - 1 / 4) by ring, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        _ ≤ 2 * π * (η / (4 * π)) := by gcongr; exact ht.trans (min_le_right _ _)
        _ = η / 2 := by field_simp; ring
    rw [hN', move_curve_apply, hχ, straightenMap_eq_unknot hηN h2 hx hsmall]
  have hproj : ∀ t, |t| ≤ 1 / 4 →
      deriv N'.curve t 0 ≠ 0 ∨ deriv N'.curve t 1 ≠ 0 := fun t ht => by
    by_contra! hc
    obtain ⟨c0, c1⟩ := hc
    set p := N.curve t
    set u := deriv N.curve t
    have hu2 : u 2 = 0 := by
      simp only [u, ← deriv_coord]
      exact (uniqueDiffOn_Icc (by norm_num : -(1 / 4 : ℝ) < 1 / 4) t (abs_le.1 ht)).eq_deriv
        (Icc (-(1 / 4) : ℝ) (1 / 4))
        ((N.contDiff_curve_apply 2).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
        ((hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun s hs => hNz s (abs_le.2 hs))
          (hNz t ht))
    have hu0 : u 0 = 0 := by
      rw [← c0, ← deriv_coord N', ← deriv_coord N]
      exact congrArg (deriv · t) (funext fun s => (hN'0 s).symm)
    have hline : HasDerivAt (fun s : ℝ => χ.toFun 1 (p + s • u) 1)
        ((fderiv ℝ (χ.toFun 1) p u) 1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => p + s • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
        ((((χ.smooth_at 1).differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt_of_eq 0 h1
          (by simp))
    set α := 1 + plateau (η / 2) η (p 0) * (legScale N (p 0) - 1)
    have hline' : HasDerivAt (fun s : ℝ => χ.toFun 1 (p + s • u) 1) (α * u 1) 0 := by
      have he : (fun s : ℝ => χ.toFun 1 (p + s • u) 1) = fun s => α * (p 1 + s * u 1) +
          plateau (η / 2) η (p 0) *
            (√(1 - p 0 ^ 2) - legScale N (p 0) * N.curve (circleAngle (p 0)) 1) := funext fun s => by
        simp [hχ, straightenMap, sliceMap, hu0, α]
      rw [he]
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (u 1)).const_add (p 1)).const_mul α).add_const
        (plateau (η / 2) η (p 0) *
          (√(1 - p 0 ^ 2) - legScale N (p 0) * N.curve (circleAngle (p 0)) 1))
    have e : α * u 1 = 0 := by
      rw [hline'.unique hline, ← deriv_move]; exact c1
    refine N.deriv_curve_ne_zero t ?_
    ext j
    fin_cases j
    · simpa using hu0
    · simpa using (mul_eq_zero.1 e).resolve_left (stretch_pos hηN _).ne'
    · simpa using hu2
  obtain ⟨A, hA, hAin, hAout⟩ := N'.exists_isIsotopic_planarClosure hδ₃0 (by linarith) hC
    (fun t h h' => by rw [hN'0]; exact hNlt t h h') (fun t ht => by rw [hN'0]; exact hNge t ht)
    (fun s t hs ht e0 e1 => by
      rw [hN'0, hN'0] at e0
      rw [hN', move_curve_apply, move_curve_apply, hχ, hχ] at e1
      simp [straightenMap, sliceMap, e0] at e1
      rcases e1 with e1 | e1
      · have heq : N.curve s = N.curve t := by
          ext j; fin_cases j
          · exact e0
          · exact e1
          · exact (hNz s hs).trans (hNz t ht).symm
        obtain ⟨-, k, hk⟩ := N.1.eq_imp _ _ s t heq
        have := abs_le.1 hs
        have := abs_le.1 ht
        have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
        have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
        rw [Int.cast_lt] at h1 h2
        rw [hk, show k = 0 by omega]; simp
      · exact absurd e1 (stretch_pos hηN _).ne')
    hproj
  refine ⟨A, δ₃, hδ₃0, hδ₃1, (M₁.isIsotopic_reparam g).trans ((N.isIsotopic_move χ).trans hA),
    fun t ht => ?_, fun t h h' => ?_, ?_⟩
  · rcases le_or_gt |t| (1 / 4) with h | h
    · exact hAin t h
    · rw [hAout t h.le (by linarith), hC t (abs_le.2 ⟨by linarith, by linarith⟩)]
  · rw [hAout t h.le h', hN'0]; exact hNlt t h h'
  · have hside : ∀ J : Knot, ∀ φ : AmbientIsotopy, (∀ p, φ.toFun 1 p 0 = p 0) →
        range (J.move φ).curve ∩ {p | p 0 < 0} =
          φ.toFun 1 '' (range J.curve ∩ {p | p 0 < 0}) := fun J φ hφ => by
      rw [range_move, image_inter (φ.injective_at 1)]
      ext p
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hp⟩
        exact ⟨⟨q, hq, rfl⟩, q, (hφ q).symm.trans_lt hp, rfl⟩
      · rintro ⟨hp, q, hq, rfl⟩
        exact ⟨hp, (hφ q).trans_lt hq⟩
    rw [show range A.curve ∩ {p | p 0 < 0} = range N'.curve ∩ {p | p 0 < 0} from ?_,
      hN', hside N χ (fun p => by rw [hχ, straightenMap_zero]),
      hside M ψ (fun p => by rw [hψ, straightenMap_zero]), hr]
    · exact image_congr fun p hp => (hagree p (le_of_lt hp.2)).symm
    · ext p
      constructor <;> rintro ⟨⟨t, rfl⟩, hp⟩ <;> refine ⟨?_, hp⟩
      · obtain ⟨u, hu, e⟩ := A.periodic_curve.exists_mem_Ico one_pos t (-(1 / 2))
        rw [e] at hp ⊢
        have hu2 : |u| ≤ 1 / 2 := abs_le.2 ⟨hu.1, by linarith [hu.2]⟩
        rcases le_or_gt |u| (1 / 4) with h | h
        · exfalso
          rw [mem_ofPred_eq, hAin u h, unknot_curve] at hp
          simp only [Matrix.cons_val_zero] at hp
          have := abs_le.1 h
          linarith [cos_nonneg_of_mem_Icc (x := 2 * π * u)
            ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩]
        · exact ⟨u, (hAout u h.le hu2).symm⟩
      · obtain ⟨u, hu, e⟩ := N'.periodic_curve.exists_mem_Ico one_pos t (-(1 / 2))
        rw [e] at hp ⊢
        have hu2 : |u| ≤ 1 / 2 := abs_le.2 ⟨hu.1, by linarith [hu.2]⟩
        rcases le_or_gt |u| (1 / 4) with h | h
        · rw [mem_ofPred_eq, hN'0] at hp; linarith [hNge u h]
        · exact ⟨u, hAout u h.le hu2⟩

end Canon.Knot
