import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgerySpatialPart
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A loop from space along a tube of a surgery

A small horizontal arc through a point of a tube, in the coordinates of the tube, closes up in
space to a loop that goes once along the tube and meets the meridian slice of the point there only.

## Main results

* `Canon.Link.IsSurgeryGluing.eventually_exists_crossingLoop`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

open HopfPair

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

namespace Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Small horizontal arcs close up in space to loops along the tube. -/
theorem IsSurgeryGluing.eventually_exists_crossingLoop [Nonempty ↥L.complement]
    (g : L.IsSurgeryGluing o τ ψ σ) {T : Circle × ℂ → M} (hT : IsOpenEmbedding T) {a : ℝ} {w₁ : ℂ}
    (hw₁ : ‖w₁‖ < 1 / 4) {ρ : ℝ} (hρ : 0 < ρ) {F : V3 → V3} (hFc : Continuous F)
    (hF : ∀ v, ∃ h : F v ∈ L.complement, v ∈ closedBall 0 ρ →
      g.spatial ⟨F v, h⟩ = T (Circle.exp (a + v 1), w₁ + ⟨v 2, v 0⟩)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (c : ℝ → V3) (Θ : ℝ → ℝ) (w : ℝ → ℂ),
      Continuous c ∧ Function.Periodic c 1 ∧ Continuous Θ ∧ Continuous w ∧
      Θ 1 = Θ 0 + 2 * Real.pi ∧ w 1 = w 0 ∧
      (∀ t, |t| ≤ 1 / 4 → c t = F (r • (horizontalCircle t - horizontalCircle 0))) ∧
      (∀ t ∈ Icc (1 / 4 : ℝ) (1 - 1 / 4), c t ≠ F 0) ∧
      (∀ t, c t ∈ L.complement) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ h : c t ∈ L.complement,
        g.spatial ⟨c t, h⟩ = T (Circle.exp (Θ t), w t) ∧ ‖w t‖ < 1 / 2 ∧
          (Circle.exp (Θ t) = Circle.exp a → w t = w₁) := by
  have hpi := Real.pi_pos
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (ρ / 2) (1 / 8) by positivity)] with r hr
  obtain ⟨hr0, hrρ, hr8⟩ : 0 < r ∧ r < ρ / 2 ∧ r < 1 / 8 :=
    ⟨hr.1, hr.2.trans_le (min_le_left _ _), hr.2.trans_le (min_le_right _ _)⟩
  let P₁ : ℝ → V3 := fun t => r • (horizontalCircle t - horizontalCircle 0)
  have hP₁c : Continuous P₁ :=
    (contDiff_horizontalCircle.continuous.sub continuous_const).const_smul r
  have hP₁p : Function.Periodic P₁ 1 := fun t => by simp only [P₁, periodic_horizontalCircle t]
  have hP₁m : ∀ t, P₁ t ∈ closedBall (0 : V3) ρ := fun t => by
    have h1 : ∀ s, ‖horizontalCircle s‖ = 1 := fun s => by
      simp [horizontalCircle, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    have := norm_sub_le (horizontalCircle t) (horizontalCircle 0)
    rw [h1, h1] at this
    nlinarith
  let Θ₁ : ℝ → ℝ := fun t => a + r * Real.sin (2 * Real.pi * t)
  let w₂ : ℝ → ℂ := fun t => w₁ + ⟨0, r * (Real.cos (2 * Real.pi * t) - 1)⟩
  have hw₂c : Continuous w₂ := continuous_const.add
    (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun t => ((0 : ℝ), r * (Real.cos (2 * Real.pi * t) - 1))) (by fun_prop))
  have hw₂n : ∀ t, ‖w₂ t‖ < 1 / 2 := fun t => by
    have h1 : ‖(⟨0, r * (Real.cos (2 * Real.pi * t) - 1)⟩ : ℂ)‖ ≤ 2 * r := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_zero, zero_add, abs_mul, abs_of_pos hr0, mul_comm 2 r]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) hr0.le
      exact ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * t)],
        by linarith [Real.cos_le_one (2 * Real.pi * t)]⟩
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hF₁ : ∀ t, ∀ h : F (P₁ t) ∈ L.complement,
      g.spatial ⟨F (P₁ t), h⟩ = T (Circle.exp (Θ₁ t), w₂ t) := fun t h => by
    obtain ⟨h', e⟩ := hF (P₁ t)
    rw [e (hP₁m t)]
    simp [P₁, Θ₁, w₂, horizontalCircle]
  -- the part outside the slice of the point
  set I₀ : Set ℝ := Ioo a (a + 2 * Real.pi)
  let V : Set M := T '' ((Circle.exp '' I₀) ×ˢ ball (0 : ℂ) (1 / 2))
  have hV : IsOpen V :=
    hT.isOpenMap _ ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).prod isOpen_ball)
  have hVc : IsPreconnected V :=
    ((isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn).prod
      (convex_ball _ _).isPreconnected).image _ hT.continuous.continuousOn
  have hne0 : ∀ x ∈ I₀, Circle.exp x ≠ Circle.exp a := fun x hx e => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have h0 : (0 : ℝ) < m := by
      by_contra hm0
      nlinarith [hx.1]
    have h1 : (m : ℝ) < 1 := by
      by_contra hm1
      nlinarith [hx.2]
    norm_cast at h0 h1
    omega
  let θ : Circle → ℝ := fun z =>
    a + Real.pi + Complex.arg ((z * Circle.exp (-(a + Real.pi)) : Circle) : ℂ)
  have hθ : ∀ x ∈ I₀, θ (Circle.exp x) = x := fun x hx => by
    simp only [θ, ← Circle.exp_add, Circle.coe_exp]
    rw [Complex.arg_exp, Complex.mul_I_im, Complex.ofReal_re,
      (toIocMod_eq_self _).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    ring
  have hθc : ∀ z ∈ Circle.exp '' I₀, ContinuousAt θ z := by
    rintro _ ⟨x, hx, rfl⟩
    refine continuousAt_const.add
      ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩)).comp
        (f := fun z : Circle => ((z * Circle.exp (-(a + Real.pi)) : Circle) : ℂ)) (by fun_prop))
    · rw [← Circle.exp_add, Circle.coe_exp, Complex.arg_exp, Complex.mul_I_im, Complex.ofReal_re,
        (toIocMod_eq_self _).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      linarith [hx.2]
    · exact Circle.coe_ne_zero _
  have hends : ∀ x : ℝ, x ∈ I₀ → ∀ t, Circle.exp (Θ₁ t) = Circle.exp x →
      T (Circle.exp (Θ₁ t), w₂ t) ∈ V ∩ range g.spatial := fun x hx t e =>
    ⟨⟨_, ⟨⟨x, hx, e.symm⟩, mem_ball_zero_iff.2 (hw₂n t)⟩, rfl⟩, _, hF₁ t (hF _).1⟩
  have hxA : a + r ∈ I₀ := ⟨by linarith, by linarith [Real.two_le_pi]⟩
  have hxB : a + 2 * Real.pi - r ∈ I₀ := ⟨by linarith [Real.two_le_pi], by linarith⟩
  have hsA : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsB : Real.sin (2 * Real.pi * (3 / 4)) = -1 := by
    rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hΘA : Θ₁ (1 / 4) = a + r := by simp only [Θ₁, hsA, mul_one]
  have hΘB : Θ₁ (3 / 4) + 2 * Real.pi = a + 2 * Real.pi - r := by
    simp only [Θ₁, hsB]; ring
  have hexp : ∀ x : ℝ, Circle.exp (x + 2 * Real.pi) = Circle.exp x := fun x => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨Pa, hPa⟩ := (g.isPathConnected_inter_spatial hV hVc
      (((nonempty_Ioo.2 (by linarith)).image _).prod (nonempty_ball.2 (by norm_num)) |>.image _)
    ).joinedIn _ (hends _ hxA (1 / 4) (congrArg _ hΘA)) _
      (hends _ hxB (3 / 4) (by rw [← hΘB, hexp]))
  -- its lift and its image in space
  let πM : M → ↥L.complement :=
    (g.isOpenEmbedding_spatial.toOpenPartialHomeomorph g.spatial).symm
  have hπMc : ContinuousOn πM (range g.spatial) := by
    simpa [πM] using
      (g.isOpenEmbedding_spatial.toOpenPartialHomeomorph g.spatial).symm.continuousOn
  have hπM : ∀ p ∈ range g.spatial, g.spatial (πM p) = p := fun p hp =>
    (g.isOpenEmbedding_spatial.toOpenPartialHomeomorph g.spatial).right_inv (by simpa using hp)
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  let invT : M → Circle × ℂ := (hT.toOpenPartialHomeomorph T).symm
  have hinvT : ∀ p, invT (T p) = p := fun p => by
    simpa [invT] using (hT.toOpenPartialHomeomorph T).left_inv (by simp : p ∈ _)
  let E : ℝ → M := Pa.extend
  let s₀ : ℝ → ℝ := fun t => 2 * (t - 1 / 4)
  have hE : ∀ t, E t ∈ V ∩ range g.spatial := fun t => hPa _
  have hEc : Continuous fun t => E (s₀ t) := Pa.continuous_extend.comp (by fun_prop)
  have hinvc : Continuous fun t => invT (E (s₀ t)) := by
    refine ContinuousOn.comp_continuous (g := invT) (s := range T) ?_ hEc fun t => ?_
    · simpa [invT] using (hT.toOpenPartialHomeomorph T).symm.continuousOn
    · obtain ⟨p, -, hp⟩ := (hE (s₀ t)).1
      exact ⟨p, hp⟩
  have hEp : ∀ t, (invT (E t)).1 ∈ Circle.exp '' I₀ ∧ ‖(invT (E t)).2‖ < 1 / 2 ∧
      T (invT (E t)) = E t := fun t => by
    obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ := (hE t).1
    rw [← hp, hinvT]
    exact ⟨hp1, mem_ball_zero_iff.1 hp2, rfl⟩
  let Θ₂ : ℝ → ℝ := fun t => θ (invT (E (s₀ t))).1
  have hΘ₂c : Continuous Θ₂ := continuous_iff_continuousAt.2 fun t =>
    (hθc _ (hEp _).1).comp (f := fun t => (invT (E (s₀ t))).1) hinvc.fst.continuousAt
  have hΘ₂ : ∀ t, Θ₂ t ∈ I₀ ∧ Circle.exp (Θ₂ t) = (invT (E (s₀ t))).1 := fun t => by
    obtain ⟨x, hx, e⟩ := (hEp (s₀ t)).1
    simp only [Θ₂, ← e, hθ x hx]
    exact ⟨hx, trivial⟩
  have hE0 : E (s₀ (1 / 4)) = T (Circle.exp (a + r), w₂ (1 / 4)) := by
    show Pa.extend _ = _
    rw [show s₀ (1 / 4) = 0 by simp [s₀], Path.extend_zero, hΘA]
  have hE1 : E (s₀ (3 / 4)) = T (Circle.exp (a + 2 * Real.pi - r), w₂ (3 / 4)) := by
    rw [← hΘB, hexp]
    show Pa.extend _ = _
    rw [show s₀ (3 / 4) = 1 by simp only [s₀]; norm_num, Path.extend_one]
  let f : ℝ → V3 := fun t => if t ≤ 1 / 4 then F (P₁ t) else
    if t ≤ 3 / 4 then (πM (E (s₀ t))).1 else F (P₁ t)
  let Θ : ℝ → ℝ := fun t => if t ≤ 1 / 4 then Θ₁ t else
    if t ≤ 3 / 4 then Θ₂ t else Θ₁ t + 2 * Real.pi
  let w : ℝ → ℂ := fun t => if t ≤ 1 / 4 then w₂ t else
    if t ≤ 3 / 4 then (invT (E (s₀ t))).2 else w₂ t
  have hπF : ∀ t, (πM (T (Circle.exp (Θ₁ t), w₂ t))).1 = F (P₁ t) := fun t => by
    obtain ⟨h, -⟩ := hF (P₁ t)
    rw [← hF₁ t h]
    exact congrArg Subtype.val (g.isOpenEmbedding_spatial.injective (hπM _ ⟨_, rfl⟩))
  have hfc : Continuous f := by
    have hm : Continuous fun t => (πM (E (s₀ t))).1 := continuous_subtype_val.comp
      (hπMc.comp_continuous hEc fun t => (hE _).2)
    refine Continuous.if_le (hFc.comp hP₁c) (Continuous.if_le hm (hFc.comp hP₁c) continuous_id
      continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
    · subst ht
      rw [hE1, ← hΘB, hexp]
      exact hπF _
    · subst ht
      rw [if_pos (by norm_num), hE0, ← hΘA]
      exact (hπF _).symm
  have hΘc : Continuous Θ := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le hΘ₂c (by fun_prop) continuous_id
      continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
    · subst ht
      rw [hΘB]
      simp only [Θ₂, hE1, hinvT]
      exact hθ _ hxB
    · subst ht
      rw [if_pos (by norm_num), hΘA]
      simp only [Θ₂, hE0, hinvT]
      exact (hθ _ hxA).symm
  have hwc : Continuous w := by
    refine Continuous.if_le hw₂c (Continuous.if_le hinvc.snd hw₂c continuous_id
      continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
    · subst ht
      rw [hE1, hinvT]
    · subst ht
      rw [if_pos (by norm_num), hE0, hinvT]
  have h01 : f 1 = f 0 := by
    simp only [f]
    norm_num
    exact congrArg F (by simpa using hP₁p 0)
  refine ⟨fun t => f (Int.fract t), Θ, w,
    ContinuousOn.comp_fract'' hfc.continuousOn h01.symm, fun t => by simp,
    hΘc, hwc, ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun t ht h => ?_⟩
  · simp only [Θ]
    norm_num
    simp [Θ₁]
  · simp only [w]
    norm_num
    simp [w₂]
  · -- near the arc
    have hfr := Int.fract_nonneg t
    have hfr' := Int.fract_lt_one t
    rw [show F (r • (horizontalCircle t - horizontalCircle 0)) = F (P₁ (Int.fract t)) from by
      rw [show Int.fract t = t - (⌊t⌋ : ℝ) * 1 by rw [mul_one]; rfl, hP₁p.sub_int_mul_eq]]
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    show f (Int.fract t) = _
    rcases lt_or_ge t 0 with h0 | h0
    · have : Int.fract t = t + 1 := Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by simp⟩
      simp only [f, this]
      split_ifs with h h'
      · rfl
      · obtain rfl : t = -1 / 4 := by linarith
        rw [show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num, hE1, ← hΘB, hexp]
        exact hπF _
      · rfl
    · rw [Int.fract_eq_self.2 ⟨h0, by linarith⟩]
      simp only [f, if_pos h2]
  · -- off the point
    show f (Int.fract t) ≠ F 0
    rw [Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    intro e
    obtain ⟨h₀, e₀⟩ := hF 0
    have e₀' : g.spatial ⟨F 0, h₀⟩ = T (Circle.exp a, w₁) := by
      rw [e₀ (mem_closedBall_self hρ.le)]
      simp [show (⟨(0 : ℝ), 0⟩ : ℂ) = 0 from rfl]
    by_cases h : t ≤ 1 / 4
    · simp only [f, if_pos h] at e
      have h1 : T (Circle.exp (Θ₁ t), w₂ t) = T (Circle.exp a, w₁) := by
        rw [← e₀', ← hF₁ t (hF _).1]
        exact congrArg g.spatial (Subtype.ext e)
      obtain rfl : t = 1 / 4 := le_antisymm h ht.1
      exact hne0 _ hxA (hΘA ▸ congrArg Prod.fst (hT.injective h1))
    · simp only [f, if_neg h, if_pos (show t ≤ 3 / 4 by linarith [ht.2])] at e
      have h1 : E (s₀ t) = T (Circle.exp a, w₁) := by
        rw [← e₀', ← hπM _ (hE (s₀ t)).2]
        exact congrArg g.spatial (Subtype.ext e)
      have h2 := (hΘ₂ t).2
      rw [h1, hinvT] at h2
      exact hne0 _ (hΘ₂ t).1 h2
  · show f (Int.fract t) ∈ _
    simp only [f]
    split_ifs
    exacts [(hF _).1, (πM _).2, (hF _).1]
  · -- the coordinates along the tube
    have hf : ∀ t, ∀ h : f t ∈ L.complement, g.spatial ⟨f t, h⟩ = T (Circle.exp (Θ t), w t) := by
      intro t h
      simp only [f] at h ⊢
      simp only [Θ, w]
      split_ifs at h ⊢
      · exact hF₁ t h
      · rw [(hΘ₂ t).2, (hEp _).2.2]
        exact hπM _ (hE _).2
      · rw [hexp]
        exact hF₁ t h
    have hft : f (Int.fract t) = f t := by
      rcases ht.2.lt_or_eq with h1 | h1
      · rw [Int.fract_eq_self.2 ⟨ht.1, h1⟩]
      · rw [h1, Int.fract_one, h01]
    refine ⟨(congrArg g.spatial (Subtype.ext hft :
      (⟨_, h⟩ : ↥L.complement) = ⟨f t, hft ▸ h⟩)).trans (hf t _), ?_, fun e => ?_⟩
    · simp only [w]
      split_ifs
      exacts [hw₂n _, (hEp _).2.1, hw₂n _]
    · have hmid : ∀ x : ℝ, x ∈ Icc (-1 / 4 : ℝ) (1 / 4) → Circle.exp (Θ₁ x) = Circle.exp a →
          w₂ x = w₁ := fun x hx e => by
        have hs : Real.sin (2 * Real.pi * x) = 0 := by
          obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
          simp only [Θ₁] at hm
          have h1 : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
            rw [show (m : ℝ) * (2 * Real.pi) = r * Real.sin (2 * Real.pi * x) by linarith,
              abs_mul, abs_of_pos hr0]
            exact (mul_le_of_le_one_right hr0.le (Real.abs_sin_le_one _)).trans_lt
              (by linarith [Real.two_le_pi])
          rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
          have h2 : |(m : ℝ)| < 1 := by nlinarith
          norm_cast at h2
          obtain rfl : m = 0 := Int.abs_lt_one_iff.1 h2
          simpa [hr0.ne'] using hm
        have hc : Real.cos (2 * Real.pi * x) = 1 := by
          have h0 := Real.cos_nonneg_of_mem_Icc (x := 2 * Real.pi * x)
            ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
          have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
          rw [hs] at h1
          nlinarith
        simp [w₂, hc, show (⟨(0 : ℝ), 0⟩ : ℂ) = 0 from rfl]
      simp only [Θ, w] at e ⊢
      split_ifs at e ⊢ with h1 h2
      · exact hmid t ⟨by linarith [ht.1], h1⟩ e
      · exact absurd e (hne0 _ (hΘ₂ t).1)
      · rw [hexp] at e
        have e2 : 2 * Real.pi * (t - 1) = 2 * Real.pi * t - 2 * Real.pi := by ring
        have := hmid (t - 1) ⟨by linarith, by linarith [ht.2]⟩ (by
          simpa only [Θ₁, e2, Real.sin_sub_two_pi] using e)
        simpa only [w₂, e2, Real.cos_sub_two_pi] using this

end Link

end Canon
