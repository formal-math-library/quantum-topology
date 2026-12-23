import Canon.Other.Proofs.Lemmas.Knot.PlaneReidemeister.EventDiagrams
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CuspEvent

/-!
# A cusp is a first move

Diagrams at times on the two sides of a cusp of a moving link differ, up to isotopy of the plane,
by one first Reidemeister move.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- A moving plane curve with zero velocity and nonzero acceleration at a parameter moves away
from that point with increasing distance. -/
theorem eventually_radialRate_pos_of_critical {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    {τ₀ s : ℝ} (h₁ : partialParam f (τ₀, s) = 0) (h₂ : partialParam (partialParam f) (τ₀, s) ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < r * radialRate (f (τ₀, s))
      (f (τ₀, s + r)) (partialParam f (τ₀, s + r)) := by
  set x₀ := f (τ₀, s)
  set p : ℝ → ℝ × ℝ := fun r => f (τ₀, s + r)
  set q : ℝ → ℝ × ℝ := fun r => partialParam (f) (τ₀, s + r)
  set q' : ℝ → ℝ × ℝ := fun r => partialParam (partialParam (f)) (τ₀, s + r)
  have hp : ∀ r, HasDerivAt p (q r) r := fun r =>
    (hasDerivAt_param (hf.differentiable (by simp) (τ₀, s + r))).comp_const_add s r
  have hq : ∀ r, HasDerivAt q (q' r) r := fun r =>
    (hasDerivAt_param ((contDiff_partialParam (hf)).differentiable (by simp)
      (τ₀, s + r))).comp_const_add s r
  let dot : ℝ × ℝ → ℝ × ℝ → ℝ := fun v w => v.1 * w.1 + v.2 * w.2
  have hdot : ∀ {f f' : ℝ → ℝ × ℝ} (w : ℝ × ℝ) (r : ℝ), HasDerivAt f (f' r) r →
      HasDerivAt (fun u => dot (f u) w) (dot (f' r) w) r := fun {f f'} w r hf =>
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hf).mul_const w.1).add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hf).mul_const w.2)
  -- the acceleration keeps its direction nearby
  obtain ⟨δ, hδ, hpos⟩ : ∃ δ > 0, ∀ u v, |u| ≤ δ → |v| ≤ δ → 0 < dot (q' u) (q' v) := by
    have hc : Continuous fun z : ℝ × ℝ => dot (q' z.1) (q' z.2) := by
      have := (contDiff_partialParam (contDiff_partialParam (hf))).continuous
      simp only [dot, q']
      fun_prop
    have h0 : 0 < dot (q' 0) (q' 0) := by
      simp only [dot, q', add_zero, ← pow_two]
      rcases not_and_or.1 (fun e : _ ∧ _ => h₂ (Prod.ext e.1 e.2)) with e | e
      exacts [add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero e) (sq_nonneg _),
        add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero e)]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto (0, 0)).eventually (lt_mem_nhds h0))
    refine ⟨δ / 2, half_pos hδ, fun u v hu hv => hball (y := (u, v)) ?_⟩
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (by linarith) (by linarith)
  have hp0 : p 0 = x₀ := by simp [p, x₀]
  have hq0 : q 0 = 0 := by simp [q, h₁]
  -- the velocity along a nearby acceleration has the sign of the parameter
  have hvel : ∀ u v, |u| ≤ δ → |v| ≤ δ → u ≠ 0 → 0 < u * dot (q u) (q' v) := by
    intro u v hu hv hu0
    have hd : ∀ r, HasDerivAt (fun r => dot (q r) (q' v)) (dot (q' r) (q' v)) r := fun r =>
      hdot (f' := q') (q' v) r (hq r)
    have hmono : StrictMonoOn (fun r => dot (q r) (q' v)) (Icc (-δ) δ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun r _ => (hd r).continuousAt.continuousWithinAt) fun r hr => ?_
      rw [interior_Icc] at hr
      rw [(hd r).deriv]
      exact hpos r v (abs_le.2 ⟨hr.1.le, hr.2.le⟩) hv
    have h0 : dot (q 0) (q' v) = 0 := by simp [dot, hq0]
    have hu' := abs_le.1 hu
    rcases lt_or_gt_of_ne hu0 with h | h
    · have := hmono ⟨hu'.1, hu'.2⟩ ⟨by linarith, hδ.le⟩ h
      simp only [h0] at this
      exact mul_pos_of_neg_of_neg h this
    · have := hmono ⟨by linarith, hδ.le⟩ ⟨hu'.1, hu'.2⟩ h
      simp only [h0] at this
      exact mul_pos h this
  -- so the displacement stays along the acceleration
  have hdisp : ∀ u, |u| ≤ δ → u ≠ 0 → 0 < dot (p u - x₀) (q' u) := by
    intro u hu hu0
    have hd : ∀ r, HasDerivAt (fun r => dot (p r - x₀) (q' u)) (dot (q r) (q' u)) r := fun r =>
      hdot (f' := q) (q' u) r ((hp r).sub_const x₀)
    have h0 : dot (p 0 - x₀) (q' u) = 0 := by simp [dot, hp0]
    have hu' := abs_le.1 hu
    rcases lt_or_gt_of_ne hu0 with h | h
    · have := (strictAntiOn_of_deriv_neg (convex_Icc u 0)
        (fun r _ => (hd r).continuousAt.continuousWithinAt) fun r hr => by
          rw [interior_Icc] at hr
          rw [(hd r).deriv]
          have := hvel r u (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩) hu hr.2.ne
          exact neg_of_mul_pos_right this hr.2.le) (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h
      simpa [h0] using this
    · have := (strictMonoOn_of_deriv_pos (convex_Icc 0 u)
        (fun r _ => (hd r).continuousAt.continuousWithinAt) fun r hr => by
          rw [interior_Icc] at hr
          rw [(hd r).deriv]
          have := hvel r u (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩) hu hr.1.ne'
          exact pos_of_mul_pos_right this hr.1.le) (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h
      simpa [h0] using this
  -- hence the radial rate increases on both sides
  set g : ℝ → ℝ := fun r => dot (p r - x₀) (q r)
  have hg : ∀ r, HasDerivAt g (dot (q r) (q r) + dot (p r - x₀) (q' r)) r := fun r => by
    have hx := ((hp r).sub_const x₀)
    refine ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hx).mul
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hq r))).add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hx).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hq r)))).congr_deriv ?_
    simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      dot]
    ring
  have hg0 : g 0 = 0 := by simp [g, dot, hp0]
  have hderiv : ∀ r, |r| ≤ δ → r ≠ 0 → 0 < deriv g r := fun r hr hr0 => by
    rw [(hg r).deriv]
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (hdisp r hr hr0)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr hr0
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
  have hr' := abs_lt.1 hr
  show 0 < r * g r
  rcases lt_or_gt_of_ne hr0 with h | h
  · refine mul_pos_of_neg_of_neg h (hg0 ▸ strictMonoOn_of_deriv_pos (convex_Icc r 0)
      (fun u _ => (hg u).continuousAt.continuousWithinAt) (fun u hu => ?_)
      (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h)
    rw [interior_Icc] at hu
    exact hderiv u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) hu.2.ne
  · refine mul_pos h (hg0 ▸ strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      (fun u _ => (hg u).continuousAt.continuousWithinAt) (fun u hu => ?_)
      (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h)
    rw [interior_Icc] at hu
    exact hderiv u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) hu.1.ne'

namespace CurveFamily

variable {F : CurveFamily} {τ₀ : ℝ}

/-- A branch with zero velocity and nonzero acceleration at a parameter moves away from that
point with increasing distance. -/
theorem eventually_radialRate_pos_of_eq_zero (i : Fin F.numComponents) (s : ℝ)
    (h₁ : partialParam (F.plane i) (τ₀, s) = 0)
    (h₂ : partialParam (partialParam (F.plane i)) (τ₀, s) ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < r * radialRate (F.plane i (τ₀, s))
      (F.plane i (τ₀, s + r)) (partialParam (F.plane i) (τ₀, s + r)) :=
  Canon.eventually_radialRate_pos_of_critical (F.contDiff_plane i) h₁ h₂

variable {x : Fin F.numComponents × ℝ}

/-- At a cusp the projection is not in general position. -/
lemma IsCuspAt.not_isGeneric (h : F.IsCuspAt τ₀ x) (hτ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ¬ (F.link hτ).IsGeneric :=
  fun hg => hg.immersed x.1 x.2 (by rw [deriv_link_shadow hτ]; exact h.eq_zero)

/-- Diagrams on the two sides of a cusp differ by a first move. -/
theorem IsCuspAt.exists_isOmega1 (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) (h : F.IsCuspAt τ₀ x) :
    ∃ V ∈ 𝓝 τ₀, ∀ τ ∈ V, ∀ τ' ∈ V, (τ - τ₀) * (τ' - τ₀) < 0 →
      ∀ (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) (D D' : PlaneDiagram),
        D.IsProjectionOf (F.link hτ) → D'.IsProjectionOf (F.link hτ') →
          ∃ E E', D.IsIsotopic E ∧ D'.IsIsotopic E' ∧ E.IsOmega1 E' := by
  have hunf := h.exists_unfolding
  obtain ⟨i, s₀⟩ := x
  have hI₀ : τ₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ₀
  simp only at hunf
  -- a window in which nothing else happens
  obtain ⟨l₁, r₁, κ₁, -, hl₁, hr₁, -, hκ₁, hev₁⟩ := hunf (1 / 4) (by norm_num)
  obtain ⟨ε, hε, hεb⟩ : ∃ ε > 0, ε < min (s₀ - l₁) (r₁ - s₀) :=
    exists_between (lt_min (sub_pos.2 hl₁) (sub_pos.2 hr₁))
  rw [lt_min_iff] at hεb
  set x₀ := F.plane i (τ₀, s₀)
  have hoff : ∀ l t, F.plane l (τ₀, t) ≠ x₀ → partialParam (F.plane l) (τ₀, t) ≠ 0 :=
    fun l t ht h0 => ht (plane_eq_of_sameParam (h.sameParam (l, t) h0) τ₀)
  obtain ⟨R, -, arc, hwin, -, -, hev⟩ := exists_eventDiagrams hI₀
    (fun _ : Fin 1 => (i, s₀)) (x₀ := x₀)
    (fun p => ⟨fun hp => ⟨0, by_contra fun hs => h.not_isMeeting p ⟨hp.symm, hs⟩⟩,
      fun ⟨_, hl⟩ => plane_eq_of_sameParam hl τ₀⟩)
    (fun a b _ => Subsingleton.elim a b)
    (fun _ => eventually_radialRate_pos_of_eq_zero i s₀ h.eq_zero
      fun e => h.third_ne (by simp [e, Link.planeCross]))
    hoff (fun p q hm _ => ⟨h.cross_ne p q hm, fun r hr => h.noTriple p q r hm hr⟩)
    (fun l l' s _ t _ heq => by
      by_cases hst : SameParam (l, s) (l', t)
      · by_cases hp : partialParam (F.plane l) (τ₀, s) = 0
        · exact Or.inr (Or.inr ((h.eventually_not_isMeeting hst hp).mono
            fun w hw hm => absurd hm hw))
        · exact Or.inl ⟨hst, hp⟩
      · exact Or.inr (Or.inl (h.cross_ne _ _ ⟨heq, hst⟩)))
    hε
  obtain ⟨hc, hL, hU, hLs, hUs⟩ := hwin 0
  simp only at hc hL hU hLs hUs
  have hin : ∀ {u}, u ∈ Ioo (arc 0).start (arc 0).finish → u ∈ Icc l₁ r₁ := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  -- the loop forms inside the arc
  obtain ⟨m, hm, hmb⟩ : ∃ m > 0, m < min (s₀ - (arc 0).start) ((arc 0).finish - s₀) :=
    exists_between (lt_min (sub_pos.2 hLs) (sub_pos.2 hUs))
  rw [lt_min_iff] at hmb
  obtain ⟨l₂, r₂, κ₂, hl₂, -, -, hr₂, hκ₂, hev₂⟩ := hunf m hm
  have hsub : ∀ {u}, l₂ ≤ u → u ≤ r₂ → u ∈ Ioo (arc 0).start (arc 0).finish := fun h₁ h₂ =>
    ⟨by linarith, by linarith⟩
  obtain ⟨V, hV, hVgood⟩ := eventually_iff_exists_mem.1 (hev.and (hev₁.and hev₂))
  have hκ : ∀ τ ∈ V, κ₂ * (τ - τ₀) < 0 → κ₁ * (τ - τ₀) < 0 := fun τ hτ hs => by
    obtain ⟨-, h₁, h₂⟩ := hVgood τ hτ
    obtain ⟨u, v, hlu, huv, hvr, he, -⟩ := h₂.2.2 hs
    exact not_le.1 fun hp => huv.ne
      (h₁.1 hp (hin (hsub hlu (huv.le.trans hvr))) (hin (hsub (hlu.trans huv.le) hvr)) he)
  have hκs : 0 < κ₁ * κ₂ := mul_pos_of_sides hκ₂ hV hκ
  -- the crossings in the disc at a time near the cusp
  have key : ∀ τ ∈ V, ∀ (hτ : τ ∈ Icc (0 : ℝ) 1) (D : PlaneDiagram),
      D.IsProjectionOf (F.link hτ) → ∃ E, ∃ e : Fin F.numComponents ≃ Fin E.numComponents,
        D.IsIsotopic E ∧ F.IsPulledBack τ₀ τ x₀ R arc E e ∧
        (0 < κ₂ * (τ - τ₀) → E.selfCrossings ((arc 0).map e) = ∅) ∧
        (κ₂ * (τ - τ₀) < 0 → (E.selfCrossings ((arc 0).map e)).encard = 1) := by
    intro τ hτV hτ D hD
    obtain ⟨hev, h₁, h₂⟩ := hVgood τ hτV
    obtain ⟨E, e, hiso, hE⟩ := hev hτ D hD
    refine ⟨E, e, hiso, hE, fun hs => ?_, fun hs => ?_⟩
    · rw [hE.selfCrossings_eq, Set.eq_empty_iff_forall_notMem]
      rintro ⟨s, t⟩ ⟨hl, hst, hr, he⟩
      rw [hc] at he
      refine hst.ne (h₁.1 (le_of_lt ?_) (hin ⟨hl, hst.trans hr⟩) (hin ⟨hl.trans hst, hr⟩) he)
      exact pos_of_mul_pos_left (b := κ₂ * κ₂) (by nlinarith [mul_pos hκs hs]) (mul_self_nonneg _)
    · obtain ⟨u, v, hlu, huv, hvr, he, -, -⟩ := h₂.2.2 hs
      obtain ⟨p, q, -, -, -, -, -, huniq⟩ := h₁.2.2 (hκ τ hτV hs)
      have hu := hsub hlu (huv.le.trans hvr)
      have hv := hsub (hlu.trans huv.le) hvr
      obtain ⟨rfl, rfl⟩ := huniq u (hin hu) v (hin hv) huv he
      have hset : E.selfCrossings ((arc 0).map e) = {(u, v)} := by
        rw [hE.selfCrossings_eq]
        ext ⟨s, t⟩
        rw [Set.mem_ofPred_eq, hc, Set.mem_singleton_iff, Prod.ext_iff (x := (s, t))]
        refine ⟨fun ⟨hl, hst, hr, hst'⟩ =>
          huniq s (hin ⟨hl, hst.trans hr⟩) t (hin ⟨hl.trans hst, hr⟩) hst hst', ?_⟩
        rintro ⟨rfl, rfl⟩
        exact ⟨hu.1, huv, hv.2, he⟩
      rw [hset, Set.encard_singleton]
  refine ⟨V, hV, fun τ hτV τ' hτV' hside hτ hτ' D D' hD hD' => ?_⟩
  obtain ⟨E, e, hiso, hE, hnone, hone⟩ := key τ hτV hτ D hD
  obtain ⟨E', e', hiso', hE', hnone', hone'⟩ := key τ' hτV' hτ' D' hD'
  refine ⟨E, E', hiso, hiso', ?_⟩
  have hadd : ∀ {G G' : PlaneDiagram} {f : Fin F.numComponents ≃ Fin G.numComponents}
      {f' : Fin F.numComponents ≃ Fin G'.numComponents} {σ σ' : ℝ},
      F.IsPulledBack τ₀ σ x₀ R arc G f → F.IsPulledBack τ₀ σ' x₀ R arc G' f' →
      G.selfCrossings ((arc 0).map f) = ∅ → (G'.selfCrossings ((arc 0).map f')).encard = 1 →
      G.AddsCurl G' := fun {G G' f f' σ σ'} hG hG' h0 h1 =>
    ⟨f.symm.trans f', fun a => (arc a).map f, hG.isLocalChange hG', h0,
      by simpa [DiagramArc.map] using h1⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hκ₂ (left_ne_zero_of_mul hside.ne)) with hs | hs
  · exact Or.inr (hadd hE' hE (hnone' (pos_of_mul_pos_left (b := (τ - τ₀) * (τ - τ₀))
      (by nlinarith [mul_neg_of_pos_of_neg (mul_self_pos.2 hκ₂) hside]) (mul_self_nonneg _)))
      (hone hs))
  · refine Or.inl (hadd hE hE' (hnone hs) (hone' ?_))
    by_contra hs'
    nlinarith [mul_nonneg hs.le (not_lt.1 hs'), mul_neg_of_pos_of_neg (mul_self_pos.2 hκ₂) hside]

/-- A cusp needs only first moves and plane isotopies. -/
theorem IsCuspAt.isPlaneStepAt {R : PlaneDiagram → PlaneDiagram → Prop}
    (hI : ∀ D D', PlaneDiagram.IsIsotopic D D' → R D D')
    (h1 : ∀ D D', PlaneDiagram.IsOmega1 D D' → R D D') (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    (h : F.IsCuspAt τ₀ x) : F.IsPlaneStepAt R τ₀ := by
  obtain ⟨U, hU, hgen, -⟩ := h.isJoinedAt (free := ()) hτ₀ (F.isMarking_const ())
    (Eventually.of_forall fun _ => rfl)
  refine isPlaneStepAt_of_sides hI (fun _ => h.not_isGeneric _) (eventually_of_mem hU hgen) ?_
  obtain ⟨V, hV, hmove⟩ := h.exists_isOmega1 hτ₀
  refine ⟨V, hV, fun τ hτV τ' hτV' hs hτ hτ' D D' hD hD' => ?_⟩
  obtain ⟨E, E', hE, hE', hm⟩ := hmove τ hτV τ' hτV' hs hτ hτ' D D' hD hD'
  exact ((Relation.ReflTransGen.single (hI _ _ hE)).tail (h1 _ _ hm)).tail (hI _ _ hE'.symm)

end CurveFamily

end Canon
