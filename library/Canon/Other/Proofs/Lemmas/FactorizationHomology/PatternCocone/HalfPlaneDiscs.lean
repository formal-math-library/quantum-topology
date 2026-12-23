import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.RoundDiscs
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations

/-!
# Round discs in the upper half plane

Discs which are round in the developed coordinate with real positive factors and lie over disjoint
intervals in the upper half plane are there given by their positions. Smaller discs in a row inside
them are again such discs, and so are the halves of the first, all but the first and a renumbering.

## Main definitions

* `Canon.GluingPattern.IsHalfPlaneRound`: round discs over disjoint intervals in the half plane.

## Main results

* `Canon.GluingPattern.IsHalfPlaneRound.position_apply`: the positions of their points.
* `Canon.GluingPattern.IsHalfPlaneRound.precomp`: smaller discs in a row are such discs.
* `Canon.GluingPattern.exists_isHalfPlaneRound`: there are such discs of each number.
-/

open Set Topology Complex Metric

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r s : ℕ}

/-- Discs round in the developed coordinate with real positive factors, in the upper half plane and
over disjoint intervals. -/
structure IsHalfPlaneRound (e : DiscEmbeddings P.orientation r) (a : Fin r → ℝ) : Prop where
  /-- They are round. -/
  isRound : P.IsRound e fun i => (a i : ℂ)
  /-- The factors are positive. -/
  pos : ∀ i, 0 < a i
  /-- They are in the upper half plane. -/
  le_im : ∀ i, a i ≤ (P.position (e.centres i)).im
  /-- They lie over disjoint intervals. -/
  separated : ∀ i j, i ≠ j →
    a i + a j ≤ |(P.position (e.centres i)).re - (P.position (e.centres j)).re|

/-- A point with position in the half plane develops to its position. -/
theorem develop_eq_position {x : P.Surface} (hx : 0 < (P.position x).im) :
    P.develop x = P.position x := by
  have e : P.discMap ⟨P.position x, Or.inl hx⟩ = x := P.injective_position rfl
  calc P.develop x = P.develop (P.discMap ⟨P.position x, Or.inl hx⟩) := by rw [e]
    _ = P.position x := P.develop_discMap _

variable {P} {e : DiscEmbeddings P.orientation r} {a : Fin r → ℝ}

namespace IsHalfPlaneRound

variable (h : P.IsHalfPlaneRound e a)

include h

theorem im_centres_pos (i : Fin r) : 0 < (P.position (e.centres i)).im :=
  (h.pos i).trans_le (h.le_im i)

theorem im_add_mul_pos (i : Fin r) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (P.position (e.centres i) + (a i : ℂ) * z).im := by
  have h₁ : |z.im| < 1 := (abs_im_le_norm z).trans_lt hz
  have h₂ := h.le_im i
  have h₃ := h.pos i
  rw [abs_lt] at h₁
  simp only [add_im, im_ofReal_mul]
  nlinarith

/-- The positions of the points of the discs. -/
theorem position_apply (i : Fin r) (z : PlaneDisc) :
    P.position (e.1 (i, z)) = P.position (e.centres i) + (a i : ℂ) * z := by
  have : PreconnectedSpace PlaneDisc :=
    Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected
  let g : PlaneDisc → P.Surface := fun w => P.discMap
    ⟨P.position (e.centres i) + (a i : ℂ) * w,
      Or.inl (h.im_add_mul_pos i (mem_ball_zero_iff.1 w.2))⟩
  have hg : (fun w : PlaneDisc => e.1 (i, w)) = g := by
    refine (T2Space.isSeparatedMap P.develop).eq_of_comp_eq
      P.isLocalHomeomorph_develop.isLocallyInjective (A := PlaneDisc)
      (e.1.continuous.comp (Continuous.prodMk_right i))
      (P.isOpenEmbedding_discMap.continuous.comp ((continuous_const.add
        (continuous_const.mul continuous_subtype_val)).subtype_mk _))
      (funext fun w => ?_) planeDiscCentre (P.injective_position ?_)
    · simp only [Function.comp_apply, g, develop_discMap, h.isRound i w,
        P.develop_eq_position (h.im_centres_pos i)]
    · simp only [g, position_discMap, planeDiscCentre, mul_zero, add_zero]
      rfl
  rw [congrFun hg z]
  rfl

/-- The positions of the centres of smaller discs. -/
theorem position_centres_precomp (c : DiscConfiguration s r) (j : Fin s) :
    P.position ((c.precomp e).centres j) =
      P.position (e.centres (c.target j)) + (a (c.target j) : ℂ) * c.centre j := by
  show P.position (e.1 (c.toFun (j, planeDiscCentre))) = _
  rw [h.position_apply _ (c.toFun (j, planeDiscCentre)).2]
  simp [DiscConfiguration.toFun, planeDiscCentre]

/-- The real parts of centres of smaller discs in different discs differ by at least the sum of the
factors left outside the centres. -/
theorem abs_re_sub_ge (c : DiscConfiguration s r) {i j : Fin s}
    (hij : c.target i ≠ c.target j) :
    a (c.target i) * ‖c.scale i‖ + a (c.target j) * ‖c.scale j‖ ≤
      |(P.position ((c.precomp e).centres i)).re - (P.position ((c.precomp e).centres j)).re| := by
  rw [h.position_centres_precomp, h.position_centres_precomp]
  simp only [add_re, re_ofReal_mul]
  have h₁ := h.separated _ _ hij
  have hb : ∀ k, |a (c.target k) * (c.centre k).re| ≤ a (c.target k) * (1 - ‖c.scale k‖) :=
    fun k => by
      rw [abs_mul, abs_of_pos (h.pos _)]
      exact mul_le_mul_of_nonneg_left
        ((abs_re_le_norm _).trans (by linarith [c.inside k])) (h.pos _).le
  set x := (P.position (e.centres (c.target i))).re - (P.position (e.centres (c.target j))).re
  set p := a (c.target i) * (c.centre i).re
  set q := a (c.target j) * (c.centre j).re
  have h₂ : |x| ≤ |x + p - q| + |p| + |q| := by
    calc |x| = |(x + p - q) + (-p + q)| := by ring_nf
      _ ≤ |x + p - q| + |-p + q| := abs_add_le _ _
      _ ≤ |x + p - q| + (|p| + |q|) := by
        have := abs_add_le (-p) q
        rw [abs_neg] at this
        linarith
      _ = _ := by ring
  have hi : |p| ≤ _ := hb i
  have hj : |q| ≤ _ := hb j
  rw [show (P.position (e.centres (c.target i))).re + p -
    ((P.position (e.centres (c.target j))).re + q) = x + p - q by simp only [x]; ring]
  nlinarith

/-- Smaller discs in a row inside them. -/
theorem precomp (c : DiscConfiguration s r) {b : Fin s → ℝ} (hb : ∀ j, 0 < b j)
    (hs : ∀ j, c.scale j = b j) (hc : ∀ j, (c.centre j).im = 0) :
    P.IsHalfPlaneRound (c.precomp e) fun j => a (c.target j) * b j where
  isRound := fun j z => by
    have := IsRound.precomp h.isRound c j z
    simpa [hs] using this
  pos j := mul_pos (h.pos _) (hb j)
  le_im j := by
    rw [h.position_centres_precomp]
    simp only [add_im, im_ofReal_mul, hc, mul_zero, add_zero]
    refine le_trans ?_ (h.le_im _)
    have := c.inside j
    rw [hs, norm_real, Real.norm_of_nonneg (hb j).le] at this
    exact mul_le_of_le_one_right (h.pos _).le (by linarith [norm_nonneg (c.centre j)])
  separated i j hij := by
    by_cases ht : c.target i = c.target j
    · rw [h.position_centres_precomp, h.position_centres_precomp, ht]
      simp only [add_re, re_ofReal_mul]
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (h.pos _), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (h.pos _).le
      have := c.separated i j hij ht
      rw [hs, hs, norm_real, norm_real, Real.norm_of_nonneg (hb i).le,
        Real.norm_of_nonneg (hb j).le] at this
      refine this.trans (le_of_eq ?_)
      rw [← sub_re]
      exact (abs_re_eq_norm.2 (by simp [hc])).symm
    · have := h.abs_re_sub_ge c ht
      simpa [hs, abs_of_pos (hb i), abs_of_pos (hb j)] using this

omit h in
/-- The halves of the first disc and the other discs. -/
theorem pair {r : ℕ} {e : DiscEmbeddings P.orientation (r + 1)} {a : Fin (r + 1) → ℝ}
    (h : P.IsHalfPlaneRound e a) :
    P.IsHalfPlaneRound ((DiscConfiguration.pair r).precomp e)
      (fun j => a ((DiscConfiguration.pair r).target j) *
        (Fin.cons (1 / 2) (Fin.cons (1 / 2) 1) : Fin (r + 2) → ℝ) j) :=
  h.precomp _ (Fin.cases (by norm_num) (Fin.cases (by norm_num) (by simp)))
    (Fin.cases (by simp [DiscConfiguration.pair])
      (Fin.cases (by simp [DiscConfiguration.pair]) (by simp [DiscConfiguration.pair])))
    (Fin.cases (by norm_num [DiscConfiguration.pair])
      (Fin.cases (by norm_num [DiscConfiguration.pair]) (by simp [DiscConfiguration.pair])))

omit h in
/-- All discs but the first. -/
theorem drop {r : ℕ} {e : DiscEmbeddings P.orientation (r + 1)} {a : Fin (r + 1) → ℝ}
    (h : P.IsHalfPlaneRound e a) :
    P.IsHalfPlaneRound ((DiscConfiguration.drop r).precomp e) (a ∘ Fin.succ) := by
  simpa [DiscConfiguration.drop, Function.comp_def] using
    h.precomp (DiscConfiguration.drop r) (b := fun _ => 1) (fun _ => one_pos)
      (fun _ => by simp [DiscConfiguration.drop]) fun _ => by simp [DiscConfiguration.drop]

/-- The discs renumbered. -/
theorem relabel (τ : Equiv.Perm (Fin r)) :
    P.IsHalfPlaneRound ((DiscConfiguration.relabel τ).precomp e) (a ∘ τ) := by
  simpa [DiscConfiguration.relabel, Function.comp_def] using
    h.precomp (DiscConfiguration.relabel τ) (b := fun _ => 1) (fun _ => one_pos)
      (fun _ => by simp [DiscConfiguration.relabel]) fun _ => by simp [DiscConfiguration.relabel]

end IsHalfPlaneRound

variable (P)

/-- There are such discs, about the positions `k + I`. -/
theorem exists_isHalfPlaneRound (r : ℕ) :
    ∃ (e : DiscEmbeddings P.orientation r) (a : Fin r → ℝ), P.IsHalfPlaneRound e a ∧
      ∀ i, P.position (e.centres i) = ((i : ℕ) : ℂ) + Complex.I := by
  set c := P.standardFamily (1 : Equiv.Perm (Fin r))
  have hR : 0 < P.room c := (P.isRoom_room c).pos
  set ρ : ℝ := min (P.room c) (1 / 4)
  have hρ : 0 < ρ := lt_min hR (by norm_num)
  have hρ' : ρ ≤ 1 / 4 := min_le_right _ _
  let q : P.SheetDiscs c := ⟨fun i => (P.develop (c.point i), (ρ : ℂ)), fun i =>
    ⟨ofReal_ne_zero.2 hρ.ne', by
      rw [dist_self, zero_add, norm_real, Real.norm_of_nonneg hρ.le]
      exact min_le_left _ _⟩⟩
  have hc : ∀ i, P.position ((P.roundFamily c q).centres i) = ((i : ℕ) : ℂ) + Complex.I :=
    fun i => by
      rw [centres_roundFamily, P.developChart_symm_develop c i, position_standardFamily]
      rfl
  refine ⟨P.roundFamily c q, fun _ => ρ, ⟨P.isRound_roundFamily c q, fun _ => hρ, fun i => ?_,
    fun i j hij => ?_⟩, hc⟩
  · rw [hc]
    simp
    linarith
  · rw [hc, hc]
    simp only [add_re, natCast_re, I_re, add_zero]
    have : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
      rcases lt_or_gt_of_ne this with h | h
      · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        exact le_abs.2 (.inr (by linarith))
      · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        exact le_abs.2 (.inl (by linarith))
    linarith

end Canon.GluingPattern

end
