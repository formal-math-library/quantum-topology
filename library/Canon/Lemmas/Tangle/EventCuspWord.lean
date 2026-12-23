/-
The word that a small window of the plane reads near a cusp event of a family of tangles.
-/
import Canon.Lemmas.Tangle.MorseEvents
import Canon.Lemmas.Tangle.MorseWordStatics
import Canon.Lemmas.Tangle.EventCurl
import Canon.Lemmas.Tangle.WordBranches
import Canon.Lemmas.Tangle.HeightLevels
import Mathlib.Order.Monotone.Union

/-!
# A cusp event in a small window

At a cusp event of a smooth family of tangles the projection of one component has a
nondegenerate cusp. When the acceleration at the cusp is not horizontal, the height has a
nondegenerate critical point there, and the members of the family near the event have one
critical point of the height near the cusp: a cap or a cup. On one side of the event the two
legs of the cap do not meet near it, on the other side they cross exactly once. So every small
window of the plane round the cusp reads, at the times near the event, the cap (or cup) or the
cap (or cup) with crossed legs.

## Main definitions

* `TangleB.IsTurnWindow`: a window of the plane in which the diagram is one branch with one
  critical point of the height.

## Main results

* `TangleB.exists_cusp_order`: the left-to-right order of the two branches of a plane cusp.
* `TangleB.IsTurnWindow.isWordIn_or`: a window with one branch, whose projection is injective or
  has one transversal double point, reads the cap or cup, or the cap or cup with crossed legs.
  The signs of the word are read off from the sign words at the bottom and at the top of the
  window (`TangleB.IsWordIn.isPath`).
* `TangleB.IsCuspEvent.exists_param_window`: the window of parameters round a cusp, on which
  the members near the event have one critical point of the height and at most one double
  point.
* `TangleB.IsCuspEvent.exists_isTurnWindow`: the small windows of the plane round a cusp meet
  the members near the event in this branch alone.
* `TangleB.IsCuspEvent.exists_isWordPairAt`: near a cusp event every small window round the
  cusp reads one of the two words; at the time of the event the levels of the window below
  the cusp (above it, for a cup) read the two branches.

The local picture of the cusp is `Reidemeister.Smooth.exists_cusp`; the critical point of the
height is followed by `TangleB.exists_turn_window`.
-/

open Set Filter Autonomous.WordCat Reidemeister.Smooth
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Real functions with one turn, and with a flat point -/

/-- A continuous function that increases strictly up to `τ` and decreases strictly after it
takes every value above its values at the two ends and below its value at `τ` exactly twice,
once before `τ` and once after it. -/
theorem exists_two_of_strictMonoOn_of_strictAntiOn {φ : ℝ → ℝ} {p τ q y : ℝ}
    (hφ : ContinuousOn φ (Icc p q)) (hpτ : p < τ) (hτq : τ < q)
    (hm : StrictMonoOn φ (Icc p τ)) (ha : StrictAntiOn φ (Icc τ q))
    (hp : φ p < y) (hq : φ q < y) (hy : y < φ τ) :
    ∃ t₁ ∈ Ioo p τ, ∃ t₂ ∈ Ioo τ q, φ t₁ = y ∧ φ t₂ = y ∧
      ∀ t ∈ Icc p q, φ t = y → t = t₁ ∨ t = t₂ := by
  have h1 : ContinuousOn φ (Icc p τ) := hφ.mono (Icc_subset_Icc_right hτq.le)
  have h2 : ContinuousOn φ (Icc τ q) := hφ.mono (Icc_subset_Icc_left hpτ.le)
  obtain ⟨t₁, ht₁, e₁⟩ := intermediate_value_Ioo hpτ.le h1 ⟨hp, hy⟩
  obtain ⟨t₂, ht₂, e₂⟩ := intermediate_value_Ioo' hτq.le h2 ⟨hq, hy⟩
  refine ⟨t₁, ht₁, t₂, ht₂, e₁, e₂, fun t ht h => ?_⟩
  rcases le_total t τ with hc | hc
  · exact Or.inl (hm.injOn ⟨ht.1, hc⟩ ⟨ht₁.1.le, ht₁.2.le⟩ (h.trans e₁.symm))
  · exact Or.inr (ha.injOn ⟨hc, ht.2⟩ ⟨ht₂.1.le, ht₂.2.le⟩ (h.trans e₂.symm))

/-- A smooth function whose first and second derivatives vanish at `t₀` and whose third
derivative is positive there increases strictly near `t₀`. -/
theorem exists_strictMonoOn_of_iteratedDeriv_three_pos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {t₀ : ℝ} (h1 : iteratedDeriv 1 g t₀ = 0) (h2 : iteratedDeriv 2 g t₀ = 0)
    (h3 : 0 < iteratedDeriv 3 g t₀) : ∃ r > 0, StrictMonoOn g (Icc (t₀ - r) (t₀ + r)) := by
  have hc : ∀ n : ℕ, Continuous (iteratedDeriv n g) := fun n =>
    hg.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  have hd : ∀ n : ℕ, ∀ t, deriv (iteratedDeriv n g) t = iteratedDeriv (n + 1) g t := by
    intro n t
    rw [iteratedDeriv_succ]
  obtain ⟨r, hr, hpos⟩ : ∃ r > 0, ∀ t ∈ Icc (t₀ - r) (t₀ + r), 0 < iteratedDeriv 3 g t := by
    have h := (hc 3).continuousAt.eventually (lt_mem_nhds h3)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨δ / 2, half_pos hδ, fun t ht => hb ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hmem : t₀ ∈ Icc (t₀ - r) (t₀ + r) := ⟨by linarith, by linarith⟩
  have m2 : StrictMonoOn (iteratedDeriv 2 g) (Icc (t₀ - r) (t₀ + r)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc 2).continuousOn fun t ht => ?_
    rw [hd 2 t]
    exact hpos t (interior_subset ht)
  have a1 : StrictAntiOn (iteratedDeriv 1 g) (Icc (t₀ - r) t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc 1).continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [hd 1 t, ← h2]
    exact m2 ⟨ht.1.le, by linarith [ht.2]⟩ hmem ht.2
  have m1 : StrictMonoOn (iteratedDeriv 1 g) (Icc t₀ (t₀ + r)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc 1).continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [hd 1 t, ← h2]
    exact m2 hmem ⟨by linarith [ht.1], ht.2.le⟩ ht.1
  have hd0 : ∀ t, deriv g t = iteratedDeriv 1 g t := fun t => by rw [iteratedDeriv_one]
  have ml : StrictMonoOn g (Icc (t₀ - r) t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuous.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [hd0, ← h1]
    exact a1 ⟨ht.1.le, ht.2.le⟩ ⟨by linarith, le_refl _⟩ ht.2
  have mr : StrictMonoOn g (Icc t₀ (t₀ + r)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuous.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [hd0, ← h1]
    exact m1 ⟨le_refl _, by linarith⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  refine ⟨r, hr, ?_⟩
  have hu := ml.union mr ⟨right_mem_Icc.2 (by linarith), fun x hx => hx.2⟩
    ⟨left_mem_Icc.2 (by linarith), fun x hx => hx.1⟩
  rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hu

/-- **The two branches of a cusp.** Let a smooth plane curve have a cusp at `t₀`, with
acceleration that is not horizontal and with independent second and third derivatives. Near
`t₀`, of two points of the curve at one height the earlier one lies on the left exactly when
the determinant of the second and third derivatives and the vertical acceleration have
opposite signs, and otherwise on the right. -/
theorem exists_cusp_order {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {t₀ : ℝ}
    (h1 : deriv γ t₀ = 0) (hz : (iteratedDeriv 2 γ t₀).2 ≠ 0)
    (hdet : det2 (iteratedDeriv 2 γ t₀) (iteratedDeriv 3 γ t₀) ≠ 0) :
    ∃ r > 0, ∀ t₁ ∈ Icc (t₀ - r) (t₀ + r), ∀ t₂ ∈ Icc (t₀ - r) (t₀ + r), t₁ < t₂ →
      (γ t₁).2 = (γ t₂).2 →
      ((γ t₁).1 < (γ t₂).1 ↔
        det2 (iteratedDeriv 2 γ t₀) (iteratedDeriv 3 γ t₀) * (iteratedDeriv 2 γ t₀).2 < 0) ∧
      ((γ t₂).1 < (γ t₁).1 ↔
        0 < det2 (iteratedDeriv 2 γ t₀) (iteratedDeriv 3 γ t₀) * (iteratedDeriv 2 γ t₀).2) := by
  obtain ⟨v, hv⟩ : ∃ v, v = iteratedDeriv 2 γ t₀ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = det2 (iteratedDeriv 2 γ t₀) (iteratedDeriv 3 γ t₀) := ⟨_, rfl⟩
  rw [← hv] at hz
  rw [← hd] at hdet
  simp only [← hd]
  simp only [← hv]
  have hi : ∀ (σ : ℝ) (n : ℕ), iteratedDeriv n (fun t => σ * det2L v (γ t)) t₀ =
      σ * det2 v (iteratedDeriv n γ t₀) := by
    intro σ n
    have h := iteratedDeriv_clm_comp (σ • det2L v) n hγ t₀
    simpa [det2L_apply] using h
  have hs : ∀ σ : ℝ, ContDiff ℝ ∞ fun t => σ * det2L v (γ t) := fun σ =>
    contDiff_const.mul ((det2L v).contDiff.comp hγ)
  have key : ∀ σ : ℝ, 0 < σ * d → ∃ r > 0, StrictMonoOn (fun t => σ * det2L v (γ t))
      (Icc (t₀ - r) (t₀ + r)) := by
    intro σ hσ
    refine exists_strictMonoOn_of_iteratedDeriv_three_pos (hs σ) ?_ ?_ ?_
    · rw [hi, iteratedDeriv_one, h1]
      simp [det2]
    · rw [hi, ← hv]
      simp [det2, mul_comm]
    · rw [hi, hv, ← hd]
      exact hσ
  have fin : ∀ σ : ℝ, 0 < σ * d → ∃ r > 0, ∀ t₁ ∈ Icc (t₀ - r) (t₀ + r),
      ∀ t₂ ∈ Icc (t₀ - r) (t₀ + r), t₁ < t₂ → (γ t₁).2 = (γ t₂).2 →
      0 < σ * v.2 * ((γ t₁).1 - (γ t₂).1) := by
    intro σ hσ
    obtain ⟨r, hr, hm⟩ := key σ hσ
    refine ⟨r, hr, fun t₁ ht₁ t₂ ht₂ hlt he => ?_⟩
    have h := hm ht₁ ht₂ hlt
    simp only [det2L_apply, det2] at h
    rw [he] at h
    nlinarith
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · obtain ⟨r, hr, hf⟩ := fin (-1) (by linarith)
    refine ⟨r, hr, fun t₁ ht₁ t₂ ht₂ hlt he => ?_⟩
    have h := hf t₁ ht₁ t₂ ht₂ hlt he
    rcases lt_or_gt_of_ne hz with hz' | hz'
    · have h3 : 0 < d * v.2 := mul_pos_of_neg_of_neg hneg hz'
      have h4 : (γ t₂).1 < (γ t₁).1 := by nlinarith
      exact ⟨⟨fun h5 => absurd h5 (not_lt.2 h4.le), fun h5 => absurd h5 (not_lt.2 h3.le)⟩,
        ⟨fun _ => h3, fun _ => h4⟩⟩
    · have h3 : d * v.2 < 0 := mul_neg_of_neg_of_pos hneg hz'
      have h4 : (γ t₁).1 < (γ t₂).1 := by nlinarith
      exact ⟨⟨fun _ => h3, fun _ => h4⟩,
        ⟨fun h5 => absurd h5 (not_lt.2 h4.le), fun h5 => absurd h5 (not_lt.2 h3.le)⟩⟩
  · obtain ⟨r, hr, hf⟩ := fin 1 (by linarith)
    refine ⟨r, hr, fun t₁ ht₁ t₂ ht₂ hlt he => ?_⟩
    have h := hf t₁ ht₁ t₂ ht₂ hlt he
    rcases lt_or_gt_of_ne hz with hz' | hz'
    · have h3 : d * v.2 < 0 := mul_neg_of_pos_of_neg hpos hz'
      have h4 : (γ t₁).1 < (γ t₂).1 := by nlinarith
      exact ⟨⟨fun _ => h3, fun _ => h4⟩,
        ⟨fun h5 => absurd h5 (not_lt.2 h4.le), fun h5 => absurd h5 (not_lt.2 h3.le)⟩⟩
    · have h3 : 0 < d * v.2 := mul_pos hpos hz'
      have h4 : (γ t₂).1 < (γ t₁).1 := by nlinarith
      exact ⟨⟨fun h5 => absurd h5 (not_lt.2 h4.le), fun h5 => absurd h5 (not_lt.2 h3.le)⟩,
        ⟨fun _ => h3, fun _ => h4⟩⟩

/-! ### Windows without points of a level, and with two layers -/

/-- A window without points of the level has the empty strand word. -/
private theorem isStrandWord_nil_of_empty {T : TangleB a c} {x₀ x₁ z : ℝ}
    (h : ∀ j, j ∉ T.levelJets x₀ x₁ z) : T.IsStrandWord x₀ x₁ z [] :=
  ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, fun hj => absurd hj (h j)⟩,
    List.Pairwise.nil, fun _ hj => absurd hj List.not_mem_nil, rfl⟩

/-- A window with two levels that carry one node each, all its other levels being regular,
reads the word of the two slabs, the lower one first. -/
private theorem isWordIn_two_layers {T : TangleB a c} {x₀ x₁ a' b' z z' : ℝ}
    {s s' : Slab RibbonCat.sig} (hz : z ∈ Ioo a' b') (hz' : z' ∈ Ioo a' b') (hlt : z < z')
    (hs : T.IsLayerAt x₀ x₁ z s) (hs' : T.IsLayerAt x₀ x₁ z' s')
    (hreg : ∀ y ∈ Icc a' b', y ≠ z → y ≠ z' → ∃ l, T.IsLevelWord x₀ x₁ y l) :
    T.IsWordIn x₀ x₁ a' b' [] [s, s'] := by
  refine isWordIn_of_forall₂_isLayerAt (zs := [z, z']) ?_ ?_
    (List.Forall₂.cons hs (List.Forall₂.cons hs' List.Forall₂.nil)) fun y hy hys => ?_
  · simp [hlt]
  · intro y hy
    rcases List.mem_pair.1 hy with rfl | rfl
    · exact hz
    · exact hz'
  · refine hreg y hy (fun e => hys ?_) (fun e => hys ?_)
    · rw [e]
      exact List.mem_cons_self
    · rw [e]
      exact List.mem_cons_of_mem _ List.mem_cons_self

/-! ### A branch with one turn -/

/-- Comparing two heights on the side of a maximum, or of a minimum, is comparing their
products with the sign of the turn. -/
private theorem lt_sign_iff (top : Bool) (x y : ℝ) :
    (if top then (1 : ℝ) else -1) * x < (if top then (1 : ℝ) else -1) * y ↔
      if top then x < y else y < x := by
  cases top <;> simp

/-- The height along a branch that goes up before the parameter `τ` and down after it, or down
before it and up after it, multiplied by `1` in the first case and by `-1` in the second,
increases strictly up to `τ` and decreases strictly after it. -/
private theorem turn_profile {T : TangleB a c} {κ : Fin a ⊕ Fin c} {p q τ : ℝ} {top : Bool}
    (hb : ∀ t ∈ Ico p τ,
      if top then 0 < (deriv (T.comp κ) t).2.2 else (deriv (T.comp κ) t).2.2 < 0)
    (ha : ∀ t ∈ Ioc τ q,
      if top then (deriv (T.comp κ) t).2.2 < 0 else 0 < (deriv (T.comp κ) t).2.2) :
    ContinuousOn (fun t => (if top then (1 : ℝ) else -1) * (T.comp κ t).2.2) (Icc p q) ∧
      StrictMonoOn (fun t => (if top then (1 : ℝ) else -1) * (T.comp κ t).2.2) (Icc p τ) ∧
      StrictAntiOn (fun t => (if top then (1 : ℝ) else -1) * (T.comp κ t).2.2) (Icc τ q) := by
  have hdiff : ∀ t, HasDerivAt (fun t => (T.comp κ t).2.2) (deriv (T.comp κ) t).2.2 t := by
    intro t
    have hd : DifferentiableAt ℝ (T.comp κ) t := (T.comp_contDiff κ).differentiable (by simp) t
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have hcont : Continuous fun t => (if top then (1 : ℝ) else -1) * (T.comp κ t).2.2 :=
    continuous_const.mul (T.comp_contDiff κ).continuous.snd.snd
  refine ⟨hcont.continuousOn, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [((hdiff t).const_mul _).deriv]
    have h1 := hb t ⟨ht.1.le, ht.2⟩
    cases top <;> simp at h1 ⊢ <;> linarith
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [((hdiff t).const_mul _).deriv]
    have h1 := ha t ⟨ht.1, ht.2.le⟩
    cases top <;> simp at h1 ⊢ <;> linarith

/-- On a branch that goes up before the parameter `τ` and down after it the point at `τ` is
the highest one, and the only one at its height; on a branch that goes down before `τ` and up
after it, it is the lowest one. -/
theorem height_lt_of_turn {T : TangleB a c} {κ : Fin a ⊕ Fin c} {p q τ : ℝ} {top : Bool}
    (hτ : τ ∈ Icc p q)
    (hb : ∀ t ∈ Ico p τ,
      if top then 0 < (deriv (T.comp κ) t).2.2 else (deriv (T.comp κ) t).2.2 < 0)
    (ha : ∀ t ∈ Ioc τ q,
      if top then (deriv (T.comp κ) t).2.2 < 0 else 0 < (deriv (T.comp κ) t).2.2)
    {t : ℝ} (ht : t ∈ Icc p q) (hne : t ≠ τ) :
    if top then (T.comp κ t).2.2 < (T.comp κ τ).2.2
      else (T.comp κ τ).2.2 < (T.comp κ t).2.2 := by
  obtain ⟨-, hm, ha'⟩ := turn_profile hb ha
  have h1 := le_of_strictMonoOn_of_strictAntiOn hτ.1 hτ.2 hm ha' ht
  exact (lt_sign_iff top _ _).1 (lt_of_le_of_ne h1.1 fun e => hne (h1.2 e))

/-! ### The window of a turn -/

/-- **A turn alone in a window.** In the window `[x₀, x₁] × [a', b']` the diagram of `T` is one
branch: the part of the component `κ` with parameters in `(p, q)`. The height has one critical
point on the branch, at the parameter `τ`, a nondegenerate maximum when `top` holds and a
minimum otherwise, before which the branch goes towards the level of `τ` and after which it
goes away from it. The ends of the branch lie beyond the window on the side away from the
critical point, the critical point lies in the window, and the points of the branch at the
heights of the window lie strictly between the sides of the window. -/
structure IsTurnWindow (T : TangleB a c) (x₀ x₁ a' b' : ℝ) (top : Bool) (κ : Fin a ⊕ Fin c)
    (p q τ : ℝ) : Prop where
  /-- The critical parameter lies on the branch. -/
  mem_turn : τ ∈ Ioo p q
  /-- The parameters of the branch are parameters of the component. -/
  subset : Icc p q ⊆ familyDomain κ
  /-- Every point of the tangle over the closed window lies on the branch. -/
  cover : ∀ j ∈ T.jets, j.1.1 ∈ Icc x₀ x₁ → j.1.2.2 ∈ Icc a' b' →
    ∃ t ∈ Ioo p q, j = (T.comp κ t, deriv (T.comp κ) t)
  /-- The points of the branch at the heights of the window lie between its sides. -/
  fst_mem : ∀ t ∈ Icc p q, (T.comp κ t).2.2 ∈ Icc a' b' → (T.comp κ t).1 ∈ Ioo x₀ x₁
  /-- The parameter `τ` is a critical point of the height. -/
  deriv_eq_zero : (deriv (T.comp κ) τ).2.2 = 0
  /-- The critical point is a nondegenerate maximum or minimum. -/
  deriv2 : if top then iteratedDeriv 2 (fun σ => (T.comp κ σ).2.2) τ < 0
    else 0 < iteratedDeriv 2 (fun σ => (T.comp κ σ).2.2) τ
  /-- Before the critical point the branch goes towards its level. -/
  deriv_before : ∀ t ∈ Ico p τ,
    if top then 0 < (deriv (T.comp κ) t).2.2 else (deriv (T.comp κ) t).2.2 < 0
  /-- After the critical point the branch goes away from its level. -/
  deriv_after : ∀ t ∈ Ioc τ q,
    if top then (deriv (T.comp κ) t).2.2 < 0 else 0 < (deriv (T.comp κ) t).2.2
  /-- The ends of the branch lie beyond the window, away from the critical point. -/
  ends : if top then (T.comp κ p).2.2 < a' ∧ (T.comp κ q).2.2 < a'
    else b' < (T.comp κ p).2.2 ∧ b' < (T.comp κ q).2.2
  /-- The critical point lies in the window. -/
  turn_mem : (T.comp κ τ).2.2 ∈ Ioo a' b'

namespace IsTurnWindow

variable {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {top : Bool} {κ : Fin a ⊕ Fin c} {p q τ : ℝ}

/-- The points of the branch with their velocities are points of the tangle. -/
theorem mem_jets (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {t : ℝ} (ht : t ∈ Icc p q) :
    (T.comp κ t, deriv (T.comp κ) t) ∈ T.jets :=
  comp_mem_jets T κ (h.subset ht)

/-- The critical point is the highest point of the branch at a maximum and the lowest one at a
minimum, and it is the only point of the branch at its height. -/
theorem height_lt (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {t : ℝ} (ht : t ∈ Icc p q)
    (hne : t ≠ τ) :
    if top then (T.comp κ t).2.2 < (T.comp κ τ).2.2
      else (T.comp κ τ).2.2 < (T.comp κ t).2.2 :=
  height_lt_of_turn (Ioo_subset_Icc_self h.mem_turn) h.deriv_before h.deriv_after ht hne

/-- The critical point is the only point of the branch at its height. -/
theorem eq_turn_of_height_eq (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {t : ℝ}
    (ht : t ∈ Icc p q) (e : (T.comp κ t).2.2 = (T.comp κ τ).2.2) : t = τ := by
  by_contra hne
  have h1 := h.height_lt ht hne
  rw [e] at h1
  cases top <;> simp at h1

/-- The critical point is the only critical point of the height on the branch. -/
theorem eq_turn_of_deriv_eq_zero (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {t : ℝ}
    (ht : t ∈ Icc p q) (h0 : (deriv (T.comp κ) t).2.2 = 0) : t = τ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := h.deriv_before t ⟨ht.1, hlt⟩
    rw [h0] at h1
    cases top <;> simp at h1
  · have h1 := h.deriv_after t ⟨hgt, ht.2⟩
    rw [h0] at h1
    cases top <;> simp at h1

/-- Before the critical point the branch is directed downwards exactly at a minimum. -/
theorem not_top_iff_before (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {t : ℝ}
    (ht : t ∈ Ico p τ) : (!top) = true ↔ (deriv (T.comp κ) t).2.2 < 0 := by
  have h1 := h.deriv_before t ht
  cases top <;> simp at h1 ⊢ <;> linarith

/-- After the critical point the branch is directed downwards exactly at a maximum. -/
theorem top_iff_after (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {t : ℝ}
    (ht : t ∈ Ioc τ q) : top = true ↔ (deriv (T.comp κ) t).2.2 < 0 := by
  have h1 := h.deriv_after t ht
  cases top <;> simp at h1 ⊢ <;> linarith

/-- Every level of the window on the inner side of the critical point, below a maximum or
above a minimum, meets the branch before and after the critical point. -/
theorem exists_inner (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {z : ℝ}
    (hz : z ∈ Icc a' b')
    (hin : if top then z < (T.comp κ τ).2.2 else (T.comp κ τ).2.2 < z) :
    ∃ t₁ ∈ Ioo p τ, ∃ t₂ ∈ Ioo τ q, (T.comp κ t₁).2.2 = z ∧ (T.comp κ t₂).2.2 = z := by
  obtain ⟨hc, hm, ha⟩ := turn_profile h.deriv_before h.deriv_after
  have he := h.ends
  have hp : (if top then (1 : ℝ) else -1) * (T.comp κ p).2.2 < (if top then (1 : ℝ) else -1) * z :=
    (lt_sign_iff top _ _).2 (by cases top <;> simp at he ⊢ <;> linarith [hz.1, hz.2])
  have hq : (if top then (1 : ℝ) else -1) * (T.comp κ q).2.2 < (if top then (1 : ℝ) else -1) * z :=
    (lt_sign_iff top _ _).2 (by cases top <;> simp at he ⊢ <;> linarith [hz.1, hz.2])
  obtain ⟨t₁, ht₁, t₂, ht₂, e₁, e₂, -⟩ := exists_two_of_strictMonoOn_of_strictAntiOn hc
    h.mem_turn.1 h.mem_turn.2 hm ha hp hq ((lt_sign_iff top _ _).2 hin)
  have hσ : (if top then (1 : ℝ) else -1) ≠ 0 := by cases top <;> simp
  exact ⟨t₁, ht₁, t₂, ht₂, mul_left_cancel₀ hσ e₁, mul_left_cancel₀ hσ e₂⟩

/-- A point of the branch at the height of a point before the critical point and of a point
after it is one of the two. -/
theorem eq_or_eq_of_height_eq (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {t₁ t₂ t : ℝ}
    (ht₁ : t₁ ∈ Ioo p τ) (ht₂ : t₂ ∈ Ioo τ q) (ht : t ∈ Icc p q)
    (e₁ : (T.comp κ t).2.2 = (T.comp κ t₁).2.2) (e₂ : (T.comp κ t).2.2 = (T.comp κ t₂).2.2) :
    t = t₁ ∨ t = t₂ := by
  obtain ⟨-, hm, ha⟩ := turn_profile h.deriv_before h.deriv_after
  rcases le_total t τ with hc | hc
  · exact Or.inl (hm.injOn ⟨ht.1, hc⟩ ⟨ht₁.1.le, ht₁.2.le⟩ (by simp only [e₁]))
  · exact Or.inr (ha.injOn ⟨hc, ht.2⟩ ⟨ht₂.1.le, ht₂.2.le⟩ (by simp only [e₂]))

/-- The points of a level of the window are the points of the branch at this height. -/
theorem mem_levelJets_iff (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {z : ℝ}
    (hz : z ∈ Icc a' b') {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ T.levelJets x₀ x₁ z ↔
      ∃ t ∈ Ioo p q, (T.comp κ t).2.2 = z ∧ j = (T.comp κ t, deriv (T.comp κ) t) := by
  constructor
  · rintro ⟨hj, hjz, hx0, hx1⟩
    obtain ⟨t, ht, rfl⟩ := h.cover j hj ⟨hx0.le, hx1.le⟩ (hjz ▸ hz)
    exact ⟨t, ht, hjz, rfl⟩
  · rintro ⟨t, ht, e, rfl⟩
    have h1 := h.fst_mem t (Ioo_subset_Icc_self ht) (e ▸ hz)
    exact ⟨h.mem_jets (Ioo_subset_Icc_self ht), e, h1.1, h1.2⟩

/-- No point of a level of the window lies over the sides of the window. -/
theorem isClearLevel (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {z : ℝ}
    (hz : z ∈ Icc a' b') : T.IsClearLevel x₀ x₁ z := by
  have hτ := h.fst_mem τ (Ioo_subset_Icc_self h.mem_turn) (Ioo_subset_Icc_self h.turn_mem)
  have hlt : x₀ < x₁ := hτ.1.trans hτ.2
  intro j hj hjz
  constructor
  · intro e0
    obtain ⟨t, ht, rfl⟩ := h.cover j hj (by rw [e0]; exact left_mem_Icc.2 hlt.le) (hjz ▸ hz)
    exact (h.fst_mem t (Ioo_subset_Icc_self ht) (hjz ▸ hz)).1.ne' e0
  · intro e1
    obtain ⟨t, ht, rfl⟩ := h.cover j hj (by rw [e1]; exact right_mem_Icc.2 hlt.le) (hjz ▸ hz)
    exact (h.fst_mem t (Ioo_subset_Icc_self ht) (hjz ▸ hz)).2.ne e1

/-- The levels of the window on the outer side of the critical point, above a maximum or
below a minimum, are empty. -/
theorem isLevelWord_nil (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {z : ℝ}
    (hz : z ∈ Icc a' b')
    (hout : if top then (T.comp κ τ).2.2 < z else z < (T.comp κ τ).2.2) :
    T.IsLevelWord x₀ x₁ z [] := by
  refine ⟨h.isClearLevel hz, isStrandWord_nil_of_empty fun j hj => ?_⟩
  obtain ⟨t, ht, e, -⟩ := (h.mem_levelJets_iff hz).1 hj
  by_cases hτ : t = τ
  · rw [hτ] at e
    rw [e] at hout
    cases top <;> simp at hout
  · have h1 := h.height_lt (Ioo_subset_Icc_self ht) hτ
    rw [e] at h1
    cases top <;> simp at h1 hout <;> linarith

/-- The points of a level of the window that meets the branch before and after the critical
point are these two points. -/
theorem mem_levelJets_iff_of_pair (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {z t₁ t₂ : ℝ}
    (hz : z ∈ Icc a' b') (ht₁ : t₁ ∈ Ioo p τ) (ht₂ : t₂ ∈ Ioo τ q)
    (e₁ : (T.comp κ t₁).2.2 = z) (e₂ : (T.comp κ t₂).2.2 = z)
    (jt : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    jt ∈ T.levelJets x₀ x₁ z ↔ jt = (T.comp κ t₁, deriv (T.comp κ) t₁) ∨
      jt = (T.comp κ t₂, deriv (T.comp κ) t₂) := by
  rw [h.mem_levelJets_iff hz]
  constructor
  · rintro ⟨t, ht, e, rfl⟩
    rcases h.eq_or_eq_of_height_eq ht₁ ht₂ (Ioo_subset_Icc_self ht) (e.trans e₁.symm)
      (e.trans e₂.symm) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨t₁, ⟨ht₁.1, ht₁.2.trans h.mem_turn.2⟩, e₁, rfl⟩
    · exact ⟨t₂, ⟨h.mem_turn.1.trans ht₂.1, ht₂.2⟩, e₂, rfl⟩

/-- A level of the window that meets the branch before and after the critical point reads the
two points: the earlier one is directed downwards at a minimum and upwards at a maximum, the
later one oppositely. -/
theorem isLevelWord_pair (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {z t₁ t₂ : ℝ}
    (hz : z ∈ Icc a' b') (ht₁ : t₁ ∈ Ioo p τ) (ht₂ : t₂ ∈ Ioo τ q)
    (e₁ : (T.comp κ t₁).2.2 = z) (e₂ : (T.comp κ t₂).2.2 = z) :
    ((T.comp κ t₁).1 < (T.comp κ t₂).1 → T.IsLevelWord x₀ x₁ z [!top, top]) ∧
      ((T.comp κ t₂).1 < (T.comp κ t₁).1 → T.IsLevelWord x₀ x₁ z [top, !top]) := by
  have hI₁ : t₁ ∈ Icc p q := ⟨ht₁.1.le, (ht₁.2.trans h.mem_turn.2).le⟩
  have hI₂ : t₂ ∈ Icc p q := ⟨(h.mem_turn.1.trans ht₂.1).le, ht₂.2.le⟩
  have hmem := h.mem_levelJets_iff_of_pair hz ht₁ ht₂ e₁ e₂
  have hs₁ := h.not_top_iff_before ⟨ht₁.1.le, ht₁.2⟩
  have hs₂ := h.top_iff_after ⟨ht₂.1, ht₂.2.le⟩
  have hn₁ : (deriv (T.comp κ) t₁).2.2 ≠ 0 := fun h0 =>
    ht₁.2.ne (h.eq_turn_of_deriv_eq_zero hI₁ h0)
  have hn₂ : (deriv (T.comp κ) t₂).2.2 ≠ 0 := fun h0 =>
    ht₂.1.ne' (h.eq_turn_of_deriv_eq_zero hI₂ h0)
  have hd₁ : decide ((deriv (T.comp κ) t₁).2.2 < 0) = !top := by
    cases top <;> simp at hs₁ ⊢ <;> linarith
  have hd₂ : decide ((deriv (T.comp κ) t₂).2.2 < 0) = top := by
    cases top <;> simp at hs₂ ⊢ <;> linarith
  constructor
  · intro hlt
    have h1 := isStrandWord_pair hmem hlt hn₁ hn₂
    simp only [hd₁, hd₂] at h1
    exact ⟨h.isClearLevel hz, h1⟩
  · intro hlt
    have h1 := isStrandWord_pair (fun jt => (hmem jt).trans or_comm) hlt hn₂ hn₁
    simp only [hd₁, hd₂] at h1
    exact ⟨h.isClearLevel hz, h1⟩

/-- A level of the window other than that of the critical point, on which no two points of
the branch lie over one point of the plane, is regular. -/
theorem exists_isLevelWord (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {z : ℝ}
    (hz : z ∈ Icc a' b') (hne : z ≠ (T.comp κ τ).2.2)
    (hinj : ∀ t₁ ∈ Ioo p τ, ∀ t₂ ∈ Ioo τ q, (T.comp κ t₁).2.2 = z → (T.comp κ t₂).2.2 = z →
      (T.comp κ t₁).1 ≠ (T.comp κ t₂).1) :
    ∃ l, T.IsLevelWord x₀ x₁ z l := by
  by_cases hin : if top then z < (T.comp κ τ).2.2 else (T.comp κ τ).2.2 < z
  · obtain ⟨t₁, ht₁, t₂, ht₂, e₁, e₂⟩ := h.exists_inner hz hin
    obtain ⟨h1, h2⟩ := h.isLevelWord_pair hz ht₁ ht₂ e₁ e₂
    rcases lt_or_gt_of_ne (hinj t₁ ht₁ t₂ ht₂ e₁ e₂) with hlt | hgt
    · exact ⟨_, h1 hlt⟩
    · exact ⟨_, h2 hgt⟩
  · refine ⟨[], h.isLevelWord_nil hz ?_⟩
    cases top <;> simp at hin ⊢
    · exact lt_of_le_of_ne hin hne
    · exact lt_of_le_of_ne hin (Ne.symm hne)

/-- The level of the critical point reads the cap, or the cup, alone: it is passed from left
to right exactly when the horizontal velocity at the critical point is positive. -/
theorem isLayerAt_turn (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ)
    (hx : (deriv (T.comp κ) τ).1 ≠ 0) :
    T.IsLayerAt x₀ x₁ (T.comp κ τ).2.2
      ⟨[], if top then .cap (decide (0 < (deriv (T.comp κ) τ).1))
        else .cup (decide (0 < (deriv (T.comp κ) τ).1)), []⟩ := by
  have hτI : τ ∈ Icc p q := Ioo_subset_Icc_self h.mem_turn
  have hzτ : (T.comp κ τ).2.2 ∈ Icc a' b' := Ioo_subset_Icc_self h.turn_mem
  have hxτ := h.fst_mem τ hτI hzτ
  have halone : ∀ j ∈ T.levelJets x₀ x₁ (T.comp κ τ).2.2,
      j = (T.comp κ τ, deriv (T.comp κ) τ) := by
    intro j hj
    obtain ⟨t, ht, e, rfl⟩ := (h.mem_levelJets_iff hzτ).1 hj
    rw [h.eq_turn_of_height_eq (Ioo_subset_Icc_self ht) e]
  have hturn : T.IsTurn ((T.comp κ τ).1, (T.comp κ τ).2.2) top
      (decide (0 < (deriv (T.comp κ) τ).1)) := by
    refine ⟨κ, τ, h.subset hτI, rfl, h.deriv_eq_zero, h.deriv2, hx, by simp, fun j hj hq => ?_⟩
    have h1 : j.1.1 = (T.comp κ τ).1 := by
      have h := congrArg Prod.fst hq
      exact h
    have h2 : j.1.2.2 = (T.comp κ τ).2.2 := by
      have h := congrArg Prod.snd hq
      exact h
    rw [halone j ⟨hj, h2, by rw [h1]; exact hxτ.1, by rw [h1]; exact hxτ.2⟩]
  refine ⟨h.isClearLevel hzτ, (T.comp κ τ).1, hxτ.1, hxτ.2, ?_, ?_, ?_⟩
  · cases top
    · exact hturn
    · exact hturn
  · refine isStrandWord_nil_of_empty fun j hj => ?_
    obtain ⟨hj1, hj2, hj3, hj4⟩ := hj
    have h1 := halone j ⟨hj1, hj2, hj3, hj4.trans hxτ.2⟩
    rw [h1] at hj4
    exact lt_irrefl _ hj4
  · refine isStrandWord_nil_of_empty fun j hj => ?_
    obtain ⟨hj1, hj2, hj3, hj4⟩ := hj
    have h1 := halone j ⟨hj1, hj2, hxτ.1.trans hj3, hj4⟩
    rw [h1] at hj3
    exact lt_irrefl _ hj3

/-- A level of the window at which the branch crosses itself, at a parameter before the
critical point and a parameter after it, reads the crossing alone. The first branch of the
crossing is the one with the larger slope. -/
theorem isLayerAt_cross (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo p τ) (ht₂ : t₂ ∈ Ioo τ q)
    (hproj : proj (T.comp κ t₁) = proj (T.comp κ t₂))
    (hz : (T.comp κ t₁).2.2 ∈ Icc a' b')
    (hy : (T.comp κ t₁).2.1 ≠ (T.comp κ t₂).2.1) :
    ((deriv (T.comp κ) t₂).1 / (deriv (T.comp κ) t₂).2.2 <
        (deriv (T.comp κ) t₁).1 / (deriv (T.comp κ) t₁).2.2 →
      T.IsLayerAt x₀ x₁ (T.comp κ t₁).2.2
        ⟨[], .box (decide ((T.comp κ t₁).2.1 < (T.comp κ t₂).2.1), !top, top), []⟩) ∧
    ((deriv (T.comp κ) t₁).1 / (deriv (T.comp κ) t₁).2.2 <
        (deriv (T.comp κ) t₂).1 / (deriv (T.comp κ) t₂).2.2 →
      T.IsLayerAt x₀ x₁ (T.comp κ t₁).2.2
        ⟨[], .box (decide ((T.comp κ t₂).2.1 < (T.comp κ t₁).2.1), top, !top), []⟩) := by
  have hI₁ : t₁ ∈ Icc p q := ⟨ht₁.1.le, (ht₁.2.trans h.mem_turn.2).le⟩
  have hI₂ : t₂ ∈ Icc p q := ⟨(h.mem_turn.1.trans ht₂.1).le, ht₂.2.le⟩
  have ex : (T.comp κ t₁).1 = (T.comp κ t₂).1 := by
    have h := congrArg Prod.fst hproj
    exact h
  have ez : (T.comp κ t₂).2.2 = (T.comp κ t₁).2.2 := by
    have h := congrArg Prod.snd hproj
    exact h.symm
  have hmem := h.mem_levelJets_iff_of_pair hz ht₁ ht₂ rfl ez
  have hs₁ := h.not_top_iff_before ⟨ht₁.1.le, ht₁.2⟩
  have hs₂ := h.top_iff_after ⟨ht₂.1, ht₂.2.le⟩
  have hn₁ : (deriv (T.comp κ) t₁).2.2 ≠ 0 := fun h0 =>
    ht₁.2.ne (h.eq_turn_of_deriv_eq_zero hI₁ h0)
  have hn₂ : (deriv (T.comp κ) t₂).2.2 ≠ 0 := fun h0 =>
    ht₂.1.ne' (h.eq_turn_of_deriv_eq_zero hI₂ h0)
  constructor
  · intro hs
    exact isLayerAt_of_cross (jA := (T.comp κ t₁, deriv (T.comp κ) t₁))
      (jB := (T.comp κ t₂, deriv (T.comp κ) t₂)) (jsL := []) (jsR := []) (h.isClearLevel hz)
      (fun j => by rw [hmem]; simp) ex hy hn₁ hn₂ hs (by simp) hs₁ hs₂ List.Pairwise.nil
      List.Pairwise.nil (by simp) (by simp) (by simp) (by simp)
  · intro hs
    exact isLayerAt_of_cross (jA := (T.comp κ t₂, deriv (T.comp κ) t₂))
      (jB := (T.comp κ t₁, deriv (T.comp κ) t₁)) (jsL := []) (jsR := []) (h.isClearLevel hz)
      (fun j => by rw [hmem]; simp [or_comm]) ex.symm hy.symm hn₂ hn₁ hs (by simp) hs₂ hs₁
      List.Pairwise.nil List.Pairwise.nil (by simp) (by simp) (by simp) (by simp)

/-- **The word of a turn whose legs cross at most once.** Let the diagram of `T` be one branch
with one critical point of the height in a window, let the projection of the branch be
injective or have exactly one double point, a transversal one, let the depth be strictly
monotone along the branch, increasing exactly when `0 < D`, and let the bottom level of the
window read `[!s, s]` and the top level nothing at a maximum, or the bottom level nothing and
the top level `[s, !s]` at a minimum. Then the window reads the cap or the cup of sign `s`, or
the cap or the cup with crossed legs. -/
theorem isWordIn_or (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) (ha : 0 ≤ a')
    (hb : b' ≤ T.height) (hx : (deriv (T.comp κ) τ).1 ≠ 0)
    (hdbl : InjOn (fun t => proj (T.comp κ t)) (Icc p q) ∨
      ∃ A B, p < A ∧ A < B ∧ B < q ∧ proj (T.comp κ A) = proj (T.comp κ B) ∧
        det2 (proj (deriv (T.comp κ) A)) (proj (deriv (T.comp κ) B)) ≠ 0 ∧
        ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, x < y → proj (T.comp κ x) = proj (T.comp κ y) →
          x = A ∧ y = B)
    {D : ℝ} (hD : D ≠ 0)
    (hy : ∀ A ∈ Icc p q, ∀ B ∈ Icc p q, A < B →
      ((T.comp κ A).2.1 < (T.comp κ B).2.1 ↔ 0 < D) ∧
        ((T.comp κ B).2.1 < (T.comp κ A).2.1 ↔ D < 0))
    {s : Bool} (hla : T.IsLevelWord x₀ x₁ a' (if top then [!s, s] else []))
    (hlb : T.IsLevelWord x₀ x₁ b' (if top then [] else [s, !s])) :
    T.IsWordIn x₀ x₁ a' b' [] (turnWord top s) ∨
      T.IsWordIn x₀ x₁ a' b' []
        (curlWord top (decide (((s = true) ↔ 0 < D) ↔ top = true)) s) := by
  have hab : a' ≤ b' := (h.turn_mem.1.trans h.turn_mem.2).le
  have hturn := h.isLayerAt_turn hx
  by_cases hc : ∃ A ∈ Ioo p τ, ∃ B ∈ Ioo τ q, proj (T.comp κ A) = proj (T.comp κ B) ∧
      (T.comp κ A).2.2 ∈ Icc a' b'
  · right
    obtain ⟨A, hA, B, hB, hAB, hzA⟩ := hc
    have hAI : A ∈ Icc p q := ⟨hA.1.le, (hA.2.trans h.mem_turn.2).le⟩
    have hBI : B ∈ Icc p q := ⟨(h.mem_turn.1.trans hB.1).le, hB.2.le⟩
    have hlt : A < B := hA.2.trans hB.1
    obtain ⟨hdet, huniq⟩ : det2 (proj (deriv (T.comp κ) A)) (proj (deriv (T.comp κ) B)) ≠ 0 ∧
        ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, x < y → proj (T.comp κ x) = proj (T.comp κ y) →
          x = A ∧ y = B := by
      rcases hdbl with hinj | ⟨A', B', -, -, -, -, hdet, huniq⟩
      · exact absurd (hinj hAI hBI hAB) hlt.ne
      · obtain ⟨rfl, rfl⟩ := huniq A hAI B hBI hlt hAB
        exact ⟨hdet, huniq⟩
    obtain ⟨hy1, hy2⟩ := hy A hAI B hBI hlt
    have hyne : (T.comp κ A).2.1 ≠ (T.comp κ B).2.1 := by
      intro e
      rcases lt_or_gt_of_ne hD with hneg | hpos
      · exact absurd (hy2.2 hneg) (by rw [e]; exact lt_irrefl _)
      · exact absurd (hy1.2 hpos) (by rw [e]; exact lt_irrefl _)
    have hnA : (deriv (T.comp κ) A).2.2 ≠ 0 := fun h0 =>
      hA.2.ne (h.eq_turn_of_deriv_eq_zero hAI h0)
    have hnB : (deriv (T.comp κ) B).2.2 ≠ 0 := fun h0 =>
      hB.1.ne' (h.eq_turn_of_deriv_eq_zero hBI h0)
    have hslope : (deriv (T.comp κ) B).1 / (deriv (T.comp κ) B).2.2 ≠
        (deriv (T.comp κ) A).1 / (deriv (T.comp κ) A).2.2 := by
      intro e
      rw [div_eq_div_iff hnB hnA] at e
      apply hdet
      simp only [det2, proj]
      linarith
    obtain ⟨hc1, hc2⟩ := h.isLayerAt_cross hA hB hAB hzA hyne
    have hin : ∀ g, T.IsLayerAt x₀ x₁ (T.comp κ A).2.2 g → (T.comp κ A).2.2 ∈ Ioo a' b' := by
      intro g hg
      refine ⟨lt_of_le_of_ne hzA.1 fun e => ?_, lt_of_le_of_ne hzA.2 fun e => ?_⟩
      · rw [← e] at hg
        exact hla.not_isLayerAt g hg
      · rw [e] at hg
        exact hlb.not_isLayerAt g hg
    have hAτ := h.height_lt hAI hA.2.ne
    have hreg : ∀ z ∈ Icc a' b', z ≠ (T.comp κ A).2.2 → z ≠ (T.comp κ τ).2.2 →
        ∃ l, T.IsLevelWord x₀ x₁ z l := by
      intro z hz hzA hzτ
      refine h.exists_isLevelWord hz hzτ fun t₁ ht₁ t₂ ht₂ e₁ e₂ ex => ?_
      have hp : proj (T.comp κ t₁) = proj (T.comp κ t₂) := Prod.ext ex (e₁.trans e₂.symm)
      obtain ⟨rfl, -⟩ := huniq t₁ ⟨ht₁.1.le, (ht₁.2.trans h.mem_turn.2).le⟩ t₂
        ⟨(h.mem_turn.1.trans ht₂.1).le, ht₂.2.le⟩ (ht₁.2.trans ht₂.1) hp
      exact hzA e₁.symm
    rcases lt_or_gt_of_ne hslope with hs | hs
    · have hcr := hc1 hs
      have hi := hin _ hcr
      cases top
      · have hw := isWordIn_two_layers h.turn_mem hi (by simpa using hAτ) hturn hcr
          (fun y hy h1 h2 => hreg y hy h2 h1)
        have hpath := hw.isPath hab ha hb hla hlb
        simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod] at hpath
        obtain ⟨h1, rfl⟩ := hpath
        by_cases hpos : 0 < D
        · simpa [curlWord, hy1, hy2, hpos, h1] using hw
        · have hneg : D < 0 := lt_of_le_of_ne (not_lt.1 hpos) hD
          simpa [curlWord, hy1, hy2, hpos, hneg, h1] using hw
      · have hw := isWordIn_two_layers hi h.turn_mem (by simpa using hAτ) hcr hturn
          (fun y hy h1 h2 => hreg y hy h1 h2)
        have hpath := hw.isPath hab ha hb hla hlb
        simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod] at hpath
        obtain ⟨rfl, h1⟩ := hpath
        by_cases hpos : 0 < D
        · simpa [curlWord, hy1, hy2, hpos, not_lt.2 h1] using hw
        · have hneg : D < 0 := lt_of_le_of_ne (not_lt.1 hpos) hD
          simpa [curlWord, hy1, hy2, hpos, hneg, not_lt.2 h1] using hw
    · have hcr := hc2 hs
      have hi := hin _ hcr
      cases top
      · have hw := isWordIn_two_layers h.turn_mem hi (by simpa using hAτ) hturn hcr
          (fun y hy h1 h2 => hreg y hy h2 h1)
        have hpath := hw.isPath hab ha hb hla hlb
        simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod] at hpath
        obtain ⟨h1, rfl⟩ := hpath
        by_cases hpos : 0 < D
        · simpa [curlWord, hy1, hy2, hpos, not_lt.2 hpos.le, not_lt.2 h1] using hw
        · have hneg : D < 0 := lt_of_le_of_ne (not_lt.1 hpos) hD
          simpa [curlWord, hy1, hy2, hpos, hneg, not_lt.2 h1] using hw
      · have hw := isWordIn_two_layers hi h.turn_mem (by simpa using hAτ) hcr hturn
          (fun y hy h1 h2 => hreg y hy h1 h2)
        have hpath := hw.isPath hab ha hb hla hlb
        simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod] at hpath
        obtain ⟨rfl, h1⟩ := hpath
        by_cases hpos : 0 < D
        · simpa [curlWord, hy1, hy2, hpos, not_lt.2 hpos.le, h1] using hw
        · have hneg : D < 0 := lt_of_le_of_ne (not_lt.1 hpos) hD
          simpa [curlWord, hy1, hy2, hpos, hneg, h1] using hw
  · left
    have hreg : ∀ z ∈ Icc a' b', z ≠ (T.comp κ τ).2.2 → ∃ l, T.IsLevelWord x₀ x₁ z l := by
      intro z hz hzτ
      refine h.exists_isLevelWord hz hzτ fun t₁ ht₁ t₂ ht₂ e₁ e₂ ex => ?_
      exact hc ⟨t₁, ht₁, t₂, ht₂, Prod.ext ex (e₁.trans e₂.symm), e₁ ▸ hz⟩
    have hw := isWordIn_of_forall₂_isLayerAt (zs := [(T.comp κ τ).2.2])
      (List.pairwise_singleton _ _)
      (fun z hz => by rw [List.mem_singleton.1 hz]; exact h.turn_mem)
      (List.Forall₂.cons hturn List.Forall₂.nil)
      (fun z hz hzs => hreg z hz fun e => hzs (by rw [e]; exact List.mem_singleton_self _))
    have hpath := hw.isPath hab ha hb hla hlb
    cases top
    · simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod] at hpath
      subst hpath
      simpa [turnWord] using hw
    · simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod] at hpath
      subst hpath
      simpa [turnWord] using hw

/-- **The levels of a turn with ordered legs.** If of two points of the branch at one height
the earlier one lies on the left exactly when `s` holds, then every level of the window on the
inner side of the critical point reads the two legs, `[!s, s]` below a maximum and `[s, !s]`
above a minimum, and the branch has a point on this level, inside the window, with the
direction of the first letter. -/
theorem isLevelWord_of_order (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {s : Bool}
    (hord : ∀ t₁ ∈ Icc p q, ∀ t₂ ∈ Icc p q, t₁ < t₂ →
      (T.comp κ t₁).2.2 = (T.comp κ t₂).2.2 →
      ((T.comp κ t₁).1 < (T.comp κ t₂).1 ↔ s = true) ∧
        ((T.comp κ t₂).1 < (T.comp κ t₁).1 ↔ s = false)) {z : ℝ} (hz : z ∈ Icc a' b')
    (hin : if top then z < (T.comp κ τ).2.2 else (T.comp κ τ).2.2 < z) :
    T.IsLevelWord x₀ x₁ z (if top then [!s, s] else [s, !s]) ∧
      ∃ t₁ ∈ familyDomain (a := a) (c := c) κ, (T.comp κ t₁).2.2 = z ∧
        x₀ < (T.comp κ t₁).1 ∧ (T.comp κ t₁).1 < x₁ ∧
        ((if top then !s else s) = true ↔ (deriv (T.comp κ) t₁).2.2 < 0) := by
  obtain ⟨t₁, ht₁, t₂, ht₂, e₁, e₂⟩ := h.exists_inner hz hin
  have hI₁ : t₁ ∈ Icc p q := ⟨ht₁.1.le, (ht₁.2.trans h.mem_turn.2).le⟩
  have hI₂ : t₂ ∈ Icc p q := ⟨(h.mem_turn.1.trans ht₂.1).le, ht₂.2.le⟩
  obtain ⟨h1, h2⟩ := h.isLevelWord_pair hz ht₁ ht₂ e₁ e₂
  obtain ⟨o1, o2⟩ := hord t₁ hI₁ t₂ hI₂ (ht₁.2.trans ht₂.1) (e₁.trans e₂.symm)
  have hx₁ := h.fst_mem t₁ hI₁ (e₁ ▸ hz)
  have hx₂ := h.fst_mem t₂ hI₂ (e₂ ▸ hz)
  have hs₁ := h.not_top_iff_before ⟨ht₁.1.le, ht₁.2⟩
  have hs₂ := h.top_iff_after ⟨ht₂.1, ht₂.2.le⟩
  cases s
  · have h3 := h2 (o2.2 rfl)
    refine ⟨?_, t₂, h.subset hI₂, e₂, hx₂.1, hx₂.2, ?_⟩
    · cases top
      · exact h3
      · exact h3
    · cases top
      · simpa using hs₂
      · simpa using hs₂
  · have h3 := h1 (o1.2 rfl)
    refine ⟨?_, t₁, h.subset hI₁, e₁, hx₁.1, hx₁.2, ?_⟩
    · cases top
      · exact h3
      · exact h3
    · cases top
      · simpa using hs₁
      · simpa using hs₁

/-- With ordered legs, the bottom level of the window reads the two legs of a maximum, and
nothing at a minimum. -/
theorem isLevelWord_bot (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {s : Bool}
    (hord : ∀ t₁ ∈ Icc p q, ∀ t₂ ∈ Icc p q, t₁ < t₂ →
      (T.comp κ t₁).2.2 = (T.comp κ t₂).2.2 →
      ((T.comp κ t₁).1 < (T.comp κ t₂).1 ↔ s = true) ∧
        ((T.comp κ t₂).1 < (T.comp κ t₁).1 ↔ s = false)) :
    T.IsLevelWord x₀ x₁ a' (if top then [!s, s] else []) := by
  have hz : a' ∈ Icc a' b' := left_mem_Icc.2 (h.turn_mem.1.trans h.turn_mem.2).le
  have hm := h.turn_mem.1
  cases top
  · exact h.isLevelWord_nil hz hm
  · exact (h.isLevelWord_of_order hord hz hm).1

/-- With ordered legs, the top level of the window reads the two legs of a minimum, and
nothing at a maximum. -/
theorem isLevelWord_top (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {s : Bool}
    (hord : ∀ t₁ ∈ Icc p q, ∀ t₂ ∈ Icc p q, t₁ < t₂ →
      (T.comp κ t₁).2.2 = (T.comp κ t₂).2.2 →
      ((T.comp κ t₁).1 < (T.comp κ t₂).1 ↔ s = true) ∧
        ((T.comp κ t₂).1 < (T.comp κ t₁).1 ↔ s = false)) :
    T.IsLevelWord x₀ x₁ b' (if top then [] else [s, !s]) := by
  have hz : b' ∈ Icc a' b' := right_mem_Icc.2 (h.turn_mem.1.trans h.turn_mem.2).le
  have hm := h.turn_mem.2
  cases top
  · exact (h.isLevelWord_of_order hord hz hm).1
  · exact h.isLevelWord_nil hz hm

/-- With ordered legs, every level of the window other than that of the critical point is
regular. -/
theorem exists_isLevelWord_of_order (h : T.IsTurnWindow x₀ x₁ a' b' top κ p q τ) {s : Bool}
    (hord : ∀ t₁ ∈ Icc p q, ∀ t₂ ∈ Icc p q, t₁ < t₂ →
      (T.comp κ t₁).2.2 = (T.comp κ t₂).2.2 →
      ((T.comp κ t₁).1 < (T.comp κ t₂).1 ↔ s = true) ∧
        ((T.comp κ t₂).1 < (T.comp κ t₁).1 ↔ s = false)) {z : ℝ} (hz : z ∈ Icc a' b')
    (hne : z ≠ (T.comp κ τ).2.2) : ∃ l, T.IsLevelWord x₀ x₁ z l := by
  refine h.exists_isLevelWord hz hne fun t₁ ht₁ t₂ ht₂ e₁ e₂ ex => ?_
  obtain ⟨o1, o2⟩ := hord t₁ ⟨ht₁.1.le, (ht₁.2.trans h.mem_turn.2).le⟩ t₂
    ⟨(h.mem_turn.1.trans ht₂.1).le, ht₂.2.le⟩ (ht₁.2.trans ht₂.1) (e₁.trans e₂.symm)
  cases s
  · exact absurd (o2.2 rfl) (by rw [ex]; exact lt_irrefl _)
  · exact absurd (o1.2 rfl) (by rw [ex]; exact lt_irrefl _)

end IsTurnWindow

/-! ### The parameter window of a cusp event -/

/-- A differentiable function whose derivative has the sign of `D` on an interval increases
strictly there when `D` is positive and decreases strictly when `D` is negative. -/
theorem lt_iff_of_mul_deriv_pos {Y : ℝ → ℝ} (hY : Differentiable ℝ Y) {D p q : ℝ}
    (h : ∀ t ∈ Icc p q, 0 < D * deriv Y t) {A B : ℝ} (hA : A ∈ Icc p q) (hB : B ∈ Icc p q)
    (hAB : A < B) : (Y A < Y B ↔ 0 < D) ∧ (Y B < Y A ↔ D < 0) := by
  rcases lt_trichotomy D 0 with hD | hD | hD
  · have hanti : StrictAntiOn Y (Icc p q) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hY.continuous.continuousOn fun t ht => by
        have h1 := h t (interior_subset ht)
        nlinarith
    have h2 := hanti hA hB hAB
    exact ⟨⟨fun h1 => absurd h1 (not_lt.2 h2.le), fun h1 => absurd h1 (not_lt.2 hD.le)⟩,
      ⟨fun _ => hD, fun _ => h2⟩⟩
  · have h1 := h A hA
    rw [hD, zero_mul] at h1
    exact absurd h1 (lt_irrefl _)
  · have hmono : StrictMonoOn Y (Icc p q) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hY.continuous.continuousOn fun t ht => by
        have h1 := h t (interior_subset ht)
        nlinarith
    have h2 := hmono hA hB hAB
    exact ⟨⟨fun _ => hD, fun _ => h2⟩,
      ⟨fun h1 => absurd h1 (not_lt.2 h2.le), fun h1 => absurd h1 (not_lt.2 hD.le)⟩⟩

/-- **The parameter window of a cusp.** At a cusp event whose acceleration is not horizontal
there is a window of parameters round the cusp such that for all times `u` close to the event:
the height has exactly one critical point on the window, a nondegenerate maximum when `top`
holds and a minimum otherwise; the horizontal velocity does not vanish there for `u ≠ e`; the
projection of the window is injective or has exactly one double point, a transversal one; and
the depth is strictly monotone along the window, in the direction of its velocity at the cusp.
At the time of the event, of two points of the window at one height the earlier one lies on
the left exactly when the determinant of the second and third derivatives and the vertical
acceleration have opposite signs. -/
theorem IsCuspEvent.exists_param_window {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {κ : Fin a ⊕ Fin c} {t₀ : ℝ} (h : IsCuspEvent G e κ t₀) {top : Bool}
    (htop : if top then (iteratedDeriv 2 (projCurve G κ e) t₀).2 < 0
      else 0 < (iteratedDeriv 2 (projCurve G κ e) t₀).2)
    (hq : 0 < (projCurve G κ e t₀).2 ∧ (projCurve G κ e t₀).2 < (G e).height) :
    ∃ w > 0, Icc (t₀ - w) (t₀ + w) ⊆ familyDomain κ ∧
      (∀ᶠ u in 𝓝 e, ∃ τ ∈ Ioo (t₀ - w) (t₀ + w),
        (deriv ((G u).comp κ) τ).2.2 = 0 ∧
        (if top then iteratedDeriv 2 (fun σ => ((G u).comp κ σ).2.2) τ < 0
          else 0 < iteratedDeriv 2 (fun σ => ((G u).comp κ σ).2.2) τ) ∧
        (∀ t ∈ Ico (t₀ - w) τ, if top then 0 < (deriv ((G u).comp κ) t).2.2
          else (deriv ((G u).comp κ) t).2.2 < 0) ∧
        (∀ t ∈ Ioc τ (t₀ + w), if top then (deriv ((G u).comp κ) t).2.2 < 0
          else 0 < (deriv ((G u).comp κ) t).2.2) ∧
        (u ≠ e → (deriv ((G u).comp κ) τ).1 ≠ 0) ∧
        (InjOn (fun t => proj ((G u).comp κ t)) (Icc (t₀ - w) (t₀ + w)) ∨
          ∃ A B, t₀ - w < A ∧ A < B ∧ B < t₀ + w ∧
            proj ((G u).comp κ A) = proj ((G u).comp κ B) ∧
            det2 (proj (deriv ((G u).comp κ) A)) (proj (deriv ((G u).comp κ) B)) ≠ 0 ∧
            ∀ x ∈ Icc (t₀ - w) (t₀ + w), ∀ y ∈ Icc (t₀ - w) (t₀ + w), x < y →
              proj ((G u).comp κ x) = proj ((G u).comp κ y) → x = A ∧ y = B) ∧
        ∀ A ∈ Icc (t₀ - w) (t₀ + w), ∀ B ∈ Icc (t₀ - w) (t₀ + w), A < B →
          (((G u).comp κ A).2.1 < ((G u).comp κ B).2.1 ↔
            0 < (deriv ((G e).comp κ) t₀).2.1) ∧
          (((G u).comp κ B).2.1 < ((G u).comp κ A).2.1 ↔
            (deriv ((G e).comp κ) t₀).2.1 < 0)) ∧
      (deriv ((G e).comp κ) t₀).2.1 ≠ 0 ∧
      ∀ t₁ ∈ Icc (t₀ - w) (t₀ + w), ∀ t₂ ∈ Icc (t₀ - w) (t₀ + w), t₁ < t₂ →
        ((G e).comp κ t₁).2.2 = ((G e).comp κ t₂).2.2 →
        (((G e).comp κ t₁).1 < ((G e).comp κ t₂).1 ↔
          det2 (iteratedDeriv 2 (projCurve G κ e) t₀) (iteratedDeriv 3 (projCurve G κ e) t₀) *
            (iteratedDeriv 2 (projCurve G κ e) t₀).2 < 0) ∧
        (((G e).comp κ t₂).1 < ((G e).comp κ t₁).1 ↔
          0 < det2 (iteratedDeriv 2 (projCurve G κ e) t₀)
            (iteratedDeriv 3 (projCurve G κ e) t₀) * (iteratedDeriv 2 (projCurve G κ e) t₀).2) := by
  have hcomp : ∀ u, (G u).comp κ = familyCurve G κ u := fun u => comp_eq_familyCurve G u κ
  simp only [hcomp]
  have hF := hG.contDiff_familyCurve κ
  have hcu : ∀ u, ContDiff ℝ ∞ (familyCurve G κ u) := contDiff_family_apply hF
  have hdu : ∀ u t, DifferentiableAt ℝ (familyCurve G κ u) t := fun u t =>
    (hcu u).differentiable (by simp) t
  have hZu : ∀ u, ContDiff ℝ ∞ fun s => (familyCurve G κ u s).2.2 := fun u => (hcu u).snd.snd
  have hz2 : (iteratedDeriv 2 (projCurve G κ e) t₀).2 ≠ 0 := by
    cases top <;> simp at htop
    · exact htop.ne'
    · exact htop.ne
  -- the signed height
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = if top then 1 else -1 := ⟨_, rfl⟩
  have hσ0 : σ ≠ 0 := by rw [hσ]; cases top <;> simp
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ * (familyCurve G κ p.1 p.2).2.2 :=
    contDiff_const.mul hF.snd.snd
  have hd1 : ∀ u t, deriv (fun s => σ * (familyCurve G κ u s).2.2) t =
      σ * (deriv (familyCurve G κ u) t).2.2 := by
    intro u t
    rw [Curve.deriv_snd_snd (hdu u t)]
    exact deriv_const_mul _ ((hZu u).differentiable (by simp) t)
  have hd2 : ∀ u t, deriv (deriv fun s => σ * (familyCurve G κ u s).2.2) t =
      σ * iteratedDeriv 2 (fun s => (familyCurve G κ u s).2.2) t := by
    intro u t
    have h1 : (deriv fun s => σ * (familyCurve G κ u s).2.2) =
        fun s => σ * deriv (fun s => (familyCurve G κ u s).2.2) s :=
      funext fun s => deriv_const_mul _ ((hZu u).differentiable (by simp) s)
    rw [h1, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact deriv_const_mul _
      (((contDiff_infty_iff_deriv.1 (hZu u)).2.differentiable (by simp)) t)
  have hproj0 : proj (deriv (familyCurve G κ e) t₀) = 0 := by
    rw [← deriv_projCurve]
    exact h.deriv_eq_zero
  have hx0 : (deriv (familyCurve G κ e) t₀).1 = 0 := by
    have h1 := congrArg Prod.fst hproj0
    exact h1
  have hz0 : (deriv (familyCurve G κ e) t₀).2.2 = 0 := by
    have h1 := congrArg Prod.snd hproj0
    exact h1
  have hd : deriv (fun s => σ * (familyCurve G κ e s).2.2) t₀ = 0 := by
    rw [hd1, hz0, mul_zero]
  have hdd : deriv (deriv fun s => σ * (familyCurve G κ e s).2.2) t₀ < 0 := by
    have h1 := snd_iteratedDeriv_projCurve G κ e t₀ 2
    rw [hcomp] at h1
    rw [hd2, ← h1, hσ]
    cases top <;> simp at htop ⊢ <;> linarith
  obtain ⟨δ₀, hδ₀, hturn⟩ := exists_turn_window
    (f := fun u s => σ * (familyCurve G κ u s).2.2) hf hd hdd
  -- the cusp
  obtain ⟨κ', -, hcusp⟩ := exists_cusp isAreaForm_det2L (hG.contDiff_projCurve κ)
    h.deriv_eq_zero h.injective_fderiv (by rw [det2L_apply]; exact h.det_ne_zero)
  -- the depth
  have hD : (deriv (familyCurve G κ e) t₀).2.1 ≠ 0 := by
    intro h0
    exact deriv_familyCurve_ne_zero G e h.mem (Prod.ext hx0 (Prod.ext h0 hz0))
  have hjc := hG.continuous_familyJet κ
  have hys : ∀ᶠ z : ℝ × ℝ in 𝓝 (e, t₀), 0 < (deriv (familyCurve G κ e) t₀).2.1 *
      (deriv (familyCurve G κ z.1) z.2).2.1 := by
    have hc : Continuous fun z : ℝ × ℝ => (deriv (familyCurve G κ e) t₀).2.1 *
        (deriv (familyCurve G κ z.1) z.2).2.1 :=
      continuous_const.mul (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hjc)))
    exact continuousAt_const.eventually_lt hc.continuousAt (mul_self_pos.2 hD)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hys
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hys
  obtain ⟨ry, hry, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  -- the order at the time of the event
  have hγe : ContDiff ℝ ∞ (projCurve G κ e) :=
    (hG.contDiff_projCurve κ).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨rg, hrg, hord⟩ := exists_cusp_order hγe h.deriv_eq_zero hz2 h.det_ne_zero
  -- the parameters of the component
  have hx : projCurve G κ e t₀ ∈ Ioo 0 (G e).width ×ˢ Ioo 0 (G e).height := by
    have h1 := fst_mem_Ioo_of_mem_jets (G e)
      ((mem_jets_iff_familyCurve G e).2 ⟨κ, t₀, h.mem, rfl⟩)
    exact ⟨h1, hq⟩
  obtain ⟨wd, hwd, hdom⟩ := exists_window_subset_familyDomain G h.mem hx
  obtain ⟨w, hw, hwle, ε₁, hε₁, hzero, hinj, hdbl⟩ :=
    hcusp (min (min δ₀ (ry / 2)) (min rg wd))
      (lt_min (lt_min hδ₀ (half_pos hry)) (lt_min hrg hwd))
  have hwδ₀ : w ≤ δ₀ := hwle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwry : w < ry := by
    have h1 := hwle.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hwrg : w ≤ rg := hwle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwwd : w ≤ wd := hwle.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨w, hw, fun t ht => hdom ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, hD, ?_⟩
  · filter_upwards [hturn w hw hwδ₀, hpa, Metric.ball_mem_nhds e hε₁] with u hu hpu hub
    obtain ⟨τ, hτ, hτ0, hτ2, -, -, hbef, haft⟩ := hu
    have hu' : |u - e| < ε₁ := by rwa [Metric.mem_ball, Real.dist_eq] at hub
    have hzτ : (deriv (familyCurve G κ u) τ).2.2 = 0 := by
      rw [hd1] at hτ0
      exact (mul_eq_zero.1 hτ0).resolve_left hσ0
    have hpc : ∀ t, deriv (projCurve G κ u) t = proj (deriv (familyCurve G κ u) t) :=
      fun t => deriv_projCurve G κ u t
    refine ⟨τ, hτ, hzτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd2, hσ] at hτ2
      cases top <;> simp at hτ2 ⊢ <;> linarith
    · intro t ht
      have h1 := hbef t ht
      rw [hd1, hσ] at h1
      cases top <;> simp at h1 ⊢ <;> linarith
    · intro t ht
      have h1 := haft t ht
      rw [hd1, hσ] at h1
      cases top <;> simp at h1 ⊢ <;> linarith
    · intro hne hx1
      have h1 : deriv (projCurve G κ u) τ = 0 := by
        rw [hpc]
        exact Prod.ext hx1 hzτ
      have h2 : |τ - t₀| ≤ w := by
        rw [abs_le]
        constructor <;> linarith [hτ.1, hτ.2]
      exact hne (hzero u τ hu' h2 h1).1
    · by_cases hk : κ' * (u - e) ≤ 0
      · exact Or.inl (hinj u hu' hk)
      · obtain ⟨A, B, hA, hAB, hB, heq, hdet, huniq⟩ := hdbl u hu' (not_le.1 hk)
        refine Or.inr ⟨A, B, hA, hAB, hB, heq, ?_, huniq⟩
        rw [det2L_apply, hpc, hpc] at hdet
        exact hdet
    · intro A hA B hB hAB
      have hY : Differentiable ℝ fun s => (familyCurve G κ u s).2.1 :=
        (hcu u).snd.fst.differentiable (by simp)
      refine lt_iff_of_mul_deriv_pos hY (fun t ht => ?_) hA hB hAB
      rw [← Curve.deriv_snd_fst (hdu u t)]
      refine hab hpu (hball ?_)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  · intro t₁ ht₁ t₂ ht₂ hlt he
    exact hord t₁ ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩ t₂
      ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ hlt he

/-! ### The window of a cusp event -/

/-- A condition on a compact set of parameters that holds at `x₀` wherever a closed condition
holds, and is open, holds near `x₀` wherever the closed condition holds. -/
theorem eventually_forall_imp_of_isClosed_of_isOpen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {Q P : Set (X × Y)} (hQ : IsClosed Q)
    (hP : IsOpen P) {x₀ : X} (h : ∀ y ∈ K, (x₀, y) ∈ Q → (x₀, y) ∈ P) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, (x, y) ∈ Q → (x, y) ∈ P := by
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  by_cases hq : (x₀, y) ∈ Q
  · filter_upwards [hP.mem_nhds (h y hy hq)] with z hz _ using hz
  · filter_upwards [hQ.isOpen_compl.mem_nhds hq] with z hz hz' using absurd hz' hz

/-- **No stray points over a closed set.** If the points of the member at time `e` over a
closed set of the plane are points of the component `κ` at parameters of a window, up to
integers for a closed curve, then for all times close to `e` the points of the member over the
closed set are points of the component `κ` at the parameters of the window. -/
theorem eventually_forall_jets_of_isClosed {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {κ : Fin a ⊕ Fin c} {t₀ w : ℝ} {C : Set (ℝ × ℝ)} (hC : IsClosed C)
    (h : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, projCurve G k e t ∈ C →
      k = κ ∧ ∃ n : ℤ, (k.isLeft = true → n = 0) ∧ |t - n - t₀| < w) :
    ∀ᶠ u in 𝓝 e, ∀ j ∈ (G u).jets, proj j.1 ∈ C →
      ∃ t ∈ Ioo (t₀ - w) (t₀ + w), j = ((G u).comp κ t, deriv ((G u).comp κ) t) := by
  have key : ∀ k : Fin a ⊕ Fin c, ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (0 : ℝ) 1, projCurve G k u t ∈ C →
      k = κ ∧ ∃ n : ℤ, (k.isLeft = true → n = 0) ∧ |t - n - t₀| < w := by
    intro k
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : Continuous fun p : ℝ × ℝ => projCurve G k p.1 p.2 :=
      (hG.contDiff_projCurve k).continuous
    by_cases hmem : projCurve G k e t ∈ C
    · obtain ⟨hk, n, hn0, hn⟩ := h k t ht hmem
      have hc2 : Continuous fun p : ℝ × ℝ => |p.2 - n - t₀| := by fun_prop
      filter_upwards [hc2.continuousAt.eventually (gt_mem_nhds hn)] with z hz _
      exact ⟨hk, n, hn0, hz⟩
    · filter_upwards [hc.continuousAt.eventually (hC.isOpen_compl.mem_nhds hmem)] with z hz hz'
      exact absurd hz' hz
  filter_upwards [Filter.eventually_all.2 key] with u hu j hj hjC
  obtain ⟨k, t, ht, rfl⟩ := (mem_jets_iff_comp (G u)).1 hj
  have h1 : projCurve G k u t ∈ C := by
    have h2 : projCurve G k u t = proj ((G u).comp k t) := by
      rw [comp_eq_familyCurve]
      rfl
    rw [h2]
    exact hjC
  obtain ⟨rfl, n, hn0, hn⟩ := hu k t ht h1
  obtain ⟨hc1, hc2⟩ := comp_sub_int (G u) k t hn0
  refine ⟨t - n, ?_, ?_⟩
  · rw [abs_lt] at hn
    exact ⟨by linarith, by linarith⟩
  · rw [hc1, hc2]

/-- **The window of a cusp event.** Let the height along the component `κ` at the time `e`
go towards the level of the cusp before the parameter `t₀` of the cusp and away from it after
`t₀`, on a window of parameters. Then for all small windows of the plane round the cusp and
all times `u` close to `e`: if the height along the component at the time `u` has a
nondegenerate critical point of the same kind at a parameter `τ` of the window of parameters,
towards whose level it goes before `τ` and away from it after `τ`, then the diagram of the
member at the time `u` in the window of the plane is this branch alone. -/
theorem IsCuspEvent.exists_isTurnWindow {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {κ : Fin a ⊕ Fin c} {t₀ : ℝ} (h : IsCuspEvent G e κ t₀) {top : Bool}
    (hq : 0 < (projCurve G κ e t₀).2 ∧ (projCurve G κ e t₀).2 < (G e).height) {w : ℝ}
    (hw : 0 < w) (hsub : Icc (t₀ - w) (t₀ + w) ⊆ familyDomain κ)
    (hbef : ∀ t ∈ Ico (t₀ - w) t₀, if top then 0 < (deriv ((G e).comp κ) t).2.2
      else (deriv ((G e).comp κ) t).2.2 < 0)
    (haft : ∀ t ∈ Ioc t₀ (t₀ + w), if top then (deriv ((G e).comp κ) t).2.2 < 0
      else 0 < (deriv ((G e).comp κ) t).2.2) :
    ∃ ε > 0, ∀ x₀ x₁ : ℝ, (projCurve G κ e t₀).1 - ε < x₀ → x₀ < (projCurve G κ e t₀).1 →
      (projCurve G κ e t₀).1 < x₁ → x₁ < (projCurve G κ e t₀).1 + ε →
      ∃ δ > 0, δ ≤ (projCurve G κ e t₀).2 ∧ δ ≤ (G e).height - (projCurve G κ e t₀).2 ∧
        ∀ a' b' : ℝ, (projCurve G κ e t₀).2 - δ < a' → a' < (projCurve G κ e t₀).2 →
          (projCurve G κ e t₀).2 < b' → b' < (projCurve G κ e t₀).2 + δ →
          ∀ᶠ u in 𝓝 e, ∀ τ ∈ Ioo (t₀ - w) (t₀ + w), (deriv ((G u).comp κ) τ).2.2 = 0 →
            (if top then iteratedDeriv 2 (fun σ => ((G u).comp κ σ).2.2) τ < 0
              else 0 < iteratedDeriv 2 (fun σ => ((G u).comp κ σ).2.2) τ) →
            (∀ t ∈ Ico (t₀ - w) τ, if top then 0 < (deriv ((G u).comp κ) t).2.2
              else (deriv ((G u).comp κ) t).2.2 < 0) →
            (∀ t ∈ Ioc τ (t₀ + w), if top then (deriv ((G u).comp κ) t).2.2 < 0
              else 0 < (deriv ((G u).comp κ) t).2.2) →
            (G u).IsTurnWindow x₀ x₁ a' b' top κ (t₀ - w) (t₀ + w) τ := by
  have hcomp : ∀ u, (G u).comp κ = familyCurve G κ u := fun u => comp_eq_familyCurve G u κ
  have hFc : Continuous fun p : ℝ × ℝ => familyCurve G κ p.1 p.2 :=
    (hG.contDiff_familyCurve κ).continuous
  have hXc : Continuous fun p : ℝ × ℝ => ((G p.1).comp κ p.2).1 := by
    simp only [hcomp]
    exact hFc.fst
  have hZc : Continuous fun p : ℝ × ℝ => ((G p.1).comp κ p.2).2.2 := by
    simp only [hcomp]
    exact hFc.snd.snd
  have hZt : ∀ t : ℝ, Continuous fun u : ℝ => ((G u).comp κ t).2.2 := fun t =>
    hZc.comp (continuous_id.prodMk continuous_const)
  have hXe : Continuous fun t : ℝ => ((G e).comp κ t).1 :=
    hXc.comp (continuous_const.prodMk continuous_id)
  have hZe : Continuous fun t : ℝ => ((G e).comp κ t).2.2 :=
    hZc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨q, hqdef⟩ : ∃ q, q = projCurve G κ e t₀ := ⟨_, rfl⟩
  have hq1 : ((G e).comp κ t₀).1 = q.1 := by
    rw [hqdef, hcomp]
    rfl
  have hq2 : ((G e).comp κ t₀).2.2 = q.2 := by
    rw [hqdef, hcomp]
    rfl
  simp only [← hqdef] at hq ⊢
  have ht₀I : t₀ ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith, by linarith⟩
  -- the heights of the branch at the time `e`
  have hlt : ∀ t ∈ Icc (t₀ - w) (t₀ + w), t ≠ t₀ →
      if top then ((G e).comp κ t).2.2 < q.2 else q.2 < ((G e).comp κ t).2.2 := by
    intro t ht hne
    rw [← hq2]
    exact height_lt_of_turn ht₀I hbef haft ht hne
  have hne : ∀ t ∈ Icc (t₀ - w) (t₀ + w), t ≠ t₀ → ((G e).comp κ t).2.2 ≠ q.2 := by
    intro t ht hne e0
    have h1 := hlt t ht hne
    rw [e0] at h1
    cases top <;> simp at h1
  -- localisation at the time `e`
  obtain ⟨r, hr, hloc⟩ := exists_pos_forall_mem_closedBall_imp hG e (x₀ := q)
    (fun _ : Unit => κ) (fun _ => t₀) (by
      intro k' τ' hτ' hp
      obtain ⟨h1, m, hm, h2⟩ := familyCurve_eq_imp G e hτ' h.mem
        (h.alone k' τ' hτ' (hp.trans hqdef))
      exact ⟨(), h1, m, hm, h2⟩) hw
  refine ⟨r, hr, fun x₀ x₁ hx₀ hx₀' hx₁' hx₁ => ?_⟩
  -- the points of the branch near the height of the cusp lie between the sides
  obtain ⟨δ₁, hδ₁, hfst_e⟩ : ∃ δ₁ > 0, ∀ t ∈ Icc (t₀ - w) (t₀ + w),
      |((G e).comp κ t).2.2 - q.2| < δ₁ → ((G e).comp κ t).1 ∈ Ioo x₀ x₁ := by
    have hK : IsCompact (Icc (t₀ - w) (t₀ + w) ∩
        ((fun t : ℝ => ((G e).comp κ t).1) ⁻¹' Ioo x₀ x₁)ᶜ) :=
      isCompact_Icc.inter_right (isOpen_Ioo.preimage hXe).isClosed_compl
    have hcont : Continuous fun t : ℝ => |((G e).comp κ t).2.2 - q.2| :=
      (hZe.sub continuous_const).abs
    obtain ⟨m, hm, hle⟩ := hK.exists_forall_le' hcont.continuousOn (a := 0) (fun t ht =>
      abs_pos.2 (sub_ne_zero.2 (hne t ht.1 fun e0 => ht.2 (by
        rw [e0]
        show ((G e).comp κ t₀).1 ∈ Ioo x₀ x₁
        rw [hq1]
        exact ⟨hx₀', hx₁'⟩))))
    refine ⟨m, hm, fun t ht hlt' => ?_⟩
    by_contra hnot
    exact absurd (hle t ⟨ht, hnot⟩) (not_le.2 hlt')
  -- the ends of the branch
  have hmL : t₀ - w ∈ Icc (t₀ - w) (t₀ + w) := ⟨le_refl _, by linarith⟩
  have hmR : t₀ + w ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith, le_refl _⟩
  have hdL : 0 < |((G e).comp κ (t₀ - w)).2.2 - q.2| :=
    abs_pos.2 (sub_ne_zero.2 (hne _ hmL (by linarith)))
  have hdR : 0 < |((G e).comp κ (t₀ + w)).2.2 - q.2| :=
    abs_pos.2 (sub_ne_zero.2 (hne _ hmR (by linarith)))
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (min r δ₁)
      (min (min |((G e).comp κ (t₀ - w)).2.2 - q.2| |((G e).comp κ (t₀ + w)).2.2 - q.2|)
        (min q.2 ((G e).height - q.2))) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (lt_min hr hδ₁) (lt_min (lt_min hdL hdR) (lt_min hq.1 (by linarith [hq.2])))
  have hδr : δ ≤ r := by
    rw [hδdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ δ₁ := by
    rw [hδdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hδL : δ ≤ |((G e).comp κ (t₀ - w)).2.2 - q.2| := by
    rw [hδdef]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδR : δ ≤ |((G e).comp κ (t₀ + w)).2.2 - q.2| := by
    rw [hδdef]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδq : δ ≤ q.2 := by
    rw [hδdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδH : δ ≤ (G e).height - q.2 := by
    rw [hδdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ, hδq, hδH, fun a' b' ha ha' hb' hb => ?_⟩
  -- the points over the closed window
  have hCe : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, projCurve G k e t ∈ Icc x₀ x₁ ×ˢ Icc a' b' →
      k = κ ∧ ∃ n : ℤ, (k.isLeft = true → n = 0) ∧ |t - n - t₀| < w := by
    intro k t ht hC
    have hball : projCurve G k e t ∈ Metric.closedBall q r := by
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hC
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le,
        abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨-, hk, m, hm0, hm⟩ := hloc k t (EventBigon.Icc_subset_familyDomain k ht) hball
    exact ⟨hk, m, hm0, hm⟩
  have hcover := eventually_forall_jets_of_isClosed hG (isClosed_Icc.prod isClosed_Icc) hCe
  have hfst : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (t₀ - w) (t₀ + w),
      (u, t) ∈ (fun p : ℝ × ℝ => ((G p.1).comp κ p.2).2.2) ⁻¹' Icc a' b' →
      (u, t) ∈ (fun p : ℝ × ℝ => ((G p.1).comp κ p.2).1) ⁻¹' Ioo x₀ x₁ := by
    refine eventually_forall_imp_of_isClosed_of_isOpen isCompact_Icc (isClosed_Icc.preimage hZc)
      (isOpen_Ioo.preimage hXc) fun t ht hz => hfst_e t ht ?_
    have hz' : ((G e).comp κ t).2.2 ∈ Icc a' b' := hz
    rw [abs_lt]
    exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have hends : ∀ᶠ u in 𝓝 e,
      if top then ((G u).comp κ (t₀ - w)).2.2 < a' ∧ ((G u).comp κ (t₀ + w)).2.2 < a'
        else b' < ((G u).comp κ (t₀ - w)).2.2 ∧ b' < ((G u).comp κ (t₀ + w)).2.2 := by
    have hL := hlt _ hmL (by linarith)
    have hR := hlt _ hmR (by linarith)
    cases top
    · simp only [Bool.false_eq_true, if_false] at hL hR ⊢
      rw [abs_of_pos (by linarith)] at hδL hδR
      exact ((hZt _).continuousAt.eventually (lt_mem_nhds (by linarith))).and
        ((hZt _).continuousAt.eventually (lt_mem_nhds (by linarith)))
    · simp only [if_true] at hL hR ⊢
      rw [abs_of_neg (by linarith)] at hδL hδR
      exact ((hZt _).continuousAt.eventually (gt_mem_nhds (by linarith))).and
        ((hZt _).continuousAt.eventually (gt_mem_nhds (by linarith)))
  have hmid : ∀ᶠ u in 𝓝 e,
      if top then a' < ((G u).comp κ t₀).2.2 else ((G u).comp κ t₀).2.2 < b' := by
    cases top
    · simp only [Bool.false_eq_true, if_false]
      exact (hZt _).continuousAt.eventually
        (gt_mem_nhds (by show ((G e).comp κ t₀).2.2 < b'; rw [hq2]; exact hb'))
    · simp only [if_true]
      exact (hZt _).continuousAt.eventually
        (lt_mem_nhds (by show a' < ((G e).comp κ t₀).2.2; rw [hq2]; exact ha'))
  have hout : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (t₀ - w) (t₀ + w), (u, t) ∈ (univ : Set (ℝ × ℝ)) →
      (u, t) ∈ (fun p : ℝ × ℝ => ((G p.1).comp κ p.2).2.2) ⁻¹'
        (if top then Iio b' else Ioi a') := by
    refine eventually_forall_imp_of_isClosed_of_isOpen isCompact_Icc isClosed_univ
      (IsOpen.preimage hZc (by cases top <;> simp [isOpen_Iio, isOpen_Ioi])) fun t ht _ => ?_
    show ((G e).comp κ t).2.2 ∈ if top then Iio b' else Ioi a'
    by_cases htt : t = t₀
    · rw [htt, hq2]
      cases top
      · exact ha'
      · exact hb'
    · have h1 := hlt t ht htt
      cases top
      · simp only [Bool.false_eq_true, if_false] at h1 ⊢
        exact ha'.trans h1
      · simp only [if_true] at h1 ⊢
        exact h1.trans hb'
  filter_upwards [hcover, hfst, hends, hmid, hout] with u h1 h2 h3 h4 h5 τ hτ hcrit hdd hb1 ha1
  have hτI : τ ∈ Icc (t₀ - w) (t₀ + w) := Ioo_subset_Icc_self hτ
  refine ⟨hτ, hsub, fun j hj hx hz => h1 j hj ⟨hx, hz⟩, fun t ht hz => h2 t ht hz, hcrit, hdd,
    hb1, ha1, h3, ?_⟩
  have h6 := h5 τ hτI (mem_univ _)
  have h7 : if top then ((G u).comp κ t₀).2.2 ≤ ((G u).comp κ τ).2.2
      else ((G u).comp κ τ).2.2 ≤ ((G u).comp κ t₀).2.2 := by
    by_cases htt : t₀ = τ
    · rw [htt]
      cases top <;> simp
    · have h8 := height_lt_of_turn hτI hb1 ha1 ht₀I htt
      cases top
      · simp only [Bool.false_eq_true, if_false] at h8 ⊢
        exact h8.le
      · simp only [if_true] at h8 ⊢
        exact h8.le
  cases top
  · simp only [Bool.false_eq_true, if_false] at h4 h6 h7
    exact ⟨h6, lt_of_le_of_lt h7 h4⟩
  · simp only [if_true] at h4 h6 h7
    exact ⟨lt_of_lt_of_le h4 h7, h6⟩

/-! ### The words of the window -/

/-- The cusp event in a small window, for a cusp at a maximum of the height, when `top` holds,
or at a minimum. -/
private theorem IsCuspEvent.exists_isWordPairAt_aux {G : ℝ → TangleB a c}
    (hG : IsSmoothFamily G) {e : ℝ} {κ : Fin a ⊕ Fin c} {t₀ : ℝ} (h : IsCuspEvent G e κ t₀)
    {top : Bool}
    (htop : if top then (iteratedDeriv 2 (projCurve G κ e) t₀).2 < 0
      else 0 < (iteratedDeriv 2 (projCurve G κ e) t₀).2)
    (hq : 0 < (projCurve G κ e t₀).2 ∧ (projCurve G κ e t₀).2 < (G e).height) :
    ∃ p s : Bool,
      IsWordPairAt G e (projCurve G κ e t₀) (turnWord top s) (curlWord top p s) ∧
      ∃ ε > 0, ∀ x₀ x₁ : ℝ, (projCurve G κ e t₀).1 - ε < x₀ →
        x₀ < (projCurve G κ e t₀).1 → (projCurve G κ e t₀).1 < x₁ →
        x₁ < (projCurve G κ e t₀).1 + ε → ∃ δ > 0, ∀ z : ℝ,
          (if top then (projCurve G κ e t₀).2 - δ < z ∧ z < (projCurve G κ e t₀).2
            else (projCurve G κ e t₀).2 < z ∧ z < (projCurve G κ e t₀).2 + δ) →
          (G e).IsLevelWord x₀ x₁ z (if top then [!s, s] else [s, !s]) ∧
            ∃ t₁ ∈ familyDomain (a := a) (c := c) κ, ((G e).comp κ t₁).2.2 = z ∧
              x₀ < ((G e).comp κ t₁).1 ∧ ((G e).comp κ t₁).1 < x₁ ∧
              ((if top then !s else s) = true ↔ (deriv ((G e).comp κ) t₁).2.2 < 0) := by
  obtain ⟨w, hw, hsub, hev, hD, hord⟩ := h.exists_param_window hG htop hq
  have hcomp : ∀ u, (G u).comp κ = familyCurve G κ u := fun u => comp_eq_familyCurve G u κ
  have hHu : ∀ u, (G u).height = (G e).height := fun u => (hG.2.1 u).trans (hG.2.1 e).symm
  have hq2 : ((G e).comp κ t₀).2.2 = (projCurve G κ e t₀).2 := by
    rw [hcomp]
    rfl
  -- the time of the event
  obtain ⟨τe, hτe, -, hτe2, hbef, haft, -, -, -⟩ := hev.self_of_nhds
  have hcrit : (deriv ((G e).comp κ) t₀).2.2 = 0 := by
    rw [← snd_deriv_projCurve, h.deriv_eq_zero]
    rfl
  have hτe_eq : τe = t₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := haft t₀ ⟨hlt, by linarith⟩
      rw [hcrit] at h1
      cases top <;> simp at h1
    · have h1 := hbef t₀ ⟨by linarith, hgt⟩
      rw [hcrit] at h1
      cases top <;> simp at h1
  rw [hτe_eq] at hτe2 hbef haft
  obtain ⟨ε, hε, hwin⟩ := h.exists_isTurnWindow hG hq hw hsub hbef haft
  -- the sign of the cusp
  have hz2 : (iteratedDeriv 2 (projCurve G κ e) t₀).2 ≠ 0 := by
    cases top <;> simp at htop
    · exact htop.ne'
    · exact htop.ne
  have hdz : det2 (iteratedDeriv 2 (projCurve G κ e) t₀) (iteratedDeriv 3 (projCurve G κ e) t₀) *
      (iteratedDeriv 2 (projCurve G κ e) t₀).2 ≠ 0 := mul_ne_zero h.det_ne_zero hz2
  obtain ⟨s, hs⟩ : ∃ s : Bool, s = decide (det2 (iteratedDeriv 2 (projCurve G κ e) t₀)
      (iteratedDeriv 3 (projCurve G κ e) t₀) * (iteratedDeriv 2 (projCurve G κ e) t₀).2 < 0) :=
    ⟨_, rfl⟩
  have hord' : ∀ t₁ ∈ Icc (t₀ - w) (t₀ + w), ∀ t₂ ∈ Icc (t₀ - w) (t₀ + w), t₁ < t₂ →
      ((G e).comp κ t₁).2.2 = ((G e).comp κ t₂).2.2 →
      (((G e).comp κ t₁).1 < ((G e).comp κ t₂).1 ↔ s = true) ∧
        (((G e).comp κ t₂).1 < ((G e).comp κ t₁).1 ↔ s = false) := by
    intro t₁ ht₁ t₂ ht₂ hlt he
    obtain ⟨o1, o2⟩ := hord t₁ ht₁ t₂ ht₂ hlt he
    rw [hs]
    refine ⟨o1.trans (by simp), o2.trans ?_⟩
    rw [decide_eq_false_iff_not, not_lt]
    exact ⟨fun h1 => h1.le, fun h1 => lt_of_le_of_ne h1 (Ne.symm hdz)⟩
  have ht₀I : t₀ ∈ Ioo (t₀ - w) (t₀ + w) := ⟨by linarith, by linarith⟩
  refine ⟨decide (((s = true) ↔ 0 < (deriv ((G e).comp κ) t₀).2.1) ↔ top = true), s, ?_, ?_⟩
  · refine ⟨ε, hε, fun x₀ x₁ h1 h2 h3 h4 => ?_⟩
    obtain ⟨δ, hδ, hδq, hδH, hwin'⟩ := hwin x₀ x₁ h1 h2 h3 h4
    refine ⟨δ, hδ, fun a' b' ha1 ha2 hb1 hb2 => ?_⟩
    have hU := hwin' a' b' ha1 ha2 hb1 hb2
    have hE : (G e).IsTurnWindow x₀ x₁ a' b' top κ (t₀ - w) (t₀ + w) t₀ :=
      hU.self_of_nhds t₀ ht₀I hcrit hτe2 hbef haft
    have ha0 : 0 ≤ a' := by linarith
    have hbH : b' ≤ (G e).height := by linarith
    have hla := hE.isLevelWord_bot hord'
    have hlb := hE.isLevelWord_top hord'
    refine ⟨fun z hz hne => hE.exists_isLevelWord_of_order hord' hz (by rw [hq2]; exact hne), ?_⟩
    have hla_u : ∀ᶠ u in 𝓝 e, (G u).IsLevelWord x₀ x₁ a' (if top then [!s, s] else []) := by
      have h5 := IsLevelWord.eventually hG hla
      have h6 : Tendsto (fun u : ℝ => (u, a')) (𝓝 e) (𝓝 (e, a')) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [h6.eventually h5] with u hu
      exact hu ⟨ha0, by linarith⟩
    have hlb_u : ∀ᶠ u in 𝓝 e, (G u).IsLevelWord x₀ x₁ b' (if top then [] else [s, !s]) := by
      have h5 := IsLevelWord.eventually hG hlb
      have h6 : Tendsto (fun u : ℝ => (u, b')) (𝓝 e) (𝓝 (e, b')) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [h6.eventually h5] with u hu
      exact hu ⟨by linarith, hbH⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hev.and (hU.and (hla_u.and hlb_u))),
      self_mem_nhdsWithin] with u hu hne _
    obtain ⟨⟨τ, hτ, hτ0, hτ2, hb, ha, hx, hdbl, hy⟩, hUu, hla', hlb'⟩ := hu
    have hT := hUu τ hτ hτ0 hτ2 hb ha
    exact hT.isWordIn_or ha0 (by rw [hHu]; exact hbH) (hx hne) hdbl hD hy hla' hlb'
  · refine ⟨ε, hε, fun x₀ x₁ h1 h2 h3 h4 => ?_⟩
    obtain ⟨δ, hδ, hδq, hδH, hwin'⟩ := hwin x₀ x₁ h1 h2 h3 h4
    refine ⟨δ, hδ, fun z hz => ?_⟩
    obtain ⟨a', b', ha1, ha2, hb1, hb2, hzI, hin⟩ : ∃ a' b' : ℝ,
        (projCurve G κ e t₀).2 - δ < a' ∧ a' < (projCurve G κ e t₀).2 ∧
        (projCurve G κ e t₀).2 < b' ∧ b' < (projCurve G κ e t₀).2 + δ ∧ z ∈ Icc a' b' ∧
        (if top then z < (projCurve G κ e t₀).2 else (projCurve G κ e t₀).2 < z) := by
      cases top
      · simp only [Bool.false_eq_true, if_false] at hz ⊢
        exact ⟨(projCurve G κ e t₀).2 - δ / 2, z, by linarith, by linarith, hz.1, hz.2,
          ⟨by linarith [hz.1], le_refl _⟩, hz.1⟩
      · simp only [if_true] at hz ⊢
        exact ⟨z, (projCurve G κ e t₀).2 + δ / 2, hz.1, hz.2, by linarith, by linarith,
          ⟨le_refl _, by linarith [hz.2]⟩, hz.2⟩
    have hE : (G e).IsTurnWindow x₀ x₁ a' b' top κ (t₀ - w) (t₀ + w) t₀ :=
      (hwin' a' b' ha1 ha2 hb1 hb2).self_of_nhds t₀ ht₀I hcrit hτe2 hbef haft
    exact hE.isLevelWord_of_order hord' hzI (by rw [hq2]; exact hin)

/-- Near a cusp whose acceleration is not horizontal the window reads a cap (when
the second derivative of the height is negative; else a cup) or the same with crossed legs.
At the time of the cusp the levels of the window below the cusp (above it, for a cup) read the
two branches, and the left one is a regular point of the component of the cusp. -/
theorem IsCuspEvent.exists_isWordPairAt {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e : ℝ} {κ : Fin a ⊕ Fin c} {t₀ : ℝ} (h : IsCuspEvent G e κ t₀)
    (hz : (iteratedDeriv 2 (projCurve G κ e) t₀).2 ≠ 0)
    (hq : 0 < (projCurve G κ e t₀).2 ∧ (projCurve G κ e t₀).2 < (G e).height) :
    ∃ p s : Bool,
      IsWordPairAt G e (projCurve G κ e t₀)
        (turnWord (decide ((iteratedDeriv 2 (projCurve G κ e) t₀).2 < 0)) s)
        (curlWord (decide ((iteratedDeriv 2 (projCurve G κ e) t₀).2 < 0)) p s) ∧
      ∃ ε > 0, ∀ x₀ x₁ : ℝ, (projCurve G κ e t₀).1 - ε < x₀ →
        x₀ < (projCurve G κ e t₀).1 → (projCurve G κ e t₀).1 < x₁ →
        x₁ < (projCurve G κ e t₀).1 + ε → ∃ δ > 0, ∀ z : ℝ,
          ((iteratedDeriv 2 (projCurve G κ e) t₀).2 < 0 → (projCurve G κ e t₀).2 - δ < z →
            z < (projCurve G κ e t₀).2 → (G e).IsLevelWord x₀ x₁ z [!s, s] ∧
            ∃ t₁ ∈ familyDomain (a := a) (c := c) κ, ((G e).comp κ t₁).2.2 = z ∧
              x₀ < ((G e).comp κ t₁).1 ∧ ((G e).comp κ t₁).1 < x₁ ∧
              ((!s) = true ↔ (deriv ((G e).comp κ) t₁).2.2 < 0)) ∧
          (0 < (iteratedDeriv 2 (projCurve G κ e) t₀).2 → (projCurve G κ e t₀).2 < z →
            z < (projCurve G κ e t₀).2 + δ → (G e).IsLevelWord x₀ x₁ z [s, !s] ∧
            ∃ t₁ ∈ familyDomain (a := a) (c := c) κ, ((G e).comp κ t₁).2.2 = z ∧
              x₀ < ((G e).comp κ t₁).1 ∧ ((G e).comp κ t₁).1 < x₁ ∧
              (s = true ↔ (deriv ((G e).comp κ) t₁).2.2 < 0)) := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · obtain ⟨p, s, h1, ε, hε, h2⟩ := h.exists_isWordPairAt_aux hG (top := true) hneg hq
    refine ⟨p, s, ?_, ε, hε, fun x₀ x₁ a1 a2 a3 a4 => ?_⟩
    · rw [decide_eq_true hneg]
      exact h1
    · obtain ⟨δ, hδ, h3⟩ := h2 x₀ x₁ a1 a2 a3 a4
      refine ⟨δ, hδ, fun z =>
        ⟨fun _ hz1 hz2 => ?_, fun hpos' => absurd hpos' (not_lt.2 hneg.le)⟩⟩
      exact h3 z ⟨hz1, hz2⟩
  · obtain ⟨p, s, h1, ε, hε, h2⟩ := h.exists_isWordPairAt_aux hG (top := false) hpos hq
    refine ⟨p, s, ?_, ε, hε, fun x₀ x₁ a1 a2 a3 a4 => ?_⟩
    · rw [decide_eq_false (not_lt.2 hpos.le)]
      exact h1
    · obtain ⟨δ, hδ, h3⟩ := h2 x₀ x₁ a1 a2 a3 a4
      refine ⟨δ, hδ, fun z =>
        ⟨fun hneg' => absurd hneg' (not_lt.2 hpos.le), fun _ hz1 hz2 => ?_⟩⟩
      exact h3 z ⟨hz1, hz2⟩

end TangleB
