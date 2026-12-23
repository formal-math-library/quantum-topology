/-
Events of the height of a family of tangles: the degenerate points of the height of a family
with generic heights, as structures that record what the local analysis of each of them uses.
-/
import Canon.Lemmas.Tangle.HeightDefects
import Canon.Lemmas.Tangle.DefectEvents

/-!
# Events of the height of a family of tangles

At a time `e` at which the heights of the projection of a family of tangles are generic
(`TangleB.HasGenericHeights`) and the defects of the projection are nondegenerate
(`TangleB.HasNondegenerateDefects`), a degenerate point of the height over a point `x` of the
plane (`TangleB.IsHeightDefectOver`) is one of five events.  Three of them are the events of the
projection, `TangleB.IsCuspEvent`, `TangleB.IsTangencyEvent` and `TangleB.IsTripleEvent`; the two
others belong to the height alone:

* `TangleB.IsBirthEvent`: a pair of critical points of the height is born or dies;
* `TangleB.IsCrossCritEvent`: a double point passes a critical point of the height.

## Main results

* `TangleB.fderiv_flatCritMap_apply`: the derivative of `TangleB.flatCritMap`.
* `TangleB.HasGenericHeights.isBirthEvent`, `TangleB.HasGenericHeights.isCrossCritEvent`: the two
  events of the height, from the vanishing of the derivatives that defines them.
* `TangleB.IsTangencyEvent.deriv_snd_ne_zero`, `TangleB.IsTripleEvent.deriv_snd_ne_zero`: no
  branch of a tangency or of a triple point is horizontal.
* `TangleB.HasGenericHeights.isHeightEventAt`: a degenerate point of the height is one of the
  five events, and no other node of the projection lies at its height.
-/

open Set Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The two events of the height -/

/-- At the time `e` a pair of critical points of the height is born or dies at the parameter
`t₀` of the `k`-th component: the first two derivatives of the height vanish there and the
third does not, the vertical velocity at `t₀` changes with the time at a nonzero rate, the
branch is not vertical, and no other point of the tangle lies over the point. -/
structure IsBirthEvent (F : ℝ → TangleB a c) (e : ℝ) (k : Fin a ⊕ Fin c) (t₀ : ℝ) : Prop where
  /-- The parameter lies in the parameter set of the component. -/
  mem : t₀ ∈ familyDomain k
  /-- The point is a critical point of the height. -/
  deriv_eq_zero : (deriv (projCurve F k e) t₀).2 = 0
  /-- The second derivative of the height vanishes. -/
  deriv2_eq_zero : (iteratedDeriv 2 (projCurve F k e) t₀).2 = 0
  /-- The third derivative of the height does not vanish. -/
  deriv3_ne_zero : (iteratedDeriv 3 (projCurve F k e) t₀).2 ≠ 0
  /-- The vertical velocity at the parameter changes with the time at a nonzero rate. -/
  timeDeriv_ne_zero : (deriv (fun u => deriv (projCurve F k u) t₀) e).2 ≠ 0
  /-- The horizontal velocity does not vanish. -/
  deriv_fst_ne_zero : (deriv (projCurve F k e) t₀).1 ≠ 0
  /-- The point is a nondegenerate zero of `TangleB.flatCritMap`. -/
  injective_fderiv : Function.Injective (fderiv ℝ (flatCritMap (projCurve F k)) (e, t₀))
  /-- No other point of the tangle lies over the point. -/
  alone : ∀ k' t', t' ∈ familyDomain k' → projCurve F k' e t' = projCurve F k e t₀ →
    familyCurve F k' e t' = familyCurve F k e t₀

/-- At the time `e` a double point passes a critical point of the height: the points of
parameters `t₁` and `t₂` of the components `k₁` and `k₂` are different points of the tangle
over one point of the plane, the first is a critical point of the height at which the second
derivative of the height does not vanish and the branch is not vertical, the second branch is
not horizontal, the configuration is a nondegenerate zero of `TangleB.crossCritMap`, and no
third point of the tangle lies over the point. -/
structure IsCrossCritEvent (F : ℝ → TangleB a c) (e : ℝ) (k₁ : Fin a ⊕ Fin c) (t₁ : ℝ)
    (k₂ : Fin a ⊕ Fin c) (t₂ : ℝ) : Prop where
  /-- The first parameter lies in the parameter set of its component. -/
  mem₁ : t₁ ∈ familyDomain k₁
  /-- The second parameter lies in the parameter set of its component. -/
  mem₂ : t₂ ∈ familyDomain k₂
  /-- The two points of the tangle are distinct. -/
  ne : familyCurve F k₁ e t₁ ≠ familyCurve F k₂ e t₂
  /-- The two points lie over the same point of the plane. -/
  proj_eq : projCurve F k₁ e t₁ = projCurve F k₂ e t₂
  /-- The first point is a critical point of the height. -/
  deriv_eq_zero : (deriv (projCurve F k₁ e) t₁).2 = 0
  /-- The second derivative of the height does not vanish at the first point. -/
  deriv2_ne_zero : (iteratedDeriv 2 (projCurve F k₁ e) t₁).2 ≠ 0
  /-- The horizontal velocity of the first branch does not vanish. -/
  deriv_fst_ne_zero : (deriv (projCurve F k₁ e) t₁).1 ≠ 0
  /-- The second branch is not horizontal. -/
  deriv_ne_zero : (deriv (projCurve F k₂ e) t₂).2 ≠ 0
  /-- The configuration is a nondegenerate zero of `TangleB.crossCritMap`. -/
  injective_fderiv : Function.Injective
    (fderiv ℝ (crossCritMap (projCurve F k₁) (projCurve F k₂)) (e, t₁, t₂))
  /-- No third point of the tangle lies over the point. -/
  alone : ∀ k' t', t' ∈ familyDomain k' → projCurve F k' e t' = projCurve F k₁ e t₁ →
    familyCurve F k' e t' = familyCurve F k₁ e t₁ ∨ familyCurve F k' e t' = familyCurve F k₂ e t₂

/-- At the time `e` a degenerate point of the height of the family `F` lies over the point `x`
of the plane, it is one of the five events, and nothing else happens at its height: over `x`
there is a cusp event whose acceleration is not horizontal, a tangency event or a triple point
event without horizontal branch, a birth or death of critical points of the height, or a double
point passing a critical point of the height; and no node of the projection over another point
of the plane has the height of `x`. -/
def IsHeightEventAt (F : ℝ → TangleB a c) (e : ℝ) (x : ℝ × ℝ) : Prop :=
  (∀ y, IsNodeOver F e y → x.2 = y.2 → x = y) ∧
    ((∃ k t₀, IsCuspEvent F e k t₀ ∧ projCurve F k e t₀ = x ∧
        (iteratedDeriv 2 (projCurve F k e) t₀).2 ≠ 0) ∨
      (∃ k₁ t₁ k₂ t₂, IsTangencyEvent F e k₁ t₁ k₂ t₂ ∧ projCurve F k₁ e t₁ = x ∧
        (deriv (projCurve F k₁ e) t₁).2 ≠ 0 ∧ (deriv (projCurve F k₂ e) t₂).2 ≠ 0) ∨
      (∃ k t, IsTripleEvent F e k t ∧ projCurve F (k 0) e (t 0) = x ∧
        ∀ l, (deriv (projCurve F (k l) e) (t l)).2 ≠ 0) ∨
      (∃ k t₀, IsBirthEvent F e k t₀ ∧ projCurve F k e t₀ = x) ∨
      ∃ k₁ t₁ k₂ t₂, IsCrossCritEvent F e k₁ t₁ k₂ t₂ ∧ projCurve F k₁ e t₁ = x)

/-! ### The derivative of the map of the flat critical points -/

/-- The second derivative of a curve is the derivative of its velocity. -/
theorem iteratedDeriv_two_eq_deriv_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- The third derivative of a curve is the derivative of its second derivative. -/
theorem iteratedDeriv_three_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) :=
  iteratedDeriv_succ

/-- The second derivative of a moving curve is a moving curve. -/
theorem contDiff_iteratedDeriv_two_moving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → ℝ → E} (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => iteratedDeriv 2 (γ p.1) p.2 := by
  simp only [iteratedDeriv_two_eq_deriv_deriv]
  exact contDiff_deriv_moving (γ := fun u τ => deriv (γ u) τ) (contDiff_deriv_moving hγ)

/-- The map `TangleB.flatCritMap` of a moving plane curve is smooth. -/
theorem contDiff_flatCritMap {γ : ℝ → ℝ → ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) : ContDiff ℝ ∞ (flatCritMap γ) :=
  (contDiff_snd.comp (contDiff_deriv_moving hγ)).prodMk
    (contDiff_snd.comp (contDiff_iteratedDeriv_two_moving hγ))

/-- The derivative of `TangleB.flatCritMap` at the time `s` and the parameter `t`: in the
direction of the time it records the rates of change of the first two derivatives of the height,
and in the direction of the parameter the second and the third derivative of the height. -/
theorem fderiv_flatCritMap_apply {γ : ℝ → ℝ → ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) (s t a b : ℝ) :
    fderiv ℝ (flatCritMap γ) (s, t) (a, b) =
      (a * (deriv (fun σ => deriv (γ σ) t) s).2 + b * (iteratedDeriv 2 (γ s) t).2,
        a * (deriv (fun σ => iteratedDeriv 2 (γ σ) t) s).2 +
          b * (iteratedDeriv 3 (γ s) t).2) := by
  have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (γ p.1) p.2 := contDiff_deriv_moving hγ
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => iteratedDeriv 2 (γ p.1) p.2 :=
    contDiff_iteratedDeriv_two_moving hγ
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (deriv (γ p.1) p.2).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (fderiv ℝ (fun p : ℝ × ℝ => deriv (γ p.1) p.2) (s, t))) (s, t) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (s, t)
      (hasFDerivAt_moving (γ := fun u τ => deriv (γ u) τ) hV (s, t))
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (iteratedDeriv 2 (γ p.1) p.2).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (fderiv ℝ (fun p : ℝ × ℝ => iteratedDeriv 2 (γ p.1) p.2) (s, t))) (s, t) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (s, t)
      (hasFDerivAt_moving (γ := fun u τ => iteratedDeriv 2 (γ u) τ) hA (s, t))
  have h3 : HasFDerivAt (flatCritMap γ)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (fderiv ℝ (fun p : ℝ × ℝ => deriv (γ p.1) p.2) (s, t))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (fderiv ℝ (fun p : ℝ × ℝ => iteratedDeriv 2 (γ p.1) p.2) (s, t)))) (s, t) :=
    h1.prodMk h2
  rw [h3.fderiv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    fderiv_moving_apply' (γ := fun u τ => deriv (γ u) τ) hV,
    fderiv_moving_apply' (γ := fun u τ => iteratedDeriv 2 (γ u) τ) hA]
  have e1 : deriv (fun τ => deriv (γ s) τ) t = iteratedDeriv 2 (γ s) t := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
  have e2 : deriv (fun τ => iteratedDeriv 2 (γ s) τ) t = iteratedDeriv 3 (γ s) t := by
    rw [iteratedDeriv_three_eq_deriv]
  rw [e1, e2]
  simp [timeDeriv]

/-! ### The events of the height of a family with generic heights -/

variable {G : ℝ → TangleB a c} {e : ℝ}

/-- **Flat critical points are births or deaths.**  In a family whose heights are generic at
the time `e`, a critical point of the height at which the second derivative of the height
vanishes is a birth event: the third derivative of the height and the rate of change of the
vertical velocity do not vanish, the branch is not vertical and no other point of the tangle
lies over the point. -/
theorem HasGenericHeights.isBirthEvent (hG : IsSmoothFamily G) (hh : HasGenericHeights G e)
    {k : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain k)
    (h1 : (deriv (projCurve G k e) t).2 = 0)
    (h2 : (iteratedDeriv 2 (projCurve G k e) t).2 = 0) : IsBirthEvent G e k t := by
  have hinj := hh.flatCrit k t ht h1 h2
  have hγ := hG.contDiff_projCurve k
  have h3 : (iteratedDeriv 3 (projCurve G k e) t).2 ≠ 0 := by
    intro h3
    have h0 : fderiv ℝ (flatCritMap (projCurve G k)) (e, t) (0, 1) =
        fderiv ℝ (flatCritMap (projCurve G k)) (e, t) 0 := by
      rw [fderiv_flatCritMap_apply hγ, map_zero, h2, h3]
      simp
    have h4 := hinj h0
    simp at h4
  refine ⟨ht, h1, h2, h3, fun h5 => ?_, fun h5 => ?_, hinj, fun k' t' ht' hp => ?_⟩
  · have h0 : fderiv ℝ (flatCritMap (projCurve G k)) (e, t)
        ((iteratedDeriv 3 (projCurve G k e) t).2,
          -(deriv (fun σ => iteratedDeriv 2 (projCurve G k σ) t) e).2) =
        fderiv ℝ (flatCritMap (projCurve G k)) (e, t) 0 := by
      rw [fderiv_flatCritMap_apply hγ, map_zero, h2, h5]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [Prod.snd_zero]
        ring
    have h4 := hinj h0
    exact h3 (congrArg Prod.fst h4)
  · exact hh.cusp k t ht (Prod.ext h5 h1) h2
  · by_contra hne
    exact (hh.crossCrit k t k' t' ht ht' (Ne.symm hne) hp.symm h1).2.1 h2

/-- **Double points with a critical branch are events.**  In a family whose heights are generic
and whose defects are nondegenerate at the time `e`, two different points of the tangle over one
point of the plane, the first a critical point of the height, form a crossing event of the
height. -/
theorem HasGenericHeights.isCrossCritEvent (hh : HasGenericHeights G e)
    (hd : HasNondegenerateDefects G e) {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ familyDomain k₁) (h₂ : t₂ ∈ familyDomain k₂)
    (hne : familyCurve G k₁ e t₁ ≠ familyCurve G k₂ e t₂)
    (hp : projCurve G k₁ e t₁ = projCurve G k₂ e t₂)
    (h1 : (deriv (projCurve G k₁ e) t₁).2 = 0) : IsCrossCritEvent G e k₁ t₁ k₂ t₂ := by
  obtain ⟨hinj, h2, h3⟩ := hh.crossCrit k₁ t₁ k₂ t₂ h₁ h₂ hne hp h1
  refine ⟨h₁, h₂, hne, hp, h1, h2, fun h5 => ?_, h3, hinj, fun k' t' ht' hp' => ?_⟩
  · exact hne (hd.cusp_alone k₁ t₁ k₂ t₂ h₁ h₂ (Prod.ext h5 h1) hp.symm).symm
  · by_contra hcon
    push Not at hcon
    exact hh.triple k₁ t₁ k₂ t₂ k' t' h₁ h₂ ht' hne (Ne.symm hcon.1) (Ne.symm hcon.2) hp
      hp'.symm h1

/-- **No branch of a tangency is horizontal.**  In a family whose heights are generic at the
time `e`, neither of the two branches of a tangency event is a critical point of the height. -/
theorem IsTangencyEvent.deriv_snd_ne_zero (hh : HasGenericHeights G e)
    {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ} (h : IsTangencyEvent G e k₁ t₁ k₂ t₂) :
    (deriv (projCurve G k₁ e) t₁).2 ≠ 0 ∧ (deriv (projCurve G k₂ e) t₂).2 ≠ 0 := by
  have hdet := h.det_eq_zero
  unfold det2 at hdet
  constructor
  · intro h1
    have h3 := (hh.crossCrit k₁ t₁ k₂ t₂ h.mem₁ h.mem₂ h.ne h.proj_eq h1).2.2
    rw [h1, zero_mul, sub_zero] at hdet
    exact h.deriv_ne_zero₁ (Prod.ext ((mul_eq_zero.1 hdet).resolve_right h3) h1)
  · intro h1
    have h3 := (hh.crossCrit k₂ t₂ k₁ t₁ h.mem₂ h.mem₁ h.ne.symm h.proj_eq.symm h1).2.2
    rw [h1, mul_zero, zero_sub, neg_eq_zero] at hdet
    exact h.deriv_ne_zero₂ (Prod.ext ((mul_eq_zero.1 hdet).resolve_left h3) h1)

/-- **No branch of a triple point is horizontal.**  In a family whose heights are generic at
the time `e`, none of the three branches of a triple point event is a critical point of the
height. -/
theorem IsTripleEvent.deriv_snd_ne_zero (hh : HasGenericHeights G e)
    {k : Fin 3 → Fin a ⊕ Fin c} {t : Fin 3 → ℝ} (h : IsTripleEvent G e k t) (l : Fin 3) :
    (deriv (projCurve G (k l) e) (t l)).2 ≠ 0 := by
  have key : ∀ l₁ l₂ l₃ : Fin 3, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      (deriv (projCurve G (k l₁) e) (t l₁)).2 ≠ 0 := fun l₁ l₂ l₃ h12 h13 h23 =>
    hh.triple (k l₁) (t l₁) (k l₂) (t l₂) (k l₃) (t l₃) (h.mem l₁) (h.mem l₂) (h.mem l₃)
      (h.ne l₁ l₂ h12) (h.ne l₁ l₃ h13) (h.ne l₂ l₃ h23)
      ((h.proj_eq l₁).trans (h.proj_eq l₂).symm) ((h.proj_eq l₁).trans (h.proj_eq l₃).symm)
  fin_cases l
  · exact key 0 1 2 (by decide) (by decide) (by decide)
  · exact key 1 0 2 (by decide) (by decide) (by decide)
  · exact key 2 0 1 (by decide) (by decide) (by decide)

/-- **Degenerate points of the height are events.**  In a smooth family whose heights are
generic and whose defects are nondegenerate at the time `e`, a degenerate point of the height
over the point `x` of the plane is a cusp event with acceleration not horizontal, a tangency
event or a triple point event without horizontal branch, a birth event or a crossing event of
the height; and no node over another point of the plane has the height of `x`. -/
theorem HasGenericHeights.isHeightEventAt (hG : IsSmoothFamily G) (hh : HasGenericHeights G e)
    (hd : HasNondegenerateDefects G e) {x : ℝ × ℝ} (hx : IsHeightDefectOver G e x) :
    IsHeightEventAt G e x := by
  refine ⟨fun y hy hxy => hh.level_defect x y hx hy hxy, ?_⟩
  rcases hx with ⟨k, t, ht, hpx, h1, h2⟩ | ⟨k₁, t₁, k₂, t₂, h₁, h₂, hne, hx₁, hx₂, h1⟩ | hx
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, t, hh.isBirthEvent hG ht h1 h2, hpx⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k₁, t₁, k₂, t₂,
      hh.isCrossCritEvent hd h₁ h₂ hne (hx₁.trans hx₂.symm) h1, hx₁⟩)))
  · by_cases hc : IsCuspOver G e x
    · obtain ⟨k, t, ht, hpx, h0⟩ := hc
      exact Or.inl ⟨k, t, hd.isCuspEvent ht h0, hpx, hh.cusp k t ht h0⟩
    have hnc : ∀ k t, t ∈ familyDomain k → deriv (projCurve G k e) t ≠ 0 := by
      intro k t ht h0
      have hy : IsDefectOver G e (projCurve G k e t) := Or.inl ⟨k, t, ht, rfl, h0⟩
      exact hc ⟨k, t, ht, hd.unique _ x hy hx, h0⟩
    by_cases hta : IsTangencyOver G e x
    · obtain ⟨k₁, t₁, k₂, t₂, h₁, h₂, hne', hx₁, hx₂, hdet⟩ := hta
      have hev := hd.isTangencyEvent hnc h₁ h₂ hne' (hx₁.trans hx₂.symm) hdet
      exact Or.inr (Or.inl ⟨k₁, t₁, k₂, t₂, hev, hx₁, hev.deriv_snd_ne_zero hh⟩)
    obtain ⟨k, t, hmem, hne', hpx⟩ := (hx.resolve_left hc).resolve_left hta
    have hev : IsTripleEvent G e k t := by
      refine hd.isTripleEvent hmem hne' (fun l => (hpx l).trans (hpx 0).symm) ?_
      intro l l' hll hdet
      exact hta ⟨k l, t l, k l', t l', hmem l, hmem l', hne' l l' hll, hpx l, hpx l', hdet⟩
    exact Or.inr (Or.inr (Or.inl ⟨k, t, hev, hpx 0, fun l => hev.deriv_snd_ne_zero hh l⟩))

end TangleB
