/-
The event of a double point passing a critical point of the height: near the time of the
event a small window round the point reads the crossing on one leg or on the other leg of the
cap or cup.
-/
import Canon.Lemmas.Tangle.CrossTurnWindow
import Canon.Lemmas.Tangle.MorseTurnLayer
import Canon.Lemmas.Tangle.MorseEvents
import Canon.Lemmas.Tangle.HeightLevels
import Canon.Lemmas.Tangle.EventLocal

/-!
# A double point passing a critical point of the height

At a time `e` of a smooth family of tangles at which a double point of the diagram sits at a
nondegenerate critical point of the height (`TangleB.IsCrossCritEvent`), the diagram near the
point consists of a cap or cup and of a strand through its critical point.  Before and after
the event the strand crosses one of the two legs.

* `TangleB.IsCrossCritEvent.exists_isCrossTurnWindow`: every small window round the point is,
  for all times close to `e`, a window of a turn crossed by a strand
  (`TangleB.IsCrossTurnWindow`); the crossing sits at the critical point only at the time `e`.
* `TangleB.IsCrossCritEvent.isWordPairAt_cap`, `TangleB.IsCrossCritEvent.isWordPairAt_cup`: near
  the time `e` every small window round the point reads one of two words of two slabs
  (`TangleB.IsWordPairAt`), the crossing on the left leg or on the right leg of the cap or cup;
  the two words are those of the relations `TangleB.RibbonCat.ofWord_cross_cap` and
  `TangleB.RibbonCat.ofWord_cup_cross`.
* `TangleB.IsCrossCritEvent.exists_isWordPairAt`: the two cases in one statement.
-/

open Set Filter Autonomous.WordCat Reidemeister.Smooth
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ} {G : ℝ → TangleB a c} {e : ℝ} {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ}

/-! ### The two branches near the point of the event -/

/-- A point of a member of a family over which lies another point of the member is not an end
point of an arc. -/
theorem param_mem_Ioo_of_projCurve_eq (F : ℝ → TangleB a c) (u : ℝ) {k k' : Fin a ⊕ Fin c}
    {t t' : ℝ} (ht : t ∈ familyDomain k) (ht' : t' ∈ familyDomain k')
    (hne : familyCurve F k u t ≠ familyCurve F k' u t')
    (hp : projCurve F k u t = projCurve F k' u t') : k.isLeft = true → 0 < t ∧ t < 1 := by
  intro hk
  cases k with
  | inl i =>
    have hq : familyCurve F k' u t' ∈ (F u).carrier := by
      rw [carrier_eq_image_jets]
      exact ⟨_, (F u).comp_mem_jets k' ht', by rw [comp_eq_familyCurve]⟩
    exact mem_Ioo_of_proj_arc_eq (F u) ht hq hne hp
  | inr j => exact absurd hk (by simp)

/-- The two points of a double point passing a critical point have different depths. -/
theorem IsCrossCritEvent.depth_ne (h : IsCrossCritEvent G e k₁ t₁ k₂ t₂) :
    (familyCurve G k₁ e t₁).2.1 ≠ (familyCurve G k₂ e t₂).2.1 := by
  intro hy
  have hp := h.proj_eq
  exact h.ne (Prod.ext (Prod.ext_iff.1 hp).1 (Prod.ext hy (Prod.ext_iff.1 hp).2))

/-- At the time of the event, the points of the tangle at the height of the event and near its
abscissa are the two points of the double point. -/
theorem IsCrossCritEvent.exists_forall_eq (hG : IsSmoothFamily G)
    (h : IsCrossCritEvent G e k₁ t₁ k₂ t₂) :
    ∃ ε > 0, ∀ j ∈ (G e).jets, j.1.2.2 = (projCurve G k₁ e t₁).2 →
      |j.1.1 - (projCurve G k₁ e t₁).1| < ε →
      j.1 = familyCurve G k₁ e t₁ ∨ j.1 = familyCurve G k₂ e t₂ := by
  -- the height of the event is attained on each branch only at its parameter
  have hw₁ : ∀ᶠ s in 𝓝[≠] t₁, ((G e).comp k₁ s).2.2 ≠ (projCurve G k₁ e t₁).2 :=
    eventually_ne_of_iteratedDeriv_ne_zero ((G e).contDiff_comp_height k₁) (n := 1)
      (by rw [← snd_iteratedDeriv_projCurve]; exact h.deriv2_ne_zero) _
  have hw₂ : ∀ᶠ s in 𝓝[≠] t₂, ((G e).comp k₂ s).2.2 ≠ (projCurve G k₁ e t₁).2 :=
    eventually_ne_of_iteratedDeriv_ne_zero ((G e).contDiff_comp_height k₂) (n := 0)
      (by
        rw [zero_add, iteratedDeriv_one, (G e).deriv_comp_height, ← snd_deriv_projCurve]
        exact h.deriv_ne_zero) _
  obtain ⟨w₁, hw₁pos, hw₁'⟩ := Metric.mem_nhdsWithin_iff.1 hw₁
  obtain ⟨w₂, hw₂pos, hw₂'⟩ := Metric.mem_nhdsWithin_iff.1 hw₂
  obtain ⟨r, hr, δ, hδ, hloc⟩ := exists_radius_forall_familyCurve_near hG (e := e)
    (x₀ := projCurve G k₁ e t₁) (k := fun b : Bool => cond b k₂ k₁)
    (τ := fun b : Bool => cond b t₂ t₁)
    (fun b => by
      cases b
      · exact h.mem₁
      · exact h.mem₂)
    (fun k' τ' hτ' hp => by
      rcases h.alone k' τ' hτ' hp with h1 | h1
      · exact ⟨false, h1⟩
      · exact ⟨true, h1⟩) (lt_min hw₁pos hw₂pos)
  refine ⟨r, hr, fun j hj hz hx => ?_⟩
  obtain ⟨κ, t, ht, rfl⟩ := (G e).mem_jets_iff_comp.1 hj
  have hdom := mem_familyDomain_of_mem_Icc κ ht
  have hball : projCurve G κ e t ∈ Metric.closedBall (projCurve G k₁ e t₁) r := by
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · have : (projCurve G κ e t).1 = ((G e).comp κ t).1 := by
        rw [comp_eq_familyCurve]
        rfl
      rw [this]
      exact hx.le
    · have : (projCurve G κ e t).2 = ((G e).comp κ t).2.2 := by
        rw [comp_eq_familyCurve]
        rfl
      rw [this, hz, sub_self, abs_zero]
      exact hr.le
  obtain ⟨b, hκ, m, hm, hm0⟩ := hloc e (by simpa using hδ) κ t hdom hball
  obtain ⟨hshift, -⟩ := comp_sub_int (G e) κ t (n := m) (fun hk => by
    cases κ with
    | inl i => exact hm0 i rfl
    | inr j => exact absurd hk (by simp))
  cases b
  · left
    have hκ' : κ = k₁ := hκ
    subst hκ'
    have hm' : |t - m - t₁| < min w₁ w₂ := hm
    have : t - m = t₁ := by
      by_contra hne
      refine hw₁' ⟨?_, hne⟩ ?_
      · rw [Metric.mem_ball, Real.dist_eq]
        exact hm'.trans_le (min_le_left _ _)
      · rw [hshift]
        exact hz
    rw [← comp_eq_familyCurve, ← this, hshift]
  · right
    have hκ' : κ = k₂ := hκ
    subst hκ'
    have hm' : |t - m - t₂| < min w₁ w₂ := hm
    have : t - m = t₂ := by
      by_contra hne
      refine hw₂' ⟨?_, hne⟩ ?_
      · rw [Metric.mem_ball, Real.dist_eq]
        exact hm'.trans_le (min_le_right _ _)
      · rw [hshift]
        exact hz
    rw [← comp_eq_familyCurve, ← this, hshift]

/-- Near the time of the event, the points of the tangle at the heights near that of the event,
over a closed interval of abscissas near its abscissa, lie on the two branches of the double
point, at parameters in any given windows round its two parameters. -/
theorem IsCrossCritEvent.eventually_cover (hG : IsSmoothFamily G)
    (h : IsCrossCritEvent G e k₁ t₁ k₂ t₂) {ε : ℝ}
    (hε : ∀ j ∈ (G e).jets, j.1.2.2 = (projCurve G k₁ e t₁).2 →
      |j.1.1 - (projCurve G k₁ e t₁).1| < ε →
      j.1 = familyCurve G k₁ e t₁ ∨ j.1 = familyCurve G k₂ e t₂)
    {x₀ x₁ : ℝ} (hx₀ : (projCurve G k₁ e t₁).1 - ε < x₀) (hx₁ : x₁ < (projCurve G k₁ e t₁).1 + ε)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hwin₁ : k₁.isLeft = true → 0 < t₁ - ρ₁ ∧ t₁ + ρ₁ < 1)
    (hwin₂ : k₂.isLeft = true → 0 < t₂ - ρ₂ ∧ t₂ + ρ₂ < 1) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, (projCurve G k₁ e t₁).2), ∀ j ∈ (G p.1).jets, j.1.1 ∈ Icc x₀ x₁ →
      j.1.2.2 = p.2 →
      (∃ t ∈ Ioo (t₁ - ρ₁) (t₁ + ρ₁), j = ((G p.1).comp k₁ t, deriv ((G p.1).comp k₁) t)) ∨
        ∃ t ∈ Ioo (t₂ - ρ₂) (t₂ + ρ₂), j = ((G p.1).comp k₂ t, deriv ((G p.1).comp k₂) t) := by
  obtain ⟨r₁, hr₁, hev₁⟩ := exists_eventually_jet_window hG e hρ₁ h.mem₁ hwin₁
  obtain ⟨r₂, hr₂, hev₂⟩ := exists_eventually_jet_window hG e hρ₂ h.mem₂ hwin₂
  have hV : IsOpen ({j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | dist j.1 (familyCurve G k₁ e t₁) < r₁} ∪
      {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | dist j.1 (familyCurve G k₂ e t₂) < r₂}) :=
    (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).union
      (isOpen_lt (continuous_fst.dist continuous_const) continuous_const)
  have hlev := eventually_level_jets_mem hG (e := e) (z₀ := (projCurve G k₁ e t₁).2) (x₀ := x₀)
    (x₁ := x₁) hV (fun j hj hz h0 h1 => by
      rcases hε j hj hz (abs_lt.2 ⟨by linarith, by linarith⟩) with e1 | e1
      · left
        show dist j.1 (familyCurve G k₁ e t₁) < r₁
        rw [e1, dist_self]
        exact hr₁
      · right
        show dist j.1 (familyCurve G k₂ e t₂) < r₂
        rw [e1, dist_self]
        exact hr₂)
  have h1' := (continuous_fst.tendsto (e, (projCurve G k₁ e t₁).2)).eventually hev₁
  have h2' := (continuous_fst.tendsto (e, (projCurve G k₁ e t₁).2)).eventually hev₂
  filter_upwards [hlev, h1', h2'] with p hp hp1 hp2 j hj hx hz
  rcases hp j hj hz hx.1 hx.2 with hV1 | hV2
  · obtain ⟨t, ht, rfl⟩ := hp1 j hj hV1
    exact Or.inl ⟨t, ht, by rw [comp_eq_familyCurve]⟩
  · obtain ⟨t, ht, rfl⟩ := hp2 j hj hV2
    exact Or.inr ⟨t, ht, by rw [comp_eq_familyCurve]⟩

/-- **The open conditions of the event.**  For times near the time of the event and parameters
near the two parameters of the double point, the first branch is flatter than the second, the
two points have different depths, in the same order as at the event, the horizontal velocity
of the first branch and the vertical velocity of the second keep their signs, and a double
point at a critical point of the height of the first branch occurs only at the time of the
event. -/
theorem IsCrossCritEvent.exists_radius (hG : IsSmoothFamily G)
    (h : IsCrossCritEvent G e k₁ t₁ k₂ t₂) :
    ∃ r > 0, ∀ u t t' : ℝ, |u - e| < r → |t - t₁| < r → |t' - t₂| < r →
      |(deriv (familyCurve G k₁ u) t).2.2 * (deriv (familyCurve G k₂ u) t').1| <
        |(deriv (familyCurve G k₁ u) t).1 * (deriv (familyCurve G k₂ u) t').2.2| ∧
      (familyCurve G k₁ u t).2.1 ≠ (familyCurve G k₂ u t').2.1 ∧
      ((familyCurve G k₁ e t₁).2.1 < (familyCurve G k₂ e t₂).2.1 ↔
        (familyCurve G k₁ u t).2.1 < (familyCurve G k₂ u t').2.1) ∧
      (0 < (deriv (familyCurve G k₁ e) t₁).1 ↔ 0 < (deriv (familyCurve G k₁ u) t).1) ∧
      ((deriv (familyCurve G k₂ e) t₂).2.2 < 0 ↔ (deriv (familyCurve G k₂ u) t').2.2 < 0) ∧
      (projCurve G k₁ u t = projCurve G k₂ u t' → (deriv (familyCurve G k₁ u) t).2.2 = 0 →
        u = e) := by
  -- the two points with their velocities, as functions of the time and the two parameters
  have hJ₁ : Continuous fun x : ℝ × ℝ × ℝ =>
      (familyCurve G k₁ x.1 x.2.1, deriv (familyCurve G k₁ x.1) x.2.1) :=
    (hG.continuous_familyJet k₁).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hJ₂ : Continuous fun x : ℝ × ℝ × ℝ =>
      (familyCurve G k₂ x.1 x.2.2, deriv (familyCurve G k₂ x.1) x.2.2) :=
    (hG.continuous_familyJet k₂).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hz₁ : (deriv (familyCurve G k₁ e) t₁).2.2 = 0 := by
    have := h.deriv_eq_zero
    rw [deriv_projCurve] at this
    exact this
  have hx₁ : (deriv (familyCurve G k₁ e) t₁).1 ≠ 0 := by
    have := h.deriv_fst_ne_zero
    rw [deriv_projCurve] at this
    exact this
  have hz₂ : (deriv (familyCurve G k₂ e) t₂).2.2 ≠ 0 := by
    have := h.deriv_ne_zero
    rw [deriv_projCurve] at this
    exact this
  have hy := h.depth_ne
  -- the five conditions near the event
  have O1 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (e, t₁, t₂),
      |(deriv (familyCurve G k₁ x.1) x.2.1).2.2 * (deriv (familyCurve G k₂ x.1) x.2.2).1| <
        |(deriv (familyCurve G k₁ x.1) x.2.1).1 * (deriv (familyCurve G k₂ x.1) x.2.2).2.2| := by
    refine ContinuousAt.eventually_lt (Continuous.continuousAt ?_) (Continuous.continuousAt ?_) ?_
    · exact (hJ₁.snd.snd.snd.mul hJ₂.snd.fst).abs
    · exact (hJ₁.snd.fst.mul hJ₂.snd.snd.snd).abs
    · show |(deriv (familyCurve G k₁ e) t₁).2.2 * (deriv (familyCurve G k₂ e) t₂).1| <
        |(deriv (familyCurve G k₁ e) t₁).1 * (deriv (familyCurve G k₂ e) t₂).2.2|
      rw [hz₁, zero_mul, abs_zero]
      exact abs_pos.2 (mul_ne_zero hx₁ hz₂)
  have O2 := eventually_ne_and_iff_lt (x := ((e, t₁, t₂) : ℝ × ℝ × ℝ))
    (f := fun x : ℝ × ℝ × ℝ => (familyCurve G k₁ x.1 x.2.1).2.1)
    (g := fun x : ℝ × ℝ × ℝ => (familyCurve G k₂ x.1 x.2.2).2.1)
    hJ₁.fst.snd.fst.continuousAt hJ₂.fst.snd.fst.continuousAt hy Iff.rfl
  have O3 := eventually_ne_and_iff_lt (x := ((e, t₁, t₂) : ℝ × ℝ × ℝ))
    (f := fun _ : ℝ × ℝ × ℝ => (0 : ℝ))
    (g := fun x : ℝ × ℝ × ℝ => (deriv (familyCurve G k₁ x.1) x.2.1).1)
    continuousAt_const hJ₁.snd.fst.continuousAt hx₁.symm Iff.rfl
  have O4 := eventually_ne_and_iff_lt (x := ((e, t₁, t₂) : ℝ × ℝ × ℝ))
    (f := fun x : ℝ × ℝ × ℝ => (deriv (familyCurve G k₂ x.1) x.2.2).2.2)
    (g := fun _ : ℝ × ℝ × ℝ => (0 : ℝ))
    hJ₂.snd.snd.snd.continuousAt continuousAt_const hz₂ Iff.rfl
  have hγ₁ := hG.contDiff_projCurve k₁
  have hγ₂ := hG.contDiff_projCurve k₂
  have hcc : ContDiff ℝ ∞ (crossCritMap (projCurve G k₁) (projCurve G k₂)) := by
    refine ContDiff.prodMk ?_ ?_
    · exact (hγ₁.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).sub
        (hγ₂.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
    · exact ((contDiff_deriv_moving hγ₁).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).snd
  have O5 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (e, t₁, t₂), x ≠ (e, t₁, t₂) →
      crossCritMap (projCurve G k₁) (projCurve G k₂) x ≠ 0 :=
    eventually_nhdsWithin_iff.1 (eventually_ne_zero_of_injective_fderiv
      (hcc.differentiable (by simp) _) fun _ => h.injective_fderiv)
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 (O1.and (O2.and (O3.and (O4.and O5))))
  refine ⟨r, hr, fun u t t' hu ht ht' => ?_⟩
  have hd : dist ((u, t, t') : ℝ × ℝ × ℝ) (e, t₁, t₂) < r := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hu (max_lt ht ht')
  obtain ⟨h1, h2, h3, h4, h5⟩ := H hd
  refine ⟨h1, h2.1, h2.2, h3.2, h4.2, fun hp hcrit => ?_⟩
  by_contra hne
  refine h5 (fun hx => hne (congrArg Prod.fst hx)) (Prod.ext ?_ ?_)
  · exact sub_eq_zero.2 hp
  · show (deriv (projCurve G k₁ u) t).2 = 0
    rw [deriv_projCurve]
    exact hcrit

/-- The first two derivatives of a multiple of the height along a component of a tangle. -/
theorem deriv_const_mul_comp_height (T : TangleB a c) (κ : Fin a ⊕ Fin c) (σ t : ℝ) :
    deriv (fun s => σ * (T.comp κ s).2.2) t = σ * (deriv (T.comp κ) t).2.2 ∧
      deriv (deriv fun s => σ * (T.comp κ s).2.2) t =
        σ * iteratedDeriv 2 (fun s => (T.comp κ s).2.2) t := by
  have h1 : ∀ x, deriv (fun s => σ * (T.comp κ s).2.2) x = σ * (deriv (T.comp κ) x).2.2 :=
    fun x => ((T.hasDerivAt_comp_height κ x).const_mul σ).deriv
  refine ⟨h1 t, ?_⟩
  have h2 : (deriv fun s => σ * (T.comp κ s).2.2) =
      fun x => σ * deriv (fun s => (T.comp κ s).2.2) x := by
    funext x
    rw [h1 x, T.deriv_comp_height]
  have h3 : DifferentiableAt ℝ (deriv fun s => (T.comp κ s).2.2) t :=
    ((contDiff_infty_iff_deriv.1 (T.contDiff_comp_height κ)).2.differentiable (by simp)) t
  rw [h2, deriv_const_mul _ h3, iteratedDeriv_two_eq_deriv_deriv]

/-! ### The window of the event -/

/-- **The window of a double point passing a critical point.**  Let a double point of the
diagram sit at a nondegenerate critical point of the height at the time `e`, a maximum when
`top` holds and a minimum otherwise.  Then every small window of the plane round the point is,
for all times close to `e`, the window of a turn crossed by a strand
(`TangleB.IsCrossTurnWindow`), on fixed intervals of parameters round the two parameters of the
double point.  For times other than `e` the crossing does not sit at the critical point; the
depth order at the crossing, the direction of the turn and the direction of the strand are
those at the time `e`. -/
theorem IsCrossCritEvent.exists_isCrossTurnWindow (hG : IsSmoothFamily G)
    (h : IsCrossCritEvent G e k₁ t₁ k₂ t₂) {top : Bool}
    (htop : if top then (iteratedDeriv 2 (projCurve G k₁ e) t₁).2 < 0
      else 0 < (iteratedDeriv 2 (projCurve G k₁ e) t₁).2) :
    ∃ ε > 0, ∀ x₀ x₁ : ℝ, (projCurve G k₁ e t₁).1 - ε < x₀ → x₀ < (projCurve G k₁ e t₁).1 →
      (projCurve G k₁ e t₁).1 < x₁ → x₁ < (projCurve G k₁ e t₁).1 + ε →
      ∃ δ > 0, ∀ a' b' : ℝ, (projCurve G k₁ e t₁).2 - δ < a' → a' < (projCurve G k₁ e t₁).2 →
        (projCurve G k₁ e t₁).2 < b' → b' < (projCurve G k₁ e t₁).2 + δ →
        ∃ p₁ q₁ p₂ q₂ : ℝ, t₁ ∈ Ioo p₁ q₁ ∧ t₂ ∈ Ioo p₂ q₂ ∧ ∀ᶠ u in 𝓝 e, ∃ τ A B : ℝ,
          (G u).IsCrossTurnWindow x₀ x₁ a' b' top k₁ p₁ q₁ τ A k₂ p₂ q₂ B ∧ (u ≠ e → A ≠ τ) ∧
          ((familyCurve G k₁ e t₁).2.1 < (familyCurve G k₂ e t₂).2.1 ↔
            ((G u).comp k₁ A).2.1 < ((G u).comp k₂ B).2.1) ∧
          (0 < (deriv (projCurve G k₁ e) t₁).1 ↔ 0 < (deriv ((G u).comp k₁) τ).1) ∧
          ((deriv (projCurve G k₂ e) t₂).2 < 0 ↔ (deriv ((G u).comp k₂) B).2.2 < 0) := by
  -- the height of the first branch, with the sign that makes the critical point a maximum
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = if top then 1 else -1 := ⟨_, rfl⟩
  have hσ0 : σ ≠ 0 := by
    rw [hσ]
    cases top <;> simp
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ * ((G p.1).comp k₁ p.2).2.2 := by
    have h1 : (fun p : ℝ × ℝ => σ * ((G p.1).comp k₁ p.2).2.2) =
        fun p : ℝ × ℝ => σ * (familyCurve G k₁ p.1 p.2).2.2 := by
      funext p
      rw [comp_eq_familyCurve]
    rw [h1]
    exact contDiff_const.mul (hG.contDiff_familyCurve k₁).snd.snd
  have hd : deriv (fun s => σ * ((G e).comp k₁ s).2.2) t₁ = 0 := by
    rw [(deriv_const_mul_comp_height (G e) k₁ σ t₁).1, ← snd_deriv_projCurve, h.deriv_eq_zero,
      mul_zero]
  have hdd : deriv (deriv fun s => σ * ((G e).comp k₁ s).2.2) t₁ < 0 := by
    rw [(deriv_const_mul_comp_height (G e) k₁ σ t₁).2, ← snd_iteratedDeriv_projCurve, hσ]
    cases top
    · simpa using htop
    · simpa using htop
  obtain ⟨δ₀, hδ₀, Hturn⟩ := exists_turn_window (f := fun u s => σ * ((G u).comp k₁ s).2.2) hf hd
    hdd
  have hint₁ := param_mem_Ioo_of_projCurve_eq G e h.mem₁ h.mem₂ h.ne h.proj_eq
  have hint₂ := param_mem_Ioo_of_projCurve_eq G e h.mem₂ h.mem₁ h.ne.symm h.proj_eq.symm
  obtain ⟨r₀, hr₀, HO⟩ := h.exists_radius hG
  obtain ⟨ε, hε, Hiso⟩ := h.exists_forall_eq hG
  refine ⟨ε, hε, fun x₀ x₁ hx₀ hx₀' hx₁' hx₁ => ?_⟩
  -- the branches stay over the open interval of abscissas
  have hXin₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, t₁), (familyCurve G k₁ p.1 p.2).1 ∈ Ioo x₀ x₁ :=
    (hG.contDiff_familyCurve k₁).continuous.fst.continuousAt.eventually
      (isOpen_Ioo.mem_nhds ⟨hx₀', hx₁'⟩)
  have hXin₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, t₂), (familyCurve G k₂ p.1 p.2).1 ∈ Ioo x₀ x₁ := by
    refine (hG.contDiff_familyCurve k₂).continuous.fst.continuousAt.eventually
      (isOpen_Ioo.mem_nhds ?_)
    have hx : (projCurve G k₁ e t₁).1 = (familyCurve G k₂ e t₂).1 :=
      (Prod.ext_iff.1 h.proj_eq).1
    show (familyCurve G k₂ e t₂).1 ∈ Ioo x₀ x₁
    rw [← hx]
    exact ⟨hx₀', hx₁'⟩
  obtain ⟨ρx₁, hρx₁, HX₁⟩ := Metric.eventually_nhds_iff.1 hXin₁
  obtain ⟨ρx₂, hρx₂, HX₂⟩ := Metric.eventually_nhds_iff.1 hXin₂
  -- the windows of parameters
  obtain ⟨ρ₁, hρ₁, hρ₁lt, hwin₁⟩ := exists_window_radius (κ := k₁) (t₁ := t₁)
    (lt_min hr₀ (lt_min hδ₀ hρx₁)) hint₁
  obtain ⟨ρ₂, hρ₂, hρ₂lt, hwin₂⟩ := exists_window_radius (κ := k₂) (t₁ := t₂)
    (lt_min hr₀ hρx₂) hint₂
  have hρ₁r : ρ₁ < r₀ := hρ₁lt.trans_le (min_le_left _ _)
  have hρ₁δ : ρ₁ < δ₀ := hρ₁lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₁x : ρ₁ < ρx₁ := hρ₁lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hρ₂r : ρ₂ < r₀ := hρ₂lt.trans_le (min_le_left _ _)
  have hρ₂x : ρ₂ < ρx₂ := hρ₂lt.trans_le (min_le_right _ _)
  obtain ⟨δc, hδc, Hcov⟩ := Metric.eventually_nhds_iff.1
    (h.eventually_cover hG Hiso hx₀ hx₁ hρ₁ hρ₂ hwin₁ hwin₂)
  -- the ends of the first branch at the time of the event
  obtain ⟨τe, hτe, -, -, hmono, hanti, hbef, haft⟩ := (Hturn ρ₁ hρ₁ hρ₁δ.le).self_of_nhds
  have hτe_eq : τe = t₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hd (ne_of_lt (haft t₁ ⟨hlt, by linarith⟩))
    · exact absurd hd (ne_of_gt (hbef t₁ ⟨by linarith, hgt⟩))
  subst hτe_eq
  have hzP : ((G e).comp k₁ τe).2.2 = (projCurve G k₁ e τe).2 := by
    rw [comp_eq_familyCurve]
    rfl
  have hend₁ : σ * ((G e).comp k₁ (τe - ρ₁)).2.2 < σ * (projCurve G k₁ e τe).2 := by
    rw [← hzP]
    exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hend₁' : σ * ((G e).comp k₁ (τe + ρ₁)).2.2 < σ * (projCurve G k₁ e τe).2 := by
    rw [← hzP]
    exact hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  -- the ends of the second branch at the time of the event
  have hzP₂ : ((G e).comp k₂ t₂).2.2 = (projCurve G k₁ e τe).2 := by
    rw [h.proj_eq, comp_eq_familyCurve]
    rfl
  have hend₂ : (((G e).comp k₂ (t₂ - ρ₂)).2.2 < (projCurve G k₁ e τe).2 ∧
      (projCurve G k₁ e τe).2 < ((G e).comp k₂ (t₂ + ρ₂)).2.2) ∨
      (((G e).comp k₂ (t₂ + ρ₂)).2.2 < (projCurve G k₁ e τe).2 ∧
        (projCurve G k₁ e τe).2 < ((G e).comp k₂ (t₂ - ρ₂)).2.2) := by
    have hc : ContinuousOn (fun s => ((G e).comp k₂ s).2.2) (Icc (t₂ - ρ₂) (t₂ + ρ₂)) :=
      ((G e).contDiff_comp_height k₂).continuous.continuousOn
    have hne : ∀ s ∈ Icc (t₂ - ρ₂) (t₂ + ρ₂), (deriv ((G e).comp k₂) s).2.2 ≠ 0 := by
      intro s hs h0
      have h1 := (HO e τe s (by simpa using hr₀) (by simpa using hr₀)
        (lt_of_le_of_lt (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) hρ₂r)).1
      rw [← comp_eq_familyCurve, ← comp_eq_familyCurve, h0, mul_zero, abs_zero] at h1
      exact absurd h1 (not_lt.2 (abs_nonneg _))
    have hsign : ∀ s ∈ Icc (t₂ - ρ₂) (t₂ + ρ₂),
        ((deriv ((G e).comp k₂) t₂).2.2 < 0 ↔ (deriv ((G e).comp k₂) s).2.2 < 0) := by
      intro s hs
      have h1 := (HO e τe s (by simpa using hr₀) (by simpa using hr₀)
        (lt_of_le_of_lt (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) hρ₂r)).2.2.2.2.1
      rw [← comp_eq_familyCurve] at h1
      exact h1
    have hm : t₂ ∈ Icc (t₂ - ρ₂) (t₂ + ρ₂) := ⟨by linarith, by linarith⟩
    have hl : t₂ - ρ₂ ∈ Icc (t₂ - ρ₂) (t₂ + ρ₂) := ⟨le_rfl, by linarith⟩
    have hr : t₂ + ρ₂ ∈ Icc (t₂ - ρ₂) (t₂ + ρ₂) := ⟨by linarith, le_rfl⟩
    rw [← hzP₂]
    rcases lt_or_gt_of_ne (hne t₂ hm) with hneg | hpos
    · right
      have hanti₂ : StrictAntiOn (fun s => ((G e).comp k₂ s).2.2) (Icc (t₂ - ρ₂) (t₂ + ρ₂)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(G e).deriv_comp_height]
        exact (hsign s (Ioo_subset_Icc_self hs)).1 hneg
      exact ⟨hanti₂ hm hr (by linarith), hanti₂ hl hm (by linarith)⟩
    · left
      have hmono₂ : StrictMonoOn (fun s => ((G e).comp k₂ s).2.2) (Icc (t₂ - ρ₂) (t₂ + ρ₂)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(G e).deriv_comp_height]
        refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne s (Ioo_subset_Icc_self hs)).symm
        exact lt_asymm hpos ((hsign s (Ioo_subset_Icc_self hs)).2 hlt)
      exact ⟨hmono₂ hl hm (by linarith), hmono₂ hm hr (by linarith)⟩
  -- the bound of the heights of the window
  obtain ⟨δ, hδ, hδc', hδ₁, hδ₁', hδ₂, hδ₂'⟩ : ∃ δ > 0, δ ≤ δc ∧
      δ ≤ σ * (projCurve G k₁ e τe).2 - σ * ((G e).comp k₁ (τe - ρ₁)).2.2 ∧
      δ ≤ σ * (projCurve G k₁ e τe).2 - σ * ((G e).comp k₁ (τe + ρ₁)).2.2 ∧
      δ ≤ |((G e).comp k₂ (t₂ - ρ₂)).2.2 - (projCurve G k₁ e τe).2| ∧
      δ ≤ |((G e).comp k₂ (t₂ + ρ₂)).2.2 - (projCurve G k₁ e τe).2| := by
    have g₃ : 0 < |((G e).comp k₂ (t₂ - ρ₂)).2.2 - (projCurve G k₁ e τe).2| := by
      refine abs_pos.2 (sub_ne_zero.2 ?_)
      rcases hend₂ with h1 | h1
      · exact h1.1.ne
      · exact h1.2.ne'
    have g₄ : 0 < |((G e).comp k₂ (t₂ + ρ₂)).2.2 - (projCurve G k₁ e τe).2| := by
      refine abs_pos.2 (sub_ne_zero.2 ?_)
      rcases hend₂ with h1 | h1
      · exact h1.2.ne'
      · exact h1.1.ne
    refine ⟨min δc (min (σ * (projCurve G k₁ e τe).2 - σ * ((G e).comp k₁ (τe - ρ₁)).2.2)
      (min (σ * (projCurve G k₁ e τe).2 - σ * ((G e).comp k₁ (τe + ρ₁)).2.2)
        (min |((G e).comp k₂ (t₂ - ρ₂)).2.2 - (projCurve G k₁ e τe).2|
          |((G e).comp k₂ (t₂ + ρ₂)).2.2 - (projCurve G k₁ e τe).2|))),
      lt_min hδc (lt_min (sub_pos.2 hend₁) (lt_min (sub_pos.2 hend₁') (lt_min g₃ g₄))),
      min_le_left _ _, ?_, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨δ, hδ, fun a' b' ha ha' hb' hb => ?_⟩
  -- the heights of the first branch near the critical point
  have hZin : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, τe), (familyCurve G k₁ p.1 p.2).2.2 ∈ Ioo a' b' :=
    (hG.contDiff_familyCurve k₁).continuous.snd.snd.continuousAt.eventually
      (isOpen_Ioo.mem_nhds ⟨ha', hb'⟩)
  obtain ⟨δz, hδz, HZ⟩ := Metric.eventually_nhds_iff.1 hZin
  -- the crossing
  have htr : det2L (deriv (projCurve G k₁ e) τe) (deriv (projCurve G k₂ e) t₂) ≠ 0 := by
    rw [det2L_apply, det2, h.deriv_eq_zero, zero_mul, sub_zero]
    exact mul_ne_zero h.deriv_fst_ne_zero h.deriv_ne_zero
  obtain ⟨af, bf, -, -, -, Hcr⟩ := exists_crossing isAreaForm_det2L (hG.contDiff_projCurve k₁)
    (hG.contDiff_projCurve k₂) h.proj_eq htr
  obtain ⟨δx, -, hδxle, εx, hεx, Hcr'⟩ := Hcr (min (min δz ρ₁) (min ρ₂ r₀))
    (lt_min (lt_min hδz hρ₁) (lt_min hρ₂ hr₀))
  have hδx₁ : δx ≤ δz := hδxle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδx₂ : δx ≤ ρ₁ := hδxle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδx₃ : δx ≤ ρ₂ := hδxle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδx₄ : δx ≤ r₀ := hδxle.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨τe - ρ₁, τe + ρ₁, t₂ - ρ₂, t₂ + ρ₂, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ?_⟩
  -- the times near the event
  have E1 : ∀ᶠ u in 𝓝 e, |u - e| < min (min r₀ (min ρx₁ ρx₂)) (min (min δc δz) εx) := by
    have := Metric.ball_mem_nhds e (lt_min (lt_min hr₀ (lt_min hρx₁ hρx₂))
      (lt_min (lt_min hδc hδz) hεx))
    filter_upwards [this] with u hu
    rwa [Metric.mem_ball, Real.dist_eq] at hu
  have E2 := Hturn ρ₁ hρ₁ hρ₁δ.le
  have E3 := Hturn (min δz ρ₁) (lt_min hδz hρ₁) ((min_le_right _ _).trans hρ₁δ.le)
  have hcu : ∀ (κ : Fin a ⊕ Fin c) (s : ℝ), Continuous fun u : ℝ => ((G u).comp κ s).2.2 := by
    intro κ s
    have h1 : (fun u : ℝ => ((G u).comp κ s).2.2) = fun u : ℝ => (familyCurve G κ u s).2.2 := by
      funext u
      rw [comp_eq_familyCurve]
    rw [h1]
    exact ((hG.contDiff_familyCurve κ).continuous.comp
      (continuous_id.prodMk continuous_const)).snd.snd
  have hc₀ : σ * (projCurve G k₁ e τe).2 - δ < σ * (if top then a' else b') := by
    rw [hσ]
    cases top
    · simp only [Bool.false_eq_true, if_false]
      linarith
    · simp only [if_true]
      linarith
  have E5a : ∀ᶠ u in 𝓝 e, σ * ((G u).comp k₁ (τe - ρ₁)).2.2 < σ * (if top then a' else b') :=
    ((continuous_const.mul (hcu k₁ (τe - ρ₁))).continuousAt).eventually_lt continuousAt_const
      (show σ * ((G e).comp k₁ (τe - ρ₁)).2.2 < σ * (if top then a' else b') by linarith)
  have E5b : ∀ᶠ u in 𝓝 e, σ * ((G u).comp k₁ (τe + ρ₁)).2.2 < σ * (if top then a' else b') :=
    ((continuous_const.mul (hcu k₁ (τe + ρ₁))).continuousAt).eventually_lt continuousAt_const
      (show σ * ((G e).comp k₁ (τe + ρ₁)).2.2 < σ * (if top then a' else b') by linarith)
  have E5c : ∀ᶠ u in 𝓝 e, (((G u).comp k₂ (t₂ - ρ₂)).2.2 < a' ∧
      b' < ((G u).comp k₂ (t₂ + ρ₂)).2.2) ∨
      (((G u).comp k₂ (t₂ + ρ₂)).2.2 < a' ∧ b' < ((G u).comp k₂ (t₂ - ρ₂)).2.2) := by
    rcases hend₂ with h1 | h1
    · rw [abs_of_neg (sub_neg.2 h1.1)] at hδ₂
      rw [abs_of_pos (sub_pos.2 h1.2)] at hδ₂'
      have e1 := ((hcu k₂ (t₂ - ρ₂)).continuousAt).eventually_lt
        (continuousAt_const (y := a')) (show ((G e).comp k₂ (t₂ - ρ₂)).2.2 < a' by linarith)
      have e2 := (continuousAt_const (y := b')).eventually_lt
        ((hcu k₂ (t₂ + ρ₂)).continuousAt) (show b' < ((G e).comp k₂ (t₂ + ρ₂)).2.2 by linarith)
      filter_upwards [e1, e2] with u hu1 hu2
      exact Or.inl ⟨hu1, hu2⟩
    · rw [abs_of_pos (sub_pos.2 h1.2)] at hδ₂
      rw [abs_of_neg (sub_neg.2 h1.1)] at hδ₂'
      have e1 := ((hcu k₂ (t₂ + ρ₂)).continuousAt).eventually_lt
        (continuousAt_const (y := a')) (show ((G e).comp k₂ (t₂ + ρ₂)).2.2 < a' by linarith)
      have e2 := (continuousAt_const (y := b')).eventually_lt
        ((hcu k₂ (t₂ - ρ₂)).continuousAt) (show b' < ((G e).comp k₂ (t₂ - ρ₂)).2.2 by linarith)
      filter_upwards [e1, e2] with u hu1 hu2
      exact Or.inr ⟨hu1, hu2⟩
  filter_upwards [E1, E2, E3, E5a, E5b, E5c] with u hu hE2 hE3 he1 he2 he3
  obtain ⟨τ, hτ, hτ0, hτ2, -, -, hbef', haft'⟩ := hE2
  obtain ⟨τ', hτ', hτ'0, -⟩ := hE3
  have hu_r : |u - e| < r₀ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu_x₁ : |u - e| < ρx₁ :=
    hu.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hu_x₂ : |u - e| < ρx₂ :=
    hu.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hu_c : |u - e| < δc :=
    hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu_z : |u - e| < δz :=
    hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hu_ε : |u - e| < εx := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hA1, hB1, hcross, -⟩ := Hcr' u hu_ε
  -- the critical point lies in the small window
  have hττ' : τ' = τ := by
    have hbig : τ' ∈ Ioo (τe - ρ₁) (τe + ρ₁) :=
      ⟨by linarith [hτ'.1, min_le_right δz ρ₁], by linarith [hτ'.2, min_le_right δz ρ₁]⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hτ'0 (ne_of_gt (hbef' τ' ⟨hbig.1.le, hlt⟩))
    · exact absurd hτ'0 (ne_of_lt (haft' τ' ⟨hgt, hbig.2.le⟩))
  subst hττ'
  have hτz : |τ' - τe| < δz :=
    abs_lt.2 ⟨by linarith [hτ'.1, min_le_left δz ρ₁], by linarith [hτ'.2, min_le_left δz ρ₁]⟩
  have hτr : |τ' - τe| < r₀ :=
    (abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ : |τ' - τe| < ρ₁).trans hρ₁r
  have hAr : |af u - τe| < r₀ := hA1.trans_le hδx₄
  have hBr : |bf u - t₂| < r₀ := hB1.trans_le hδx₄
  have hdist : ∀ {s s₀ ρ : ℝ}, |u - e| < ρ → |s - s₀| < ρ →
      dist ((u, s) : ℝ × ℝ) (e, s₀) < ρ := by
    intro s s₀ ρ h1 h2
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt h1 h2
  have hcrit : (deriv ((G u).comp k₁) τ').2.2 = 0 := by
    have := hτ0
    rw [(deriv_const_mul_comp_height (G u) k₁ σ τ').1] at this
    exact (mul_eq_zero.1 this).resolve_left hσ0
  have hOA := HO u (af u) (bf u) hu_r hAr hBr
  have hOτ := HO u τ' (bf u) hu_r hτr hBr
  refine ⟨τ', af u, bf u, ?_, ?_, ?_, ?_, ?_⟩
  · exact
    { mem_turn := hτ
      mem_cross₁ := by
        have := abs_lt.1 (hA1.trans_le hδx₂)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      mem_cross₂ := by
        have := abs_lt.1 (hB1.trans_le hδx₃)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      subset₁ := fun t ht => mem_familyDomain_of_mem_Ioo hwin₁ ht
      subset₂ := fun t ht => mem_familyDomain_of_mem_Ioo hwin₂ ht
      cover := by
        intro j hj hx hz
        refine Hcov (y := (u, j.1.2.2)) (hdist (hu_c.trans_le le_rfl) ?_) j hj hx rfl
        exact abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
      fst_mem₁ := by
        intro t ht
        rw [comp_eq_familyCurve]
        exact HX₁ (y := (u, t)) (hdist hu_x₁
          (lt_of_le_of_lt (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hρ₁x))
      fst_mem₂ := by
        intro t ht
        rw [comp_eq_familyCurve]
        exact HX₂ (y := (u, t)) (hdist hu_x₂
          (lt_of_le_of_lt (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hρ₂x))
      deriv_eq_zero := hcrit
      deriv2 := by
        have := hτ2
        rw [(deriv_const_mul_comp_height (G u) k₁ σ τ').2, hσ] at this
        cases top
        · simpa using this
        · simpa using this
      deriv_before := by
        intro t ht
        have := hbef' t ht
        rw [(deriv_const_mul_comp_height (G u) k₁ σ t).1, hσ] at this
        cases top
        · simpa using this
        · simpa using this
      deriv_after := by
        intro t ht
        have := haft' t ht
        rw [(deriv_const_mul_comp_height (G u) k₁ σ t).1, hσ] at this
        cases top
        · simpa using this
        · simpa using this
      flat := by
        intro t ht t' ht'
        rw [comp_eq_familyCurve, comp_eq_familyCurve]
        exact (HO u t t' hu_r
          (lt_of_le_of_lt (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hρ₁r)
          (lt_of_le_of_lt (abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩) hρ₂r)).1
      ends₁ := by
        rw [hσ] at he1 he2
        cases top
        · simp only [Bool.false_eq_true, if_false] at he1 he2 ⊢
          exact ⟨by linarith, by linarith⟩
        · simp only [if_true] at he1 he2 ⊢
          exact ⟨by linarith, by linarith⟩
      ends₂ := he3
      turn_mem := by
        rw [comp_eq_familyCurve]
        exact HZ (y := (u, τ')) (hdist hu_z hτz)
      proj_eq := by
        rw [comp_eq_familyCurve, comp_eq_familyCurve]
        exact hcross
      cross_mem := by
        rw [comp_eq_familyCurve]
        exact HZ (y := (u, af u)) (hdist hu_z (hA1.trans_le hδx₁))
      depth_ne := by
        rw [comp_eq_familyCurve, comp_eq_familyCurve]
        exact hOA.2.1 }
  · intro hue hAτ
    refine hue (hOA.2.2.2.2.2 hcross ?_)
    rw [hAτ, ← comp_eq_familyCurve]
    exact hcrit
  · rw [comp_eq_familyCurve, comp_eq_familyCurve]
    exact hOA.2.2.1
  · rw [deriv_projCurve, comp_eq_familyCurve]
    exact hOτ.2.2.2.1
  · rw [deriv_projCurve, comp_eq_familyCurve]
    exact hOτ.2.2.2.2.1

/-! ### The words of the event -/

/-- At the time of the event the levels of a window of the event other than the level of the
event are regular. -/
theorem IsCrossCritEvent.exists_isLevelWord_of_isCrossTurnWindow
    (h : IsCrossCritEvent G e k₁ t₁ k₂ t₂) {x₀ x₁ a' b' : ℝ} {top : Bool}
    {p₁ q₁ τ A p₂ q₂ B : ℝ} (hm₁ : t₁ ∈ Ioo p₁ q₁) (hm₂ : t₂ ∈ Ioo p₂ q₂)
    (hw : (G e).IsCrossTurnWindow x₀ x₁ a' b' top k₁ p₁ q₁ τ A k₂ p₂ q₂ B) {z : ℝ}
    (hz : z ∈ Icc a' b') (hne : z ≠ (projCurve G k₁ e t₁).2) :
    ∃ l, (G e).IsLevelWord x₀ x₁ z l := by
  have hτ : τ = t₁ := by
    by_contra hne'
    refine hw.deriv_height_ne_zero₁ (Ioo_subset_Icc_self hm₁) (Ne.symm hne') ?_
    rw [← snd_deriv_projCurve]
    exact h.deriv_eq_zero
  have hA : t₁ = A :=
    (hw.eq_of_proj_eq (Ioo_subset_Icc_self hm₁) (Ioo_subset_Icc_self hm₂) (by
      rw [comp_eq_familyCurve, comp_eq_familyCurve]
      exact h.proj_eq)).1
  have hzP : ((G e).comp k₁ t₁).2.2 = (projCurve G k₁ e t₁).2 := by
    rw [comp_eq_familyCurve]
    rfl
  exact hw.exists_isLevelWord hz (by rw [hτ, hzP]; exact hne) (by rw [← hA, hzP]; exact hne)

/-- **A double point passing a maximum of the height.**  At the time `e` let the points of
parameters `t₁`, `t₂` on the components `k₁`, `k₂` form a double point of the diagram at a
nondegenerate maximum of the height on the first branch.  Let `p` say that the branch of the
maximum is in front, `s` that it runs from left to right, and `t` that the other branch is
directed downwards.  Then near the time `e` every small window round the point reads the
crossing of kind `(p, !s, t)` on the left leg and then the cap with the strand on its left, or
the crossing of kind `(!p, t, s)` on the right leg and then the cap with the strand on its
right. -/
theorem IsCrossCritEvent.isWordPairAt_cap (hG : IsSmoothFamily G)
    (h : IsCrossCritEvent G e k₁ t₁ k₂ t₂)
    (htop : (iteratedDeriv 2 (projCurve G k₁ e) t₁).2 < 0) {p s t : Bool}
    (hp : p = true ↔ (familyCurve G k₁ e t₁).2.1 < (familyCurve G k₂ e t₂).2.1)
    (hs : s = true ↔ 0 < (deriv (projCurve G k₁ e) t₁).1)
    (ht : t = true ↔ (deriv (projCurve G k₂ e) t₂).2 < 0) :
    IsWordPairAt G e (projCurve G k₁ e t₁) [⟨[], .box (p, !s, t), [s]⟩, ⟨[t], .cap s, []⟩]
      [⟨[!s], .box (!p, t, s), []⟩, ⟨[], .cap s, [t]⟩] := by
  obtain ⟨ε, hε, H⟩ := h.exists_isCrossTurnWindow hG (top := true) (by simpa using htop)
  refine ⟨ε, hε, fun x₀ x₁ hx₀ hx₀' hx₁' hx₁ => ?_⟩
  obtain ⟨δ, hδ, H'⟩ := H x₀ x₁ hx₀ hx₀' hx₁' hx₁
  refine ⟨δ, hδ, fun a' b' ha ha' hb' hb => ?_⟩
  obtain ⟨p₁, q₁, p₂, q₂, hm₁, hm₂, hev⟩ := H' a' b' ha ha' hb' hb
  constructor
  · obtain ⟨τ, A, B, hw, -⟩ := hev.self_of_nhds
    exact fun z hz hne => h.exists_isLevelWord_of_isCrossTurnWindow hm₁ hm₂ hw hz hne
  · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hue _
    obtain ⟨τ, A, B, hw, hne, hp', hs', ht'⟩ := hu
    exact hw.isWordIn_cap (hne hue) (hp.trans hp') (hs.trans hs') (ht.trans ht')

/-- **A double point passing a minimum of the height.**  At the time `e` let the points of
parameters `t₁`, `t₂` on the components `k₁`, `k₂` form a double point of the diagram at a
nondegenerate minimum of the height on the first branch.  Let `p` say that the other branch is
in front, `s` that the branch of the minimum runs from left to right, and `t` that the other
branch is directed downwards.  Then near the time `e` every small window round the point reads
the cup with the strand on its left and then the crossing of kind `(p, t, s)` on the left leg,
or the cup with the strand on its right and then the crossing of kind `(!p, !s, t)` on the
right leg. -/
theorem IsCrossCritEvent.isWordPairAt_cup (hG : IsSmoothFamily G)
    (h : IsCrossCritEvent G e k₁ t₁ k₂ t₂)
    (hbot : 0 < (iteratedDeriv 2 (projCurve G k₁ e) t₁).2) {p s t : Bool}
    (hp : p = true ↔ (familyCurve G k₂ e t₂).2.1 < (familyCurve G k₁ e t₁).2.1)
    (hs : s = true ↔ 0 < (deriv (projCurve G k₁ e) t₁).1)
    (ht : t = true ↔ (deriv (projCurve G k₂ e) t₂).2 < 0) :
    IsWordPairAt G e (projCurve G k₁ e t₁) [⟨[t], .cup s, []⟩, ⟨[], .box (p, t, s), [!s]⟩]
      [⟨[], .cup s, [t]⟩, ⟨[s], .box (!p, !s, t), []⟩] := by
  obtain ⟨ε, hε, H⟩ := h.exists_isCrossTurnWindow hG (top := false) (by simpa using hbot)
  refine ⟨ε, hε, fun x₀ x₁ hx₀ hx₀' hx₁' hx₁ => ?_⟩
  obtain ⟨δ, hδ, H'⟩ := H x₀ x₁ hx₀ hx₀' hx₁' hx₁
  refine ⟨δ, hδ, fun a' b' ha ha' hb' hb => ?_⟩
  obtain ⟨p₁, q₁, p₂, q₂, hm₁, hm₂, hev⟩ := H' a' b' ha ha' hb' hb
  constructor
  · obtain ⟨τ, A, B, hw, -⟩ := hev.self_of_nhds
    exact fun z hz hne => h.exists_isLevelWord_of_isCrossTurnWindow hm₁ hm₂ hw hz hne
  · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hue _
    obtain ⟨τ, A, B, hw, hne, hp', hs', ht'⟩ := hu
    have hp'' : p = true ↔ ((G u).comp k₂ B).2.1 < ((G u).comp k₁ A).2.1 :=
      hp.trans ⟨fun h1 => lt_of_le_of_ne (not_lt.1 fun h2 => lt_asymm h1 (hp'.2 h2))
        hw.depth_ne.symm, fun h1 => lt_of_le_of_ne (not_lt.1 fun h2 => lt_asymm h1 (hp'.1 h2))
        h.depth_ne.symm⟩
    exact hw.isWordIn_cup (hne hue) hp'' (hs.trans hs') (ht.trans ht')

/-- **A double point passing a critical point of the height.**  At the time `e` let the points
of parameters `t₁`, `t₂` on the components `k₁`, `k₂` form a double point of the diagram at a
nondegenerate critical point of the height on the first branch.  Then there are a depth `p` and
directions `s`, `t` such that near the time `e` every small window round the point reads one of
the two words of a crossing sliding over a cap (at a maximum), or one of the two words of a
crossing sliding under a cup (at a minimum). -/
theorem IsCrossCritEvent.exists_isWordPairAt (hG : IsSmoothFamily G)
    (h : IsCrossCritEvent G e k₁ t₁ k₂ t₂) :
    ∃ p s t : Bool,
      IsWordPairAt G e (projCurve G k₁ e t₁)
        [⟨[], .box (p, !s, t), [s]⟩, ⟨[t], .cap s, []⟩]
        [⟨[!s], .box (!p, t, s), []⟩, ⟨[], .cap s, [t]⟩] ∨
      IsWordPairAt G e (projCurve G k₁ e t₁)
        [⟨[t], .cup s, []⟩, ⟨[], .box (p, t, s), [!s]⟩]
        [⟨[], .cup s, [t]⟩, ⟨[s], .box (!p, !s, t), []⟩] := by
  rcases lt_or_gt_of_ne h.deriv2_ne_zero with h2 | h2
  · exact ⟨decide ((familyCurve G k₁ e t₁).2.1 < (familyCurve G k₂ e t₂).2.1),
      decide (0 < (deriv (projCurve G k₁ e) t₁).1), decide ((deriv (projCurve G k₂ e) t₂).2 < 0),
      Or.inl (h.isWordPairAt_cap hG h2 decide_eq_true_iff decide_eq_true_iff
        decide_eq_true_iff)⟩
  · exact ⟨decide ((familyCurve G k₂ e t₂).2.1 < (familyCurve G k₁ e t₁).2.1),
      decide (0 < (deriv (projCurve G k₁ e) t₁).1), decide ((deriv (projCurve G k₂ e) t₂).2 < 0),
      Or.inr (h.isWordPairAt_cup hG h2 decide_eq_true_iff decide_eq_true_iff
        decide_eq_true_iff)⟩

end TangleB
