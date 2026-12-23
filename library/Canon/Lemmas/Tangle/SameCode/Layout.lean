/-
The closed plane diagram of a tangle is a layout of the frame of its double points.
-/
import Canon.Lemmas.Tangle.SameCode.Drawing

/-!
# The layout of a tangle

A list of double points, with the branch in front, the sign and the two places of each, fits a
tangle when these are the double points of its plane diagram.  The closed diagram of the tangle is
then a layout of the frame of these places, in which the closing curves are held.

## Main definitions and results

* `TangleB.HasDoublePoints`: the list fits the tangle.
* `TangleB.IsDrawn.isLayoutOff`: the closed diagram is a layout.
-/

open Set Filter Topology Diagram Diagram.Layout
open scoped ContDiff

noncomputable section

namespace TangleB

variable {k l : ℕ} {Γ : Type} {S R : TangleB k l} {δ η : ℝ} {upper lower : Γ → Place k l}
  {positive : Γ → Bool} {c : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
  {p : Fin (k + l) → ℝ → EuclideanSpace ℝ (Fin 2)} {z : Fin (k + l) → ℝ → ℝ}

/-- The double points of the plane diagram of the tangle are given by the list: the place `upper c`
is in front of the place `lower c`, with the sign `positive c`, and there are no others. -/
structure HasDoublePoints (S : TangleB k l) (upper lower : Γ → Place k l) (positive : Γ → Bool) :
    Prop where
  /-- The two branches meet in the plane. -/
  meet : ∀ c, proj (S.curve (upper c).1 (upper c).2) = proj (S.curve (lower c).1 (lower c).2)
  /-- The upper branch is in front. -/
  front : ∀ c, (S.curve (upper c).1 (upper c).2).2.1 < (S.curve (lower c).1 (lower c).2).2.1
  /-- The branches are transversal, with the given sign. -/
  sign : ∀ c, det2 (proj (deriv (S.curve (upper c).1) (upper c).2))
      (proj (deriv (S.curve (lower c).1) (lower c).2)) ≠ 0 ∧
    (positive c = true ↔ 0 < det2 (proj (deriv (S.curve (upper c).1) (upper c).2))
      (proj (deriv (S.curve (lower c).1) (lower c).2)))
  /-- The projection is immersed. -/
  immersed : ∀ x, ∀ t ∈ familyDomain x, proj (deriv (S.curve x) t) ≠ 0
  /-- There are no other double points. -/
  complete : ∀ u v : Place k l, u.2 ∈ familyDomain u.1 → v.2 ∈ familyDomain v.1 →
    proj (S.curve u.1 u.2) = proj (S.curve v.1 v.2) → SamePlace u v ∨
      ∃ c, SamePlace u (upper c) ∧ SamePlace v (lower c) ∨
        SamePlace u (lower c) ∧ SamePlace v (upper c)

/-- Points of the tangle have one picture when they have one projection. -/
theorem picture_eq_iff {x y : Fin k ⊕ Fin l} {s t : ℝ} :
    S.picture x s = S.picture y t ↔ proj (S.curve x s) = proj (S.curve y t) := by
  refine ⟨fun h => Prod.ext ?_ ?_, fun h => ?_⟩
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  · exact congrArg (fun q : ℝ × ℝ => !₂[q.1, q.2]) h

/-- The velocity of the picture is the projection of the velocity. -/
theorem deriv_picture (S : TangleB k l) (x : Fin k ⊕ Fin l) (t : ℝ) :
    deriv (S.picture x) t = !₂[(deriv (S.curve x) t).1, (deriv (S.curve x) t).2.2] := by
  have hc := (S.contDiff_curve x).differentiable (by simp) t
  ext i
  rw [deriv_euclidean_apply ((S.contDiff_picture x).differentiable (by simp) t)]
  fin_cases i
  · exact (Curve.deriv_fst hc).symm
  · exact (Curve.deriv_snd_snd hc).symm

namespace IsDrawn

/-- The velocity of the closed projection. -/
theorem deriv_eq (hp : R.IsDrawn δ c p z) {x : Fin k ⊕ Fin l} {t : ℝ} (ht : t ∈ body (δ / 2) x) :
    deriv (R.picture x) t = (2 * Real.pi) • deriv (p (circleOf x)) (2 * Real.pi * t) := by
  have hmul : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h1 :=
    ((((hp.contDiff_proj (circleOf x)).differentiable (by simp) _).hasDerivAt).scomp t hmul).deriv
  rw [← h1]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [(isOpen_body (δ / 2) x).mem_nhds ht] with s hs using (hp.eq_body x s hs).1.symm

/-- Near a held point the closed projection is the closing curve. -/
theorem eventually_held (hp : R.IsDrawn δ c p z) (hδ : 0 < δ) {x : CirclePoint (k + l)} {i : Fin k}
    {t : ℝ} (ht : t ∈ Icc (1 - δ) (1 + δ)) (hc : x.1 = circleOf (Sum.inl i)) {n : ℤ}
    (hn : x.2 - 2 * Real.pi * t = n * (2 * Real.pi)) :
    ∀ᶠ u in 𝓝 x.2, p x.1 u = c i (u / (2 * Real.pi) - n) ∧ z x.1 u = 0 := by
  have hpi := Real.two_pi_pos
  have e : x.2 / (2 * Real.pi) - n = t := by
    field_simp
    linarith
  have hcont : Tendsto (fun u : ℝ => u / (2 * Real.pi) - n) (𝓝 x.2) (𝓝 t) :=
    (by fun_prop : Continuous fun u : ℝ => u / (2 * Real.pi) - n).tendsto' _ _ e
  filter_upwards [hcont.eventually (isOpen_Ioo.mem_nhds (⟨by linarith [ht.1], by linarith [ht.2]⟩ :
    t ∈ Ioo (1 - 2 * δ) (1 + 2 * δ)))] with u hu
  have hu' := hp.eq_closing i _ hu
  have e' : 2 * Real.pi * (u / (2 * Real.pi) - n) = u - n * (2 * Real.pi) := by field_simp
  rw [e', (hp.periodic_proj _).sub_int_mul_eq, (hp.periodic_height _).sub_int_mul_eq] at hu'
  rw [hc]
  exact hu'

variable [Finite Γ]

/-- A point that is not held is a point of the tangle off the end pieces. -/
theorem _root_.TangleB.AreMarks.exists_body_of_notMem (hm : AreMarks upper lower δ)
    {x : CirclePoint (k + l)} (hx : x ∉ (hm.frame positive).held (hm.ghosts positive)) :
    ∃ u : Place k l, u.2 ∈ body δ u.1 ∧ SamePoint x (circlePoint u) := by
  have h0 := hm.pos
  rw [hm.mem_held_iff] at hx
  push Not at hx
  obtain ⟨⟨y | y, t⟩, ht, hxu⟩ := exists_circlePoint δ x
  · refine ⟨(Sum.inl y, t), ⟨lt_of_le_of_ne ht.1 ?_,
      not_le.1 fun h => hx y t ⟨h, by linarith [ht.2]⟩ hxu⟩, hxu⟩
    rintro rfl
    refine hx y (1 + δ) ⟨by linarith, le_rfl⟩
      (hxu.trans (samePoint_circlePoint_iff.2 ⟨rfl, -1, ?_⟩))
    push_cast
    ring
  · exact ⟨(Sum.inr y, t), mem_univ _, hxu⟩

/-- A prohibited point is a point of the tangle, at most a part of an end piece away from the
rest. -/
theorem _root_.TangleB.AreMarks.exists_body_of_prohibited (hm : AreMarks upper lower δ)
    {T : Finset (hm.frame positive).Arc} (hT : ∀ e ∈ T, e ∉ hm.ghosts positive) (hη : 0 ≤ η)
    (hη' : η < Real.pi * δ) {x : CirclePoint (k + l)}
    (hx : ({ hm.frame positive with tree := T } : Frame (k + l)).Prohibited η x) :
    ∃ u : Place k l, u.2 ∈ body (δ / 2) u.1 ∧ SamePoint x (circlePoint u) := by
  have h0 := hm.pos
  have hpi := Real.two_pi_pos
  -- a point close to a mark
  have hnear : ∀ (m : LayoutMark upper lower) (r : ℝ), |r| ≤ η →
      SamePoint x ((circlePoint (markPlace upper lower δ m)).1,
        (circlePoint (markPlace upper lower δ m)).2 + r) →
      ∃ u : Place k l, u.2 ∈ body (δ / 2) u.1 ∧ SamePoint x (circlePoint u) := by
    intro m r hr hs
    refine ⟨((markPlace upper lower δ m).1, (markPlace upper lower δ m).2 + r / (2 * Real.pi)),
      ?_, ?_⟩
    · have hmem := fun i => hm.markPlace_mem m (i := i)
      generalize markPlace upper lower δ m = u at hmem
      obtain ⟨y | y, t⟩ := u
      · have h1 := hmem y rfl
        have h2 : |r / (2 * Real.pi)| < δ / 2 := by
          rw [abs_div, abs_of_pos hpi, div_lt_iff₀ hpi]
          linarith
        obtain ⟨h3, h4⟩ := abs_lt.1 h2
        exact ⟨by simp only; linarith [h1.1], by simp only; linarith [h1.2]⟩
      · exact mem_univ _
    · have e : circlePoint ((markPlace upper lower δ m).1, (markPlace upper lower δ m).2 +
          r / (2 * Real.pi)) = ((circlePoint (markPlace upper lower δ m)).1,
            (circlePoint (markPlace upper lower δ m)).2 + r) := by
        refine Prod.ext rfl ?_
        show 2 * Real.pi * (_ + r / (2 * Real.pi)) = 2 * Real.pi * _ + r
        rw [mul_add, mul_div_cancel₀ r hpi.ne']
      rwa [e]
  have hnode : (hm.frame positive).IsNode x → ∃ u : Place k l, u.2 ∈ body (δ / 2) u.1 ∧
      SamePoint x (circlePoint u) := fun ⟨m, h⟩ => hnear m 0 (by simpa using hη) (by
        rw [add_zero]
        exact h)
  rcases hx with ⟨e, h | h⟩ | ⟨e, he, h⟩
  · obtain ⟨hc, n, hn⟩ := h
    refine hnear e (x.2 + n * (2 * Real.pi) - (hm.frame positive).start e) ?_ ⟨hc, -n, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [hn.1, hn.2]
    · show x.2 - ((hm.frame positive).start e + _) = _
      push_cast
      ring
  · obtain ⟨hc, n, hn⟩ := h
    obtain ⟨m, hmc, n', hn'⟩ := Frame.isNode_endPoint_true (F := hm.frame positive) e
    refine hnear m (x.2 + n * (2 * Real.pi) - (hm.frame positive).stop e)
      ?_ ⟨hc.trans hmc, -n + n', ?_⟩
    · rw [abs_le]
      constructor <;> linarith [hn.1, hn.2]
    · have hn' :
          (hm.frame positive).stop e - (hm.frame positive).start m = n' * (2 * Real.pi) := hn'
      show x.2 - ((hm.frame positive).start m + _) = _
      push_cast
      linarith
  · rcases Frame.onStretch_cases (F := hm.frame positive) h with h | ⟨v, h⟩
    · obtain ⟨u, hu, hxu⟩ := hm.exists_body_of_notMem (h.notMem_held (hT e he))
      exact ⟨u, body_mono (by linarith) _ hu, hxu⟩
    · exact hnode ((Frame.isNode_endPoint (F := hm.frame positive) e v).congr h)

/-- **The closed diagram of a tangle is a layout** of the frame of its double points. -/
theorem isLayoutOff (hS : S.HasMargin δ) (hR : R.HasMargin δ) (hw : R.width = S.width)
    (hH : R.height = S.height) (hc : S.IsClosing δ c) (hp : R.IsDrawn δ c p z)
    (hm : AreMarks upper lower δ) (hd : R.HasDoublePoints upper lower positive)
    {T : Finset (hm.frame positive).Arc} (hT : ∀ e ∈ T, e ∉ hm.ghosts positive)
    (hη : ({ hm.frame positive with tree := T } : Frame (k + l)).IsMargin η)
      (hη' : η < Real.pi * δ) :
    IsLayoutOff { hm.frame positive with tree := T } (hm.ghosts positive) (S.boxOutside δ) η
      (fun _ => 0) p z := by
  have h0 := hm.pos
  have hpi := Real.two_pi_pos
  have hO : ∀ r, R.boxOutside r = S.boxOutside r := fun r => by rw [boxOutside, boxOutside, hw, hH]
  -- the values at points of the tangle
  have hval : ∀ {x : CirclePoint (k + l)} {u : Place k l}, u.2 ∈ body (δ / 2) u.1 →
      SamePoint x (circlePoint u) → p x.1 x.2 = R.picture u.1 u.2 ∧
        z x.1 x.2 = R.picHeight u.1 u.2 := by
    intro x u hu hxu
    rw [hxu.apply_eq hp.periodic_proj, hxu.apply_eq hp.periodic_height]
    exact hp.eq_body u.1 u.2 hu
  have hder : ∀ {x : CirclePoint (k + l)} {u : Place k l}, u.2 ∈ body (δ / 2) u.1 →
      SamePoint x (circlePoint u) →
        deriv (R.picture u.1) u.2 = (2 * Real.pi) • deriv (p x.1) x.2 := by
    intro x u hu hxu
    rw [hxu.apply_eq (f := fun n => deriv (p n)) fun n => periodic_deriv (hp.periodic_proj n)]
    exact hp.deriv_eq hu
  have himm : ∀ {x : CirclePoint (k + l)} {u : Place k l}, u.2 ∈ body (δ / 2) u.1 →
      SamePoint x (circlePoint u) → deriv (p x.1) x.2 ≠ 0 := by
    intro x u hu hxu h
    have h1 := hder hu hxu
    rw [h, smul_zero, deriv_picture] at h1
    refine hd.immersed u.1 u.2 (body_subset_familyDomain (by linarith) _ hu) (Prod.ext ?_ ?_)
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  -- the double points
  have hdouble : ∀ {x y : CirclePoint (k + l)} {u : Place k l}, u.2 ∈ body (δ / 2) u.1 →
      SamePoint x (circlePoint u) → p x.1 x.2 = p y.1 y.2 →
        SamePoint x y ∨ (hm.frame positive).IsPair x y := by
    intro x y u hu hxu he
    obtain ⟨v, hv, hyv⟩ := exists_circlePoint (k := k) (l := l) (δ / 2) y
    by_cases hvb : v.2 ∈ body (δ / 2) v.1
    · rw [(hval hu hxu).1, (hval hvb hyv).1, picture_eq_iff] at he
      rcases hd.complete u v (body_subset_familyDomain (by linarith) _ hu)
        (body_subset_familyDomain (by linarith) _ hvb) he with h | ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl ((hxu.trans h.samePoint).trans hyv.symm)
      · exact Or.inr ⟨a, Or.inl ⟨hxu.trans h1.samePoint, hyv.trans h2.samePoint⟩⟩
      · exact Or.inr ⟨a, Or.inr ⟨hxu.trans h1.samePoint, hyv.trans h2.samePoint⟩⟩
    · exfalso
      have hout : p y.1 y.2 ∈ S.boxOutside (δ / 2) := by
        obtain ⟨i | j, t⟩ := v
        · rw [hyv.apply_eq hp.periodic_proj]
          rcases hv.1.eq_or_lt with h | h
          · have h' : δ / 2 = t := h
            have := (hp.eq_closing i (1 + δ / 2) ⟨by linarith, by linarith⟩).1
            rw [mul_add, mul_one, add_comm, hp.periodic_proj, h'] at this
            show p (circleOf (Sum.inl i)) (2 * Real.pi * t) ∈ _
            rw [this, ← h']
            exact hc.mem i _ ⟨by linarith, le_rfl⟩
          · have h1 : 1 - δ / 2 ≤ t := not_lt.1 fun h' => hvb ⟨h, h'⟩
            have h2 : t < δ / 2 + 1 := hv.2
            show p (circleOf (Sum.inl i)) (2 * Real.pi * t) ∈ _
            rw [(hp.eq_closing i t ⟨by linarith, by linarith⟩).1]
            exact hc.mem i t ⟨h1, by linarith⟩
        · exact absurd (mem_univ _) hvb
      rw [← he, (hval hu hxu).1, ← hO] at hout
      exact hR.picture_notMem (by linarith) (by linarith) hu hout
  have hnode : ∀ {e : (hm.frame positive).Arc} {x y : CirclePoint (k + l)},
      (hm.frame positive).InArc e x → e ∉ hm.ghosts positive → p x.1 x.2 = p y.1 y.2 →
        SamePoint x y := by
    intro e x y hx he hxy
    obtain ⟨u, hu, hxu⟩ := hm.exists_body_of_notMem (hx.notMem_held he)
    exact (hdouble (body_mono (by linarith) _ hu) hxu hxy).resolve_right fun h =>
      h.isNode.not_inArc e hx
  have hbranch : ∀ a : Γ ⊕ Γ,
      (Sum.elim upper lower a).2 ∈ body (δ / 2) (Sum.elim upper lower a).1 := by
    intro a
    have hmid := hm.mid a
    generalize Sum.elim upper lower a = u at hmid
    obtain ⟨i | j, t⟩ := u
    · exact body_mono (by linarith) (Sum.inl i) (hmid i rfl)
    · exact mem_univ _
  have hupper : ∀ a : Γ, p (circlePoint (upper a)).1 (circlePoint (upper a)).2 =
      R.picture (upper a).1 (upper a).2 ∧ z (circlePoint (upper a)).1 (circlePoint (upper a)).2 =
        R.picHeight (upper a).1 (upper a).2 := fun a => hval (hbranch (Sum.inl a))
          (SamePoint.refl _)
  have hlower : ∀ a : Γ, p (circlePoint (lower a)).1 (circlePoint (lower a)).2 =
      R.picture (lower a).1 (lower a).2 ∧ z (circlePoint (lower a)).1 (circlePoint (lower a)).2 =
        R.picHeight (lower a).1 (lower a).2 := fun a => hval (hbranch (Sum.inr a))
          (SamePoint.refl _)
  have hsign : ∀ a : Γ, planeDet (deriv (p (circlePoint (upper a)).1) (circlePoint (upper a)).2)
      (deriv (p (circlePoint (lower a)).1) (circlePoint (lower a)).2) ≠ 0 ∧ (positive a = true ↔
        0 < planeDet (deriv (p (circlePoint (upper a)).1) (circlePoint (upper a)).2)
          (deriv (p (circlePoint (lower a)).1) (circlePoint (lower a)).2)) := by
    intro a
    have h1 : deriv (R.picture (upper a).1) (upper a).2 =
        (2 * Real.pi) • deriv (p (circlePoint (upper a)).1) (circlePoint (upper a)).2 :=
      hder (hbranch (Sum.inl a)) (SamePoint.refl _)
    have h2 : deriv (R.picture (lower a).1) (lower a).2 =
        (2 * Real.pi) • deriv (p (circlePoint (lower a)).1) (circlePoint (lower a)).2 :=
      hder (hbranch (Sum.inr a)) (SamePoint.refl _)
    have h3 := hd.sign a
    have e : det2 (proj (deriv (R.curve (upper a).1) (upper a).2))
        (proj (deriv (R.curve (lower a).1) (lower a).2)) = (2 * Real.pi) * (2 * Real.pi) *
          planeDet (deriv (p (circlePoint (upper a)).1) (circlePoint (upper a)).2)
            (deriv (p (circlePoint (lower a)).1) (circlePoint (lower a)).2) := by
      have e1 : det2 (proj (deriv (R.curve (upper a).1) (upper a).2))
          (proj (deriv (R.curve (lower a).1) (lower a).2)) =
            planeDet (deriv (R.picture (upper a).1) (upper a).2)
              (deriv (R.picture (lower a).1) (lower a).2) := by
        rw [deriv_picture, deriv_picture]
        rfl
      rw [e1, h1, h2]
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e, mul_ne_zero_iff, mul_pos_iff_of_pos_left (by positivity)] at h3
    exact ⟨h3.1.2, h3.2⟩
  exact
    { margin := hη
      contDiff := hp.contDiff_proj
      periodic := hp.periodic_proj
      meet := fun a => (hupper a).1.trans ((picture_eq_iff.2 (hd.meet a)).trans (hlower a).1.symm)
      sign := hsign
      immersed := fun x hx => by
        obtain ⟨u, hu, hxu⟩ := hm.exists_body_of_prohibited hT hη.1.le hη' hx
        exact himm hu hxu
      unique := fun x y hx he => by
        obtain ⟨u, hu, hxu⟩ := hm.exists_body_of_prohibited hT hη.1.le hη' hx
        exact hdouble hu hxu he
      contDiff_height := hp.contDiff_height
      periodic_height := hp.periodic_height
      over_higher := fun a => by
        have h := neg_lt_neg (hd.front a)
        exact (hlower a).2.trans_lt (h.trans_eq (hupper a).2.symm)
      immersed_off := fun x hx => by
        obtain ⟨u, hu, hxu⟩ := hm.exists_body_of_notMem hx
        exact himm (body_mono (by linarith) _ hu) hxu
      embedded := fun e he x y hx _ hxy => hnode hx he hxy
      stacked := fun e he e' _ x y _ _ hx hy hxy hee =>
        absurd ((hx.congr (hnode hx he hxy).symm).unique hy) hee
      mem_iff := fun x => by
        refine ⟨fun hx => ?_, fun hx => ?_⟩
        · by_contra hn
          obtain ⟨u, hu, hxu⟩ := hm.exists_body_of_notMem hn
          rw [(hval (body_mono (by linarith) _ hu) hxu).1, ← hO] at hx
          exact hR.picture_notMem le_rfl h0 hu hx
        · obtain ⟨i, t, ht, hxt⟩ := (hm.mem_held_iff positive).1 hx
          rw [hxt.apply_eq hp.periodic_proj]
          show p (circleOf (Sum.inl i)) (2 * Real.pi * t) ∈ _
          rw [(hp.eq_closing i t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1]
          by_cases h1 : t ≤ 1 - δ / 2
          · rw [hc.before i t h1]
            have := hS.picture_mem (i, true) (τ := 1 - t) (r := δ)
              (by rw [abs_le]; constructor <;> linarith [ht.1]) (by linarith [ht.1])
            simpa using this
          by_cases h2 : 1 + δ / 2 ≤ t
          · rw [hc.after i t h2]
            exact hS.picture_mem (i, false) (by rw [abs_le]; constructor <;> linarith [ht.2])
              (by linarith [ht.2])
          · refine (hc.mem i t ⟨by linarith, by linarith⟩).imp (fun h h' => h ?_) fun h h' => h ?_
            · exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
            · exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      flat := fun x hx => by
        obtain ⟨i, t, ht, hxc, n, hn⟩ := (hm.mem_held_iff positive).1 hx
        exact (hp.eventually_held h0 ht hxc hn).mono fun _ h => h.2 }

end IsDrawn

end TangleB
