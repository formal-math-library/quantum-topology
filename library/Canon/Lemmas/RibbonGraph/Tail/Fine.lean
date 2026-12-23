/-
Splicing widths for which the ribbons of a cut diagram are embedded.
-/
import Canon.Lemmas.RibbonGraph.Tail.Splice

/-!
# Fine splicing widths

A splicing width `δ` is fine for a system of tails, with the window `η` around the ends of the
ribbons at the legs, when the arcs along which the ribbons pass to the continuations of the legs
(the spliced curves between the times `0` and `2 * δ`) are regular, framed and lie in the open
cube, cross the bases of the coupons monotonically inside the windows, and meet nothing else
(`RibbonGraphB.Diagram.TailSystem.IsFine`). For a separated system of tails and a fine width, the
spliced curves after the time `0` are injective, pairwise disjoint and disjoint from the ribbons
of the diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable (τ : D.TailSystem)

/-- The linear form that measures how far a vector points into the coupon of a leg across the
base of the leg. -/
def legForm (ℓ : D.graph.Leg) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (-outward ℓ.top) • det3Mid (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0)) (τ.legNormal ℓ)

theorem legForm_apply (ℓ : D.graph.Leg) (p : ℝ × ℝ × ℝ) :
    τ.legForm ℓ p = -outward ℓ.top *
      det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0)) p (τ.legNormal ℓ) := rfl

/-- The splicing width `δ` is fine for a system of tails, with the window `η`. -/
structure IsFine (δ η : ℝ) : Prop where
  pos : 0 < δ
  lt : 2 * δ < η
  le_one : η ≤ 1
  le_lead : ∀ ℓ, η ≤ τ.lead ℓ
  mono : ∀ ℓ, ∀ t ∈ Icc (-η) η, 0 < τ.legForm ℓ (deriv (τ.splice δ ℓ) t)
  strand : ∀ ℓ, ∀ t ∈ Icc 0 (2 * δ), ∀ r u, u ∈ Icc (0 : ℝ) 1 →
    D.strand r u = τ.splice δ ℓ t →
      r = (D.graph.legEnd ℓ).1 ∧ |u - level (D.graph.legEnd ℓ).2| ≤ η
  other : ∀ ℓ ℓ', ℓ ≠ ℓ' → ∀ t ∈ Icc 0 (2 * δ), ∀ t' ∈ Icc 0 (τ.lead ℓ'),
    τ.splice δ ℓ' t' ≠ τ.splice δ ℓ t
  self : ∀ ℓ, ∀ t ∈ Icc 0 (2 * δ), ∀ t' ∈ Icc η (τ.lead ℓ),
    τ.splice δ ℓ t' ≠ τ.splice δ ℓ t
  frame : ∀ ℓ, ∀ t ∈ Icc 0 (2 * δ),
    LinearIndependent ℝ ![deriv (τ.splice δ ℓ) t, τ.spliceFrame δ ℓ t]
  mem : ∀ ℓ, ∀ t ∈ Icc 0 (2 * δ), τ.splice δ ℓ t ∈ openCube

variable {τ} {δ η : ℝ}

namespace IsFine

/-- Inside its window a spliced curve crosses the base of the coupon monotonically. -/
theorem strictMonoOn (hf : τ.IsFine δ η) (ℓ : D.graph.Leg) :
    StrictMonoOn (fun t => τ.legForm ℓ (τ.splice δ ℓ t)) (Icc (-η) η) := by
  have hd : ∀ t, HasDerivAt (fun t => τ.legForm ℓ (τ.splice δ ℓ t))
      (τ.legForm ℓ (deriv (τ.splice δ ℓ) t)) t := by
    intro t
    have h1 : HasDerivAt (τ.splice δ ℓ) (deriv (τ.splice δ ℓ) t) t :=
      ((τ.contDiff_splice δ ℓ).differentiable (by simp) t).hasDerivAt
    exact (LinearMap.toContinuousLinearMap (τ.legForm ℓ)).hasFDerivAt.comp_hasDerivAt t h1
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hd t).deriv]
  exact hf.mono ℓ t ⟨ht.1.le, ht.2.le⟩

/-- A spliced curve is injective on its window. -/
theorem injOn (hf : τ.IsFine δ η) (ℓ : D.graph.Leg) :
    InjOn (τ.splice δ ℓ) (Icc (-η) η) := by
  intro t ht t' ht' h
  exact (hf.strictMonoOn ℓ).injOn ht ht' (congrArg (τ.legForm ℓ) h)

/-- After the time `0` a spliced curve does not meet the ribbons of the diagram. -/
theorem strand_ne_splice (hf : τ.IsFine δ η) (hτ : τ.IsSeparated) (ℓ : D.graph.Leg) {t : ℝ}
    (ht : t ∈ Ioc 0 (τ.lead ℓ)) (r : Fin D.graph.ribbons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.strand r u ≠ τ.splice δ ℓ t := by
  intro h
  rcases le_or_gt (2 * δ) t with h2 | h2
  · rw [τ.splice_of_ge hf.pos ℓ h2] at h
    exact τ.cont_ne_strand hτ ℓ ht r hu h.symm
  · obtain ⟨rfl, habs⟩ := hf.strand ℓ t ⟨ht.1.le, h2.le⟩ r u hu h
    have hη := hf.lt
    have hδ := hf.pos
    -- the time of the point of the ribbon
    obtain ⟨t', ht', ht0, hpar⟩ : ∃ t' : ℝ, -η ≤ t' ∧ t' ≤ 0 ∧
        level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t' = u := by
      rw [abs_le] at habs
      cases he : (D.graph.legEnd ℓ).2
      · rw [he] at habs
        simp only [level, outward, Bool.false_eq_true, if_false] at habs ⊢
        exact ⟨-u, by linarith [habs.2], by linarith [hu.1], by ring⟩
      · rw [he] at habs
        simp only [level, outward, if_true] at habs ⊢
        exact ⟨u - 1, by linarith [habs.1], by linarith [hu.2], by ring⟩
    have h3 : τ.splice δ ℓ t' = τ.splice δ ℓ t := by
      rw [τ.splice_of_le hδ ℓ (by linarith), legPath, hpar]
      exact h
    have := hf.injOn ℓ ⟨ht', by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ h3
    linarith [ht.1]

/-- After the time `0` the spliced curves are injective and pairwise disjoint. -/
theorem splice_inj (hf : τ.IsFine δ η) (hτ : τ.IsSeparated) {ℓ ℓ' : D.graph.Leg} {t t' : ℝ}
    (ht : t ∈ Ioc 0 (τ.lead ℓ)) (ht' : t' ∈ Ioc 0 (τ.lead ℓ'))
    (h : τ.splice δ ℓ t = τ.splice δ ℓ' t') : ℓ = ℓ' ∧ t = t' := by
  have hδ := hf.pos
  -- the case of a point on the arc of the leg `ℓ₁`
  have key : ∀ {ℓ₁ ℓ₂ : D.graph.Leg} {t₁ t₂ : ℝ}, t₁ ∈ Ioc 0 (τ.lead ℓ₁) → t₂ ∈ Ioc 0 (τ.lead ℓ₂) →
      t₁ < 2 * δ → τ.splice δ ℓ₁ t₁ = τ.splice δ ℓ₂ t₂ → ℓ₁ = ℓ₂ ∧ t₁ = t₂ := by
    intro ℓ₁ ℓ₂ t₁ t₂ h1 h2 hlt he
    by_cases hℓ : ℓ₁ = ℓ₂
    · subst hℓ
      refine ⟨rfl, ?_⟩
      rcases le_or_gt t₂ η with h3 | h3
      · exact hf.injOn ℓ₁ ⟨by linarith [h1.1, hf.lt], by linarith [hf.lt]⟩
          ⟨by linarith [h2.1, hf.lt], h3⟩ he
      · exact absurd he.symm (hf.self ℓ₁ t₁ ⟨h1.1.le, hlt.le⟩ t₂ ⟨h3.le, h2.2⟩)
    · exact absurd he.symm (hf.other ℓ₁ ℓ₂ hℓ t₁ ⟨h1.1.le, hlt.le⟩ t₂ ⟨h2.1.le, h2.2⟩)
  rcases lt_or_ge t (2 * δ) with h1 | h1
  · exact key ht ht' h1 h
  · rcases lt_or_ge t' (2 * δ) with h2 | h2
    · obtain ⟨e1, e2⟩ := key ht' ht h2 h.symm
      exact ⟨e1.symm, e2.symm⟩
    · rw [τ.splice_of_ge hδ ℓ h1, τ.splice_of_ge hδ ℓ' h2] at h
      by_cases hc : ℓ.coupon = ℓ'.coupon
      · exact τ.cont_inj hτ hc ⟨ht.1.le, ht.2⟩ ⟨ht'.1.le, ht'.2⟩ h
      · exact absurd h (τ.cont_ne_of_coupon_ne hτ hc ⟨ht.1.le, ht.2⟩ ⟨ht'.1.le, ht'.2⟩)

/-- After the time `0` the velocity of a spliced curve does not vanish, and its framing is
nowhere tangent to it. -/
theorem linearIndependent_splice (hf : τ.IsFine δ η) (ℓ : D.graph.Leg) {t : ℝ}
    (ht : t ∈ Icc 0 (τ.lead ℓ)) :
    LinearIndependent ℝ ![deriv (τ.splice δ ℓ) t, τ.spliceFrame δ ℓ t] := by
  rcases le_or_gt t (2 * δ) with h | h
  · exact hf.frame ℓ t ⟨ht.1, h⟩
  · rw [τ.deriv_splice_of_gt hf.pos ℓ h, τ.spliceFrame_of_ge hf.pos ℓ h.le]
    exact τ.linearIndependent_cont ℓ ht

/-- Before the bottom face a spliced curve lies in the open cube. -/
theorem splice_mem_openCube (hf : τ.IsFine δ η) (ℓ : D.graph.Leg) {t : ℝ}
    (ht : t ∈ Ico 0 (τ.lead ℓ)) : τ.splice δ ℓ t ∈ openCube := by
  rcases le_or_gt t (2 * δ) with h | h
  · exact hf.mem ℓ t ⟨ht.1, h⟩
  · rw [τ.splice_of_ge hf.pos ℓ h.le]
    exact τ.cont_mem_openCube ℓ ht

theorem two_mul_lt_lead (hf : τ.IsFine δ η) (ℓ : D.graph.Leg) : 2 * δ < τ.lead ℓ :=
  (hf.lt).trans_le (hf.le_lead ℓ)

end IsFine

end TailSystem

end Diagram

end RibbonGraphB

end
