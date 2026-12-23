/-
The position of thin circles over the page of a book.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PageFold
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinArcs
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DoubledCircles

/-!
# The points of thin circles

On the surface of a book circles consist of thin arcs over the page and their mirror images.

## Main results

* `RefinedNotions.OpenBookClass.re_angle_thinCircle_neg`: the circles stay on the side of the page.
* `RefinedNotions.OpenBookClass.mem_thinArc_of_im_nonpos`: their points over the page are on the arcs.
* `RefinedNotions.OpenBookClass.mirror_mem_thinCircle`: they are their own mirror images.
* `RefinedNotions.OpenBookClass.exists_of_mem_thinCircle`: their points near the belts of the tunnels.
-/

open Set Function Topology Manifold3 FloerAnalysis HeegaardFloer
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold Real ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {b δ R : ℝ} {a : Fin B.number × Bool → ℝ → ℝ}
  {g : Fin B.number → ℝ → ℝ} {c : Fin B.number → Circle → B.Surface}
  {γ : Fin B.number → ℝ → B.Surface}

variable (ha : ∀ (k : Fin B.number × Bool) x,
    B.strip k.1 (x, endHeight k.2) = rimPoint B.tube (a k x, 0))
  (hD : IsLegData b δ R a g)
  (hfeet : ∀ p : ℝ × ℝ, |p.1 - b| ≤ 2 * δ → rimPoint B.tube p ∉ ⋃ i, B.tunnel i '' closedFeet)
  (hγ : ∀ j, ∀ t ∈ Icc (-3 : ℝ) 3,
    B.inclusion (γ j t) = thinArc B.tube B.turn B.strip b δ R a g j t)
include ha hD hfeet hγ

/-- The arcs are continuous. -/
theorem continuousOn_thinArc_lift (j : Fin B.number) : ContinuousOn (γ j) (Icc (-3) 3) := by
  have := X.t2Space
  rw [B.isEmbedding_inclusion.continuousOn_iff]
  exact (continuousOn_thinArc B.isPageTunnels ha hD hfeet j).congr (hγ j)

/-- The arcs are embedded. -/
theorem injOn_thinArc_lift (j : Fin B.number) : InjOn (γ j) (Icc (-3) 3) := fun t ht t' ht' e => by
  refine (thinArc_injective B.isPageTunnels ha hD hfeet ht ht' (i := j) (j := j) ?_).2
  rw [← hγ j t ht, ← hγ j t' ht', e]

/-- The angles of the arcs. -/
theorem angle_thinArc (j : Fin B.number) {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) :
    (ρ (B.inclusion (γ j t))).re < 0 ∧ (ρ (B.inclusion (γ j t))).im ≤ 0 ∧
      ((ρ (B.inclusion (γ j t))).im = 0 ↔ |t| = 3) := by
  have h := B.isPageTunnels
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := pageAngle_thinArc h ha hD hfeet j
  obtain ⟨x, hx⟩ : ∃ x, x = pageAngle ρ (thinArc B.tube B.turn B.strip b δ R a g j t) := ⟨_, rfl⟩
  have h3 : x < π / 2 := by
    rcases thinArc_cases h ha hD hfeet j ht with ⟨p, -, hp, -, -, e⟩ | ⟨i, z, s, -, -, -, e⟩
    · rw [hx, e, pageAngle_rimPoint h ⟨by linarith [hp.1], by linarith [hp.2]⟩]
      exact hp.2
    · rw [hx, e, pageAngle_pageTunnel h]
      exact Real.arctan_lt_pi_div_two _
  have h4 : 0 ≤ x ∧ (x = 0 ↔ |t| = 3) := by
    rcases (abs_le.2 ht).lt_or_eq with h5 | h5
    · have h6 := h1 t (abs_lt.1 h5)
      rw [← hx] at h6
      exact ⟨h6.1.le, iff_of_false h6.1.ne' h5.ne⟩
    · rw [hx, h2 t h5]
      exact ⟨le_rfl, iff_of_true rfl h5⟩
  rw [B.angle_eq (γ j t), hγ j t ht, ← hx, Complex.neg_re, Complex.neg_im, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, neg_lt_zero, neg_nonpos, neg_eq_zero]
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [h4.1], h3⟩,
    Real.sin_nonneg_of_nonneg_of_le_pi h4.1 (by linarith), ?_⟩
  rw [← h4.2]
  exact ⟨fun h5 => (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [h4.1]) (by linarith)).1 h5,
    fun h5 => by rw [h5, Real.sin_zero]⟩

variable (hc : ∀ j p, p ∈ range (c j) ↔ p ∈ γ j '' Icc (-3) 3 ∨
  ∃ t ∈ Icc (-3 : ℝ) 3, B.inclusion p = mirror ρ B.turn (B.inclusion (γ j t)))
include hc

/-- **The circles stay on the side of the page.** -/
theorem re_angle_thinCircle_neg (j : Fin B.number) {p : B.Surface} (hp : p ∈ range (c j)) :
    (ρ (B.inclusion p)).re < 0 := by
  rcases (hc j p).1 hp with ⟨t, ht, rfl⟩ | ⟨t, ht, e⟩
  · exact (angle_thinArc ha hD hfeet hγ j ht).1
  · rw [e, B.angle_mirror, Complex.conj_re]
    exact (angle_thinArc ha hD hfeet hγ j ht).1

/-- **The circles are their own mirror images.** -/
theorem mirror_mem_thinCircle (j : Fin B.number) {p q : B.Surface} (hp : p ∈ range (c j))
    (hq : B.inclusion q = mirror ρ B.turn (B.inclusion p)) : q ∈ range (c j) := by
  rw [hc]
  rcases (hc j p).1 hp with ⟨t, ht, rfl⟩ | ⟨t, ht, e⟩
  · exact Or.inr ⟨t, ht, hq⟩
  · obtain ⟨q', h1, h2⟩ := B.exists_eq_mirror (angle_thinArc ha hD hfeet hγ j ht).1.le
    obtain rfl := B.injective_inclusion (e.trans h1.symm)
    exact Or.inl ⟨t, ht, B.injective_inclusion (h2.symm.trans hq.symm)⟩

/-- **The points of the circles over the page** are on the arcs. -/
theorem mem_thinArc_of_im_nonpos (j : Fin B.number) {p : B.Surface} (hp : p ∈ range (c j))
    (him : (ρ (B.inclusion p)).im ≤ 0) : p ∈ γ j '' Icc (-3) 3 := by
  rcases (hc j p).1 hp with h | ⟨t, ht, e⟩
  · exact h
  · obtain ⟨-, h1, h2⟩ := angle_thinArc ha hD hfeet hγ j ht
    rw [e, B.angle_mirror, Complex.conj_im, Left.neg_nonpos_iff] at him
    have h3 := (pageAngle_thinArc B.isPageTunnels ha hD hfeet j).2 t (h2.1 (h1.antisymm him))
    rw [hγ j t ht, mirror, h3, mul_zero, B.isPageTunnels.isPageTurn.2.1, ← hγ j t ht] at e
    exact ⟨t, ht, B.injective_inclusion e.symm⟩

/-- **The points of the circles near the belt of a tunnel** are on the middle part of its own arc or
on the mirror image of this part. -/
theorem exists_of_mem_thinCircle {i j : Fin B.number} {p : B.Surface} {z : ℝ} {u : Circle}
    (hp : p ∈ range (c i)) (he : B.inclusion p = B.tunnel j (sidePoint z u))
    (hz : ∀ k, |z| < R * Real.cos (g i (endHeight k))) :
    i = j ∧ ∃ t, |t| ≤ 1 ∧ z = R * t ∧ (u = Circle.exp (g i t) ∨ u = Circle.exp (π - g i t)) := by
  have h := B.isPageTunnels
  have key : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ v : Circle,
      B.inclusion (γ i t) = B.tunnel j (sidePoint z v) →
        i = j ∧ |t| ≤ 1 ∧ z = R * t ∧ v = Circle.exp (g i t) := fun t ht v e => by
    refine (eq_or_of_thinArc_eq h ha hD hfeet ht ((hγ i t ht).symm.trans e)).resolve_right ?_
    rintro ⟨k, k', -, r, hr, h1, h2, -⟩
    have h3 := hz k
    have h4 : |endHeight k'| = 1 := by cases k' <;> simp [endHeight]
    rw [← h2, h1, abs_mul, h4, one_mul, abs_of_pos hr.1] at h3
    have h5 := (le_abs_self _).trans ((Complex.abs_re_le_norm (v : ℂ)).trans_eq (Circle.norm_coe v))
    nlinarith [hr.1]
  rcases (hc i p).1 hp with ⟨t, ht, rfl⟩ | ⟨t, ht, e⟩
  · obtain ⟨h1, h2, h3, h4⟩ := key t ht u he
    exact ⟨h1, t, h2, h3, Or.inl h4⟩
  · obtain ⟨q, h1, h2⟩ := B.exists_eq_mirror (angle_thinArc ha hD hfeet hγ i ht).1.le
    obtain rfl := B.injective_inclusion (e.trans h1.symm)
    rw [he, ← Circle.exp_arg u, mirror_sidePoint h] at h2
    obtain ⟨h3, h4, h5, h6⟩ := key t ht _ h2.symm
    refine ⟨h3, t, h4, h5, Or.inr ?_⟩
    rw [Circle.exp_sub, ← h6, Circle.exp_sub, Circle.exp_arg, div_div_cancel]

end RefinedNotions.OpenBookClass

end
