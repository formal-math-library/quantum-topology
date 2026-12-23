/-
Differences of common points of two tori.
-/
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.TriangleLabels

/-!
# Differences of common points

Two common points of the tori of two families are joined by arcs in either torus.  The turns of the
maps to the circle along these arcs are a function of the classes of the surface, the difference of
the points.  For the last corners of two triangles with the same other corners it is a winding of
the second family.  The points are joined by a disc when it is a winding of the upper family.

## Main definitions

* `RefinedNotions.SignedNaturality.HasPointDifference`: the difference.

## Main results

* `RefinedNotions.SignedNaturality.exists_hasPointDifference`: the corners of triangles.
* `RefinedNotions.SignedNaturality.HasPointDifference.nonempty_whitneyClass`: discs.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
open FloerTheory.AbsoluteGrading FurtherProofs.FloerNaturality Bruschlinsky
open scoped Real

noncomputable section

namespace RefinedNotions.SignedNaturality

section Definition

variable {S : Type} [TopologicalSpace S] {d : ℕ}

/-- The *difference* of the points `x` and `y` is `l`: along arcs in the torus of `a` from `x` to
`y` and in the torus of `b` back each map to the circle turns as often as `l` tells. -/
def HasPointDifference (a b : Fin d → Circle → S) (x y : SymmetricProductSpace S d)
    (l : H1 S →ₗ[ℤ] ℤ) : Prop :=
  ∃ s t s' t' : Fin d → ℝ, SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x ∧
    SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y ∧
    SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y ∧
    SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x ∧
    ∀ (g : C(S, Circle)) (A B : Fin d → ℝ → ℝ), (∀ k, IsCircleLift g (a k) (A k)) →
      (∀ k, IsCircleLift g (b k) (B k)) →
        ∑ k, (A k (t k) - A k (s k)) + ∑ k, (B k (t' k) - B k (s' k)) = l (cls g) * (2 * π)

end Definition

variable {S : Type} [TopologicalSpace S] {d : ℕ} {a b c : Fin d → Circle → S}
  {x y v v' : SymmetricProductSpace S d}

/-- Whole turns along the curves of a family. -/
theorem sum_lift_add_turns (ha : ∀ k, Continuous (a k)) {g : C(S, Circle)} {A : Fin d → ℝ → ℝ}
    (hA : ∀ k, IsCircleLift g (a k) (A k)) (s : Fin d → ℝ) (n : Fin d → ℤ) :
    ∑ k, A k (s k + n k * (2 * π)) = ∑ k, A k (s k) + circleSum a ha n (cls g) * (2 * π) := by
  rw [circleSum_cls, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Circle.lift_add_int_mul (f := g.comp ⟨a k, ha k⟩) (hA k).1 (hA k).2]
  push_cast
  rfl

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **The last corners of two triangles** with the same other corners differ by a winding of the
second family. -/
theorem exists_hasPointDifference (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v') :
    ∃ n, HasPointDifference a c v v' (circleSum b hb.continuous n) := by
  obtain ⟨_, sa, ea, sb, eb, sc, ec, -, -, A, C, B, h⟩ := exists_triangle_edges ha hb hc ψ
  obtain ⟨_, sa', ea', sb', eb', sc', ec', -, -, A', C', B', h'⟩ :=
    exists_triangle_edges ha hb hc ψ'
  have key : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → ∀ {s t : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => g k (Circle.exp (s k))) =
        SymmetricProductSpace.mk (fun k => g k (Circle.exp (t k))) →
      ∃ n : Fin d → ℤ, s = fun k => t k + n k * (2 * π) := fun hg s t h => by
    choose n hn using fun k =>
      Circle.exp_eq_exp.1 (congrFun ((isClosedEmbedding_mk_curves hg).injective h) k)
    exact ⟨n, funext hn⟩
  obtain ⟨n, rfl⟩ := key ha (A'.start.trans A.start.symm)
  obtain ⟨m, rfl⟩ := key hc (C'.finish.trans C.finish.symm)
  obtain ⟨p, rfl⟩ := key hb (B'.start.trans B.start.symm)
  obtain ⟨q, rfl⟩ := key hb (B'.finish.trans B.finish.symm)
  have hexp : ∀ (r : ℝ) (j : ℤ), Circle.exp (r + j * (2 * π)) = Circle.exp r := fun r j => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  refine ⟨p - q, ea, fun k => ea' k + (-n k : ℤ) * (2 * π), fun k => sc' k + (-m k : ℤ) * (2 * π),
    sc, A.finish, ?_, ?_, C.start, fun g G H hG hH => ?_⟩
  · simpa only [hexp] using A'.finish
  · simpa only [hexp] using C'.start
  choose F hF using fun k => exists_isCircleLift g (hb.continuous k)
  have h₁ := h g G F H hG hF hH
  have h₂ := h' g G F H hG hF hH
  simp only [Finset.sum_sub_distrib, sum_lift_add_turns ha.continuous hG,
    sum_lift_add_turns hb.continuous hF, sum_lift_add_turns hc.continuous hH] at h₁ h₂ ⊢
  have e : ∀ {g : Fin d → Circle → S} (hg : ∀ k, Continuous (g k)) (n : Fin d → ℤ) u,
      circleSum g hg (fun k => -n k) u = -circleSum g hg n u := fun hg n u => by
    simp [circleSum, LinearMap.sum_apply]
  have e' : circleSum b hb.continuous (p - q) (cls g) =
      circleSum b hb.continuous p (cls g) - circleSum b hb.continuous q (cls g) := by
    simp [circleSum, LinearMap.sum_apply, sub_mul]
  rw [e, e, e']
  push_cast
  linarith

/-- **Points whose difference is a winding of the upper family** are joined by a disc. -/
theorem HasPointDifference.nonempty_whitneyClass {g : ℕ} (hS : _root_.Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hbe : ∀ k, Topology.IsEmbedding (b k)) {l : H1 S →ₗ[ℤ] ℤ} (h : HasPointDifference a b x y l)
    (hl : l ∈ windingSpan (range (range ∘ b))) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) := by
  obtain ⟨s, t, s', t', hs, ht, hs', ht', h⟩ := h
  obtain ⟨q, hq⟩ := exists_circleSum_eq hbe (neg_mem hl)
  refine exists_whitneyClass_of_angles hS hd ha hb hs ht hs'
    (t' := fun k => t' k + q k * (2 * π)) ?_ fun u => ?_
  · simpa only [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one] using ht'
  choose A hA using fun k => exists_isCircleLift u (ha.continuous k)
  choose B hB using fun k => exists_isCircleLift u (hb.continuous k)
  have h := h u A B hA hB
  simp only [fun k => displacement_curvePath (ha.continuous k) (hA k),
    fun k => displacement_curvePath (hb.continuous k) (hB k), ← Finset.sum_div]
  rw [← add_div, div_eq_zero_iff]
  refine .inl ?_
  simp only [Finset.sum_sub_distrib, sum_lift_add_turns hb.continuous hB] at h ⊢
  rw [hq, LinearMap.neg_apply]
  push_cast
  linarith

end RefinedNotions.SignedNaturality
