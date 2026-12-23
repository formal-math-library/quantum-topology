import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# The circles around the braids of a surgery drawing

A surgery drawing of a fundamental shadow link has a 3-braid in each tube `(z, t)`, `|z| ≤ 1`,
`0 ≤ t ≤ 1`, and a circle `|z| = r`, `t = const` around some of the braids.  The circle bounds the
disc `|z| ≤ r` across its braid, and a thinner parallel bounds a disc that the circle does not meet.

## Main results

* `RefinedNotions.ShadowLink.exists_disc_circle`: a circle goes once around the strands of its braid,
  and around no other part of the link.
* `RefinedNotions.ShadowLink.exists_disc_parallel`: its framing along the thinner parallels is zero.
-/

noncomputable section

open Metric Set

open scoped unitInterval

namespace RefinedNotions.ShadowLink

/-- The disc shrunk by the factor `r`. -/
def scale (r : I) (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨(r : ℝ) * z, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1]
    exact mul_le_one₀ r.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)⟩

theorem norm_scale (r : I) (z : closedBall (0 : ℂ) 1) : ‖(scale r z : ℂ)‖ = r * ‖(z : ℂ)‖ := by
  rw [scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1]

variable {ι κ B X : Type*} [TopologicalSpace ι] [TopologicalSpace X]
  {tube : C(ι × closedBall (0 : ℂ) 1 × I, X)}

/-- The part of a section of a tube within the radius `r` is a disc. -/
theorem exists_disc_section (htube : Function.Injective tube) (e : ι) {r : I} (hr : r ≠ 0) (t : I) :
    ∃ δ : C(closedBall (0 : ℂ) 1, X), Function.Injective δ ∧
      (∀ z, δ z = tube (e, scale r z, t)) ∧
      range δ = tube '' {x | x.1 = e ∧ ‖(x.2.1 : ℂ)‖ ≤ r ∧ x.2.2 = t} := by
  have hr' : (r : ℝ) ≠ 0 := fun h => hr (Subtype.ext h)
  refine ⟨⟨fun z => tube (e, scale r z, t), by unfold scale; fun_prop⟩, fun _ _ h => Subtype.ext <|
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr')
      (congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj (htube h)).2).1), fun _ => rfl,
    Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨_, ⟨rfl, ?_, rfl⟩, rfl⟩
    rw [norm_scale]
    exact mul_le_of_le_one_right r.2.1 (mem_closedBall_zero_iff.1 z.2)
  · rintro _ ⟨⟨_, z, _⟩, ⟨rfl, hz, rfl⟩, rfl⟩
    refine ⟨⟨((r : ℝ)⁻¹ : ℝ) * (z : ℂ), ?_⟩, congrArg tube (Prod.ext rfl (Prod.ext ?_ rfl))⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 r.2.1)]
      exact inv_mul_le_one_of_le₀ hz r.2.1
    · refine Subtype.ext (Eq.trans ?_ (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr') _))
      exact congrArg (fun a : ℂ => r * (a * z)) (Complex.ofReal_inv _)

/-- **A circle goes once around the strands of its braid**: it bounds a disc that meets the link in
one point of each strand, and nothing at the vertices or in the other tubes.  Here `ball` and `S`
are the balls at the vertices and the strands in them. -/
theorem exists_disc_circle (htube : Function.Injective tube) {ball : B → X} (S : Set B)
    (hball : ∀ e z t x, tube (e, z, t) = ball x → t = 0 ∨ t = 1)
    {braid : ι → κ → C(I, closedBall (0 : ℂ) 1)} (e : ι) {r t : I} (hr : r ≠ 0) (ht : t ≠ 0)
    (ht' : t ≠ 1) (hbraid : ∀ k, ‖(braid e k t : ℂ)‖ ≤ r) :
    ∃ δ : C(closedBall (0 : ℂ) 1, X), Function.Injective δ ∧
      (∀ z, δ z = tube (e, scale r z, t)) ∧
      range δ ∩ (ball '' S ∪ {s | ∃ e k t, tube (e, braid e k t, t) = s}) =
        range (fun k => tube (e, braid e k t, t)) ∧
      ∀ e' z t', tube (e', z, t') ∈ range δ → e' = e := by
  obtain ⟨δ, h1, h2, h3⟩ := exists_disc_section htube e hr t
  refine ⟨δ, h1, h2, ?_, ?_⟩ <;> rw [h3]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨_, z, _⟩, ⟨rfl, -, rfl⟩, rfl⟩, ⟨y, -, hy⟩ | ⟨e', k, t', h⟩⟩
      · exact absurd (hball _ _ _ _ hy.symm) (not_or.2 ⟨ht, ht'⟩)
      · obtain ⟨rfl, h'⟩ := Prod.mk.inj (htube h)
        obtain ⟨-, rfl⟩ := Prod.mk.inj h'
        exact ⟨k, h⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨⟨_, ⟨rfl, hbraid k, rfl⟩, rfl⟩, .inr ⟨e, k, t, rfl⟩⟩
  · rintro e' z t' ⟨x, ⟨hx, -⟩, h⟩
    rw [← hx, htube h]

/-- **The framing of a circle is zero** along a thinner parallel: that bounds a disc which the
circle does not meet. -/
theorem exists_disc_parallel (htube : Function.Injective tube) (e : ι) {r : I} (hr : r ≠ 0)
    (t : I) :
    ∃ δ : C(closedBall (0 : ℂ) 1, X), Function.Injective δ ∧
      (∀ z, δ z = tube (e, scale r z, t)) ∧
      ∀ e' (z : closedBall (0 : ℂ) 1) t', r < ‖(z : ℂ)‖ → tube (e', z, t') ∉ range δ := by
  obtain ⟨δ, h1, h2, h3⟩ := exists_disc_section htube e hr t
  refine ⟨δ, h1, h2, fun e' z t' hz h => ?_⟩
  rw [h3] at h
  obtain ⟨x, ⟨-, hx, -⟩, h⟩ := h
  rw [htube h] at hx
  exact hx.not_gt hz

end RefinedNotions.ShadowLink

end
