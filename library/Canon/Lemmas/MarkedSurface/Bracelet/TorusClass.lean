/-
The class on the torus of a closed curve that is deformed to a multiple of the loop
`Circle × {1}`.
-/
import Canon.Lemmas.MarkedSurface.TorusLoop.Classify
import Canon.Lemmas.MarkedSurface.TorusLoop.Generic

/-!
# Closed curves on the torus that are deformed to a multiple of the loop `Circle × {1}`

A closed curve of period `k` on the torus `Circle × Circle` that is deformed, through closed
curves of period `k`, to a curve which runs around the loop `Circle × {1}` once in each unit of
time, is a loop of class `(k, 0)` or `(-k, 0)`: the class is invariant under the deformation, a
curve that runs once around `Circle × {1}` has the class `(1, 0)` or `(-1, 0)`, according to its
direction, and running `k` times multiplies the class by `k`.

* `Torus.exists_loop_of_homotopy`: the loop, with its class.
-/

open Set
open scoped Real

namespace Torus

/-- Let `F` be a deformation of closed curves of period `k > 0` on the torus, such that the curve
`t ↦ F (0, t)` runs around the loop `Circle × {1}` once in each unit of time.  Then the closed
curve `t ↦ F (1, t)`, as a loop `exp (i θ) ↦ F (1, k θ / (2 π))` on the circle, has the class
`(k, 0)` or `(-k, 0)`. -/
theorem exists_loop_of_homotopy {k : ℕ} {F : unitInterval × ℝ → Circle × Circle}
    (hF : Continuous F) (hper : ∀ s t, F (s, t + k) = F (s, t))
    (hL : (range fun t => F (0, t)) = {q : Circle × Circle | q.2 = 1})
    (h0 : ∀ t t' : ℝ, F (0, t) = F (0, t') ↔ ∃ n : ℤ, t = t' + n) :
    ∃ c : C(Circle, Circle × Circle), (∀ θ : ℝ, c (Circle.exp θ) = F (1, k * (θ / (2 * π)))) ∧
      (loopClass c = ![(k : ℤ), 0] ∨ loopClass c = ![-(k : ℤ), 0]) := by
  have h2π : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  -- the curves of the deformation as a loop of curves
  have hG : Continuous fun p : ℝ × unitInterval => F (p.2, k * (p.1 / (2 * π))) := by fun_prop
  have hΓper : Function.Periodic (ContinuousMap.curry ⟨_, hG⟩) (2 * π) := by
    intro θ
    ext1 s
    change F (s, k * ((θ + 2 * π) / (2 * π))) = F (s, k * (θ / (2 * π)))
    rw [add_div, div_self h2π, mul_add, mul_one, hper]
  obtain ⟨C, hC⟩ := MarkedSurface.exists_loop_of_periodic
    (ContinuousMap.curry ⟨_, hG⟩).continuous hΓper
  have hCv : ∀ (θ : ℝ) (s : unitInterval), C (Circle.exp θ) s = F (s, k * (θ / (2 * π))) :=
    fun θ s => by rw [hC]; rfl
  -- the homotopy between the two ends
  let H : C(unitInterval × Circle, Circle × Circle) :=
    (ContinuousMap.uncurry C).comp ContinuousMap.prodSwap
  let c₀ : C(Circle, Circle × Circle) := H.comp ⟨fun ζ => (0, ζ), by fun_prop⟩
  let c₁ : C(Circle, Circle × Circle) := H.comp ⟨fun ζ => (1, ζ), by fun_prop⟩
  have hhom : c₀.Homotopic c₁ := ⟨⟨H, fun ζ => rfl, fun ζ => rfl⟩⟩
  -- the curve that runs once around the loop
  have hper1 : Function.Periodic (fun θ : ℝ => F (0, θ / (2 * π))) (2 * π) := by
    intro θ
    change F (0, (θ + 2 * π) / (2 * π)) = F (0, θ / (2 * π))
    rw [add_div, div_self h2π]
    exact (h0 _ _).2 ⟨1, by simp⟩
  obtain ⟨c, hc⟩ := MarkedSurface.exists_loop_of_periodic (Γ := fun θ : ℝ => F (0, θ / (2 * π)))
    (by fun_prop) hper1
  have hcinj : Function.Injective c := by
    intro ζ ζ' h
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective ζ'
    rw [hc, hc] at h
    obtain ⟨n, hn⟩ := (h0 _ _).1 h
    refine Circle.exp_eq_exp.2 ⟨n, ?_⟩
    field_simp at hn
    linarith
  have hcr : range loopFst = range c := by
    have h1 : range c = range fun t => F (0, t) := by
      ext p
      constructor
      · rintro ⟨ζ, rfl⟩
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
        exact ⟨θ / (2 * π), (hc θ).symm⟩
      · rintro ⟨t, rfl⟩
        refine ⟨Circle.exp (t * (2 * π)), ?_⟩
        rw [hc, mul_div_assoc, div_self h2π, mul_one]
    rw [h1, hL]
    ext q
    constructor
    · rintro ⟨ζ, rfl⟩
      rfl
    · intro hq
      exact ⟨q.1, Prod.ext rfl (Eq.symm hq)⟩
  have hfinj : Function.Injective loopFst := fun ζ ζ' h => congrArg Prod.fst h
  -- the first end runs `k` times around it
  have hc₀ : c₀ = c.comp ⟨fun ζ : Circle => ζ ^ (k : ℤ), continuous_zpow _⟩ := by
    ext1 ζ
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    change C (Circle.exp θ) 0 = c (Circle.exp θ ^ (k : ℤ))
    rw [hCv, zpow_natCast, ← Circle.exp_nsmul, nsmul_eq_mul, hc, mul_div_assoc]
  have hcl : ∀ i, loopClass c₁ i = loopClass c i * k := fun i => by
    rw [← loopClass_eq_of_homotopic hhom, hc₀, loopClass_comp_zpow]
  refine ⟨c₁, fun θ => hCv θ 1, ?_⟩
  rcases loopClass_eq_or_eq_neg_of_range_eq hfinj hcinj hcr with h | h
  · left
    ext i
    rw [hcl, h, loopClass_loopFst]
    fin_cases i <;> simp
  · right
    ext i
    rw [hcl, h, loopClass_loopFst]
    fin_cases i <;> simp

end Torus
