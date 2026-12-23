/-
Freely homotopic closed curves, read on the circle.
-/
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Surface.NormalCurve

/-!
# Freely homotopic closed curves, read on the circle

Free homotopies of closed curves of period `1` (`Surface.LoopHomotopic`) descend to homotopies of
maps of the circle.

* `Surface.LoopHomotopic.homotopic`: freely homotopic closed curves, read on the circle, are
  homotopic loops.
-/

open Set

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X] {γ γ' : ℝ → X}

/-- Two loops of a space which, read on the line, are freely homotopic closed curves of period
`1`, are homotopic maps of the circle. -/
theorem LoopHomotopic.homotopic (h : LoopHomotopic γ γ') {c c' : C(Circle, X)}
    (hc : ∀ s, c (Circle.exp (2 * Real.pi * s)) = γ s)
    (hc' : ∀ s, c' (Circle.exp (2 * Real.pi * s)) = γ' s) : c.Homotopic c' := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hper : ∀ u : ℝ, Function.Periodic (fun t => H (u, t)) 1 := fun u t => hp u t
  let g : C(unitInterval × ℝ, X) :=
    ⟨fun p => H ((p.1 : ℝ), p.2), hH.comp (by fun_prop)⟩
  have hg : Function.FactorsThrough g Skein.stripToCylinder := by
    intro p q hpq
    simp only [Skein.stripToCylinder, ContinuousMap.coe_mk, Prod.mk.injEq, Circle.exp_eq_exp]
      at hpq
    obtain ⟨e1, m, hm⟩ := hpq
    have e2 : p.2 = q.2 + m := by
      have : 2 * Real.pi * p.2 = 2 * Real.pi * (q.2 + m) := by linarith
      exact mul_left_cancel₀ hpi this
    change H ((p.1 : ℝ), p.2) = H ((q.1 : ℝ), q.2)
    rw [e1, e2]
    have := (hper (q.1 : ℝ)).int_mul m q.2
    simpa using this
  let G : C(unitInterval × Circle, X) := Skein.isQuotientMap_stripToCylinder.lift g hg
  have hG : ∀ (u : unitInterval) (s : ℝ),
      G (u, Circle.exp (2 * Real.pi * s)) = H ((u : ℝ), s) := fun u s =>
    congrArg (fun f : C(unitInterval × ℝ, X) => f (u, s))
      (Skein.isQuotientMap_stripToCylinder.lift_comp g hg)
  refine ⟨⟨G, fun z => ?_, fun z => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [hc]
    exact (hG 0 s).trans (by simpa using h0 s)
  · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [hc']
    exact (hG 1 s).trans (by simpa using h1 s)

end Surface
