import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The projection of the plane onto the torus

`(s, t) ↦ (exp (2πis), exp (2πit))` is an open quotient map of the plane onto
`Circle × Circle` whose fibres are the cosets of `ℤ²`.
-/

open Real Topology

noncomputable section

namespace TorusBundle

/-- The projection `(s, t) ↦ (exp (2πis), exp (2πit))` of the plane onto the torus. -/
def torusProj (x : Fin 2 → ℝ) : Circle × Circle :=
  (Circle.exp (2 * π * x 0), Circle.exp (2 * π * x 1))

/-- The projection of the plane onto the torus is an open quotient map. -/
theorem isOpenQuotientMap_torusProj : IsOpenQuotientMap torusProj := by
  have hexp : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  have h1 : IsOpenQuotientMap fun s : ℝ => Circle.exp (2 * π * s) :=
    hexp.comp (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenQuotientMap
  exact (h1.prodMap h1).comp Homeomorph.finTwoArrow.isOpenQuotientMap

/-- Two points of the plane have one image on the torus exactly when they differ by a lattice
vector. -/
theorem torusProj_eq_iff (x y : Fin 2 → ℝ) :
    torusProj x = torusProj y ↔ ∃ v : Fin 2 → ℤ, x = y + fun i => (v i : ℝ) := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have key : ∀ s t : ℝ,
      Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ m : ℤ, s = t + m := fun s t => by
    rw [Circle.exp_eq_exp]
    refine exists_congr fun m => ⟨fun h => mul_left_cancel₀ hπ (by linarith), fun h => ?_⟩
    rw [h]
    ring
  simp only [torusProj, Prod.mk.injEq, key]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨![m, n], funext fun i => by fin_cases i <;> simpa⟩
  · rintro ⟨v, rfl⟩
    exact ⟨⟨v 0, rfl⟩, ⟨v 1, rfl⟩⟩

end TorusBundle
