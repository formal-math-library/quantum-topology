/-
Continuous alternating maps of low degree on a three-dimensional space, read on a basis.
-/
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Alternating forms of low degree read on a basis

## Main results

* `ContinuousAlternatingMap.eq_of_eq_vec0`, `eq_of_eq_basis1`, `eq_of_eq_basis2`,
  `eq_of_eq_basis3`: forms of degree at most three are determined by these values.
-/

open Module

namespace ContinuousAlternatingMap

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A form of degree two is antisymmetric. -/
theorem vec2_eq_neg_swap (a : W [⋀^Fin 2]→L[ℝ] V) (x y : W) : a ![y, x] = -a ![x, y] := by
  refine Eq.trans (congrArg a ?_) (a.toAlternatingMap.map_swap ![x, y]
    (show (0 : Fin 2) ≠ 1 by decide))
  funext i
  fin_cases i <;> rfl

/-- A form of degree zero is its value. -/
theorem eq_of_eq_vec0 {a a' : W [⋀^Fin 0]→L[ℝ] V} (h : a ![] = a' ![]) : a = a' :=
  ContinuousAlternatingMap.ext fun v => by rwa [Subsingleton.elim v ![]]

/-- A one-form is determined on a basis. -/
theorem eq_of_eq_basis1 {ι : Type*} (b : Basis ι ℝ W) {a a' : W [⋀^Fin 1]→L[ℝ] V}
    (h : ∀ i, a ![b i] = a' ![b i]) : a = a' := by
  refine toAlternatingMap_injective (b.ext_alternating fun v _ => ?_)
  rw [show (fun i => b (v i)) = ![b (v 0)] by funext i; fin_cases i; rfl]
  exact h (v 0)

/-- A two-form is determined on the cyclically ordered pairs of three basis vectors. -/
theorem eq_of_eq_basis2 (b : Basis (Fin 3) ℝ W) {a a' : W [⋀^Fin 2]→L[ℝ] V}
    (h : ∀ i, a ![b (i + 1), b (i + 2)] = a' ![b (i + 1), b (i + 2)]) : a = a' := by
  refine toAlternatingMap_injective (b.ext_alternating fun v hv => ?_)
  have hne : v 0 ≠ v 1 := fun e => absurd (hv e) (by decide)
  rw [show (fun i => b (v i)) = ![b (v 0), b (v 1)] by funext i; fin_cases i <;> rfl]
  change a ![b (v 0), b (v 1)] = a' ![b (v 0), b (v 1)]
  generalize v 0 = p at hne ⊢
  generalize v 1 = q at hne ⊢
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases p <;> fin_cases q <;> first
    | exact absurd rfl hne
    | assumption
    | (rw [vec2_eq_neg_swap a, vec2_eq_neg_swap a']; exact congrArg Neg.neg (by assumption))

/-- A three-form is determined on a basis of three vectors. -/
theorem eq_of_eq_basis3 (b : Basis (Fin 3) ℝ W) {a a' : W [⋀^Fin 3]→L[ℝ] V}
    (h : a ![b 0, b 1, b 2] = a' ![b 0, b 1, b 2]) : a = a' := by
  refine toAlternatingMap_injective (b.ext_alternating fun v hv => ?_)
  let σ := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
  have hb : (fun i => b (v i)) = (![b 0, b 1, b 2] : Fin 3 → W) ∘ σ := by
    funext i
    change b (v i) = (![b 0, b 1, b 2] : Fin 3 → W) (v i)
    generalize v i = j
    fin_cases j <;> rfl
  rw [hb, AlternatingMap.map_perm, AlternatingMap.map_perm, coe_toAlternatingMap,
    coe_toAlternatingMap, h]

end ContinuousAlternatingMap
