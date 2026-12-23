/-
Divided differences at neighbouring levels of a vertex.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Word.Operator
import Canon.RingTheory.NilHecke.Polynomial

/-!
# Divided differences at neighbouring levels

The positivity proof uses divided differences of functions `G` of the coordinates that are chosen at
the levels of all vertices: `stepAt u e G` compares `G` before and after an exchange of two
neighbouring levels of one vertex. With the coordinates at the other vertices kept fixed, this is
the official divided difference `MvPolynomial.demazure` in the values at the levels of that vertex.

## Main results

* `Published3.Links.LevelDifference.stepAt_eval`: functions given by polynomials.
* `Published3.Links.LevelDifference.exists_stepAt_eq`: every function, at a given point.
-/

open MvPolynomial QuantumGroup.PositivityRoute

namespace Published3.Links.LevelDifference

variable {I : Type} {ν : I → ℕ} {N n : ℕ} {K : Type*} (u : I × Fin N → K) (e : Exchange ν)
  (h : ν e.vertex = n + 1)

/-- The values of the coordinates at the levels of the vertex of an exchange. -/
def levelValues (z : Var ν → Fin N) (r : Fin (n + 1)) : K :=
  u (e.vertex, z ⟨e.vertex, Fin.cast h.symm r⟩)

/-- The number of the lower one of the two levels. -/
def lowerLevel : Fin n :=
  ⟨e.lower, by have := e.upper.2; have := e.succ_eq; omega⟩

/-- The value at the lower level. -/
theorem levelValues_castSucc (z : Var ν → Fin N) :
    levelValues u e h z (lowerLevel e h).castSucc = u (e.vertex, z ⟨e.vertex, e.lower⟩) :=
  rfl

/-- The value at the upper level. -/
theorem levelValues_succ (z : Var ν → Fin N) :
    levelValues u e h z (lowerLevel e h).succ = u (e.vertex, z ⟨e.vertex, e.upper⟩) :=
  congrArg (fun r => u (e.vertex, z ⟨e.vertex, r⟩)) (Fin.ext e.succ_eq.symm)

variable [DecidableEq I]

/-- An exchange of levels exchanges two neighbouring values. -/
theorem levelValues_exchange (z : Var ν → Fin N) :
    levelValues u e h (exchange z e.vertex e.lower e.upper) =
      levelValues u e h z ∘ Equiv.Perm.coxeterGen n (lowerLevel e h) := by
  have hf : Function.Injective fun r : Fin (n + 1) =>
      (⟨e.vertex, Fin.cast h.symm r⟩ : Var ν) :=
    sigma_mk_injective.comp (Fin.cast_injective h.symm)
  have hu : e.upper = Fin.cast h.symm (lowerLevel e h).succ := Fin.ext e.succ_eq
  funext r
  rw [Function.comp_apply, Equiv.Perm.coxeterGen_eq_swap, levelValues, levelValues, exchange, hu]
  exact congrArg (fun x => u (e.vertex, z x)) (hf.swap_apply (lowerLevel e h).castSucc _ r)

variable [Field K] {z : Var ν → Fin N}
  (hz : u (e.vertex, z ⟨e.vertex, e.lower⟩) ≠ u (e.vertex, z ⟨e.vertex, e.upper⟩))
include hz

/-- If a polynomial has the values of `G` before and after the exchange, the divided difference of
`G` is the value of the **divided difference** of the polynomial. -/
theorem stepAt_eq_eval {G : (Var ν → Fin N) → K} {P : MvPolynomial (Fin (n + 1)) K}
    (hP : eval (levelValues u e h z) P = G z)
    (hP' : eval (levelValues u e h (exchange z e.vertex e.lower e.upper)) P =
      G (exchange z e.vertex e.lower e.upper)) :
    stepAt u e G z = eval (levelValues u e h z) (demazure K (lowerLevel e h) P) := by
  have key := congrArg (eval (levelValues u e h z))
    (mul_demazure_eq_sub_rename K (lowerLevel e h) P)
  rw [map_mul, map_sub, map_sub, eval_X, eval_X, eval_rename, ← levelValues_exchange, hP, hP',
    levelValues_castSucc, levelValues_succ] at key
  rw [stepAt, ← key, mul_div_cancel_left₀ _ (sub_ne_zero.2 hz.symm)]

/-- **On polynomial functions**, with coefficients that may depend on the coordinates at the other
vertices, the divided difference at an exchange is the official one. -/
theorem stepAt_eval (Q : (Var ν → Fin N) → MvPolynomial (Fin (n + 1)) K)
    (hQ : Q (exchange z e.vertex e.lower e.upper) = Q z) :
    stepAt u e (fun y => eval (levelValues u e h y) (Q y)) z =
      eval (levelValues u e h z) (demazure K (lowerLevel e h) (Q z)) :=
  stepAt_eq_eval u e h hz rfl (by rw [hQ])

/-- **For every function** `G` some polynomial has the two values of `G` that the divided difference
compares, and the divided difference of `G` is the value of that of the polynomial. -/
theorem exists_stepAt_eq (G : (Var ν → Fin N) → K) :
    ∃ P : MvPolynomial (Fin (n + 1)) K, eval (levelValues u e h z) P = G z ∧
      eval (levelValues u e h (exchange z e.vertex e.lower e.upper)) P =
        G (exchange z e.vertex e.lower e.upper) ∧
      stepAt u e G z = eval (levelValues u e h z) (demazure K (lowerLevel e h) P) := by
  set a := u (e.vertex, z ⟨e.vertex, e.lower⟩)
  set b := u (e.vertex, z ⟨e.vertex, e.upper⟩)
  set z' := exchange z e.vertex e.lower e.upper
  have h1 : levelValues u e h z' (lowerLevel e h).castSucc = b := by
    rw [levelValues_exchange, Function.comp_apply, Equiv.Perm.coxeterGen_eq_swap,
      Equiv.swap_apply_left, levelValues_succ]
  let P : MvPolynomial (Fin (n + 1)) K :=
    C (G z) + C ((G z - G z') / (a - b)) * (X (lowerLevel e h).castSucc - C a)
  have hP : eval (levelValues u e h z) P = G z := by simp [P, a, levelValues_castSucc]
  have hP' : eval (levelValues u e h z') P = G z' := by
    have h2 := div_mul_cancel₀ (G z - G z') (sub_ne_zero.2 hz)
    simp only [P, map_add, map_mul, map_sub, eval_C, eval_X, h1]
    linear_combination -h2
  exact ⟨P, hP, hP', stepAt_eq_eval u e h hz hP hP'⟩

end Published3.Links.LevelDifference
