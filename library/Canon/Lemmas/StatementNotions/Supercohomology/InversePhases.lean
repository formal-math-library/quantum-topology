import Canon.Lemmas.StatementNotions.Supercohomology.TrivialisedCocycles

/-!
# Inverse phases

The phases of a cocycle of Gu and Wen bound a sign, so their inverses do as well.  This is an
involution of the simplicial set of cocycles.

## Main definitions

* `StatementNotions.GuWenCocycle.inv`: the cocycle with inverse phases.
* `StatementNotions.invGuWen`: the automorphism of the simplicial set.
-/

open CategoryTheory

namespace StatementNotions

/-- A sign is its own inverse. -/
theorem inv_neg_one_pow_val (s : ZMod 2) : ((-1 : ℂˣ) ^ s.val)⁻¹ = (-1) ^ s.val := by
  rw [← inv_pow, inv_neg, inv_one]

namespace GuWenCocycle

variable {ι : Type} (y : GuWenCocycle ι)

/-- The cocycle with inverse phases. -/
def inv : GuWenCocycle ι where
  line := y.line
  phase a b c d e := (y.phase a b c d e)⁻¹
  line_coboundary := y.line_coboundary
  phase_coboundary a b c d e f := by
    rw [← inv_neg_one_pow_val, ← y.phase_coboundary]
    simp only [div_eq_mul_inv, mul_inv]

theorem inv_inv : y.inv.inv = y :=
  GuWenCocycle.ext rfl (funext fun a => funext fun b => funext fun c => funext fun d =>
    funext fun e => _root_.inv_inv (y.phase a b c d e))

end GuWenCocycle

/-- Inverse phases, as an automorphism of the simplicial set of cocycles. -/
def invGuWen : guWen ≅ guWen where
  hom := { app := fun _ => ↾fun y => ⟨y.down.inv⟩ }
  inv := { app := fun _ => ↾fun y => ⟨y.down.inv⟩ }
  hom_inv_id := by
    ext n y
    exact congrArg ULift.up y.down.inv_inv
  inv_hom_id := by
    ext n y
    exact congrArg ULift.up y.down.inv_inv

end StatementNotions
