import Canon.Other.Proofs.Manifold.Casson.Heegaard
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pairs of word families of marked splittings of homology spheres

The intersection number of a marked Heegaard splitting depends only on the two families of words
in which the marking writes the inclusions of the surface. This file fixes the algebraic
conditions met by those of a homology sphere, and the operations on pairs which correspond to
stabilisation and to regluing along the twist about the curve `[a₀, b₀]`.

## Main definitions

* `Canon.CassonHeegaard.IsSplittingPair`
* `Canon.CassonHeegaard.intersectionNumber`
* `Canon.CassonHeegaard.stabiliseLeft`, `Canon.CassonHeegaard.stabiliseRight`
* `Canon.CassonHeegaard.twistRight`, `Canon.CassonHeegaard.twistDet`
-/

noncomputable section

open scoped commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- Two families of words are a splitting pair when both send the relator of the surface to `1`,
both generate the free group, and together they give a basis of first homology. -/
structure IsSplittingPair (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) : Prop where
  relator_left : FreeGroup.lift wU (SurfaceWord.orientableWord g) = 1
  relator_right : FreeGroup.lift wV (SurfaceWord.orientableWord g) = 1
  surjective_left : Function.Surjective (FreeGroup.lift wU)
  surjective_right : Function.Surjective (FreeGroup.lift wV)
  isUnit_det : IsUnit (homologyMatrix wU wV).det

/-- The intersection number of a pair of word families for some isotopy making them transverse,
and `0` if there is none. -/
def intersectionNumber (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) : ℤ :=
  open scoped Classical in
  if h : ∃ n Φ, HasIntersectionNumber wU wV Φ n then h.choose else 0

/-- The words of the first handlebody after a stabilisation: the new `a` is the new generator and
the new `b` is `1`. -/
def stabiliseLeft (w : Fin g × Fin 2 → FreeGroup (Fin g)) (j : Fin (g + 1) × Fin 2) :
    FreeGroup (Fin (g + 1)) :=
  Fin.lastCases (![FreeGroup.of (Fin.last g), 1] j.2)
    (fun i => FreeGroup.map Fin.castSucc (w (i, j.2))) j.1

/-- The words of the second handlebody after a stabilisation: the new `a` is `1` and the new `b`
is the new generator. -/
def stabiliseRight (w : Fin g × Fin 2 → FreeGroup (Fin g)) (j : Fin (g + 1) × Fin 2) :
    FreeGroup (Fin (g + 1)) :=
  Fin.lastCases (![1, FreeGroup.of (Fin.last g)] j.2)
    (fun i => FreeGroup.map Fin.castSucc (w (i, j.2))) j.1

/-- The words of the second handlebody after regluing by the `k`th power of the twist about the
curve `C = [a₀, b₀]`: the words of `a₀` and `b₀` are conjugated by that of `C ^ k`. -/
def twistRight (k : ℤ) (w : Fin g × Fin 2 → FreeGroup (Fin g)) (j : Fin g × Fin 2) :
    FreeGroup (Fin g) :=
  if (j.1 : ℕ) = 0 then
    ⁅w (j.1, 0), w (j.1, 1)⁆ ^ k * w j * ⁅w (j.1, 0), w (j.1, 1)⁆ ^ (-k)
  else w j

/-- The determinant of the homology of the pair with the second handlebody blind to the first
handle, signed by that of the pair. -/
def twistDet (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) : ℤ :=
  (homologyMatrix wU wV).det.sign *
    (homologyMatrix wU fun j => if (j.1 : ℕ) = 0 then 1 else wV j).det

end Canon.CassonHeegaard

end
