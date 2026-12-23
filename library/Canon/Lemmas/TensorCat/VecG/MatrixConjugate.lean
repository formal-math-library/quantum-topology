import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# The object `ℂⁿ` of the matrix model of vector spaces and its conjugate equations

For the trivial group the matrix model `TensorCat.VecG ℂ 1` is the category of finite sets
and complex matrices, a model of the unitary fusion category of finite-dimensional Hilbert
spaces. This file gives the object `ℂⁿ` and the morphism `𝟙 ⟶ ℂⁿ ⊗ ℂⁿ`, `1 ↦ ∑ eₐ ⊗ eₐ`, which
with itself solves the conjugate equations for `ℂⁿ`.

* `TensorCat.MatHilb`: the matrix model of finite-dimensional complex Hilbert spaces.
* `TensorCat.MatHilb.std n`: the object with basis `Fin n`.
* `TensorCat.MatHilb.coev n`: the morphism `𝟙 ⟶ std n ⊗ std n` with matrix entries
  `1` at the pairs `(a, a)`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The matrix model of the category of finite-dimensional complex Hilbert spaces: finite sets
and complex matrices with the conjugate transpose as dagger, that is `Vec_G` for the trivial
group. -/
abbrev MatHilb : Type 1 :=
  VecG ℂ (1 : groupCohomology.mulCocycles₃ Unit ℂˣ)

namespace MatHilb

/-- The object `ℂⁿ` of the matrix model: the set `Fin n`. -/
def std (n : ℕ) : MatHilb :=
  VecG.Obj.of ℂ 1 (Fin n) fun _ => 1

/-- The morphism `𝟙 ⟶ ℂⁿ ⊗ ℂⁿ` that sends `1` to `∑ eₐ ⊗ eₐ`. -/
def coev (n : ℕ) : 𝟙_ MatHilb ⟶ std n ⊗ std n :=
  VecG.ofMat (fun _ p => if p.1 = p.2 then 1 else 0)
    fun _ _ h => absurd (Subsingleton.elim _ _) h

end MatHilb

end TensorCat
