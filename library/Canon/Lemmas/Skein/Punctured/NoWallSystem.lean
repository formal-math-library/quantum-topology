/-
The class of a system of curves of the once-punctured torus which meet no wall.
-/
import Canon.Lemmas.Skein.Punctured.Cell
import Canon.Lemmas.Skein.Punctured.Product

/-!
# Systems of curves which meet no wall

A lifted simple closed curve of the once-punctured torus which meets no wall `x ∈ ℤ`, `y ∈ ℤ`
bounds a disc in its cell, so its class in the skein algebra is a scalar
(`Skein.Punctured.pClass_of_no_wall`).  The class of a system of disjoint curves is the product
of the classes of its curves, so the class of a system of curves none of which meets a wall is a
scalar as well.

## Main results

* `Skein.Punctured.pClass_mem_span_one_of_no_wall`: the class of a system of lifted curves which
  meet no wall is a multiple of the unit.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **Systems of curves in cells.**  The class of a system of lifted curves none of which meets
a wall is a multiple of the unit: each curve bounds a disc in its cell, and the class of the
system is the product of the classes of its curves. -/
theorem pClass_mem_span_one_of_no_wall {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ)
    (hw : ∀ i s, ¬ IsWall (γ i) s) :
    pClass o' R A γ ∈ Submodule.span R {(1 : SkeinAlgebra o' R A)} := by
  induction n with
  | zero =>
    rw [pClass_of_isEmpty]
    exact Submodule.subset_span rfl
  | succ n ih =>
    obtain ⟨w, hloop⟩ := hγ.1 0
    obtain ⟨r, hr⟩ := pClass_of_no_wall o' R A hloop (hw 0)
    obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1
      (ih (hγ.comp Fin.succAbove_right_injective) fun j s => hw ((0 : Fin (n + 1)).succAbove j) s)
    rw [pClass_succAbove o' R A hγ 0, hr, ← hr', smul_mul_smul_comm, mul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end Skein.Punctured
