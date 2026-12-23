/-
Finite braid group images for the metaplectic anyons of `SO(m)₂`, `m` odd: statement.
-/
import Canon.BraidRep.HomRep
import Canon.Metaplectic.FusionRules
import Canon.TensorCat.FPdim
import Canon.Tilting.QuantumGroupRibbon
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Braiding the metaplectic anyons is not universal

For `m = 2r + 1` the category `SO(m)₂` is the category of the quantum group of type `B_r` (for
`r = 1` this is type `A₁`) at `q = exp(πi/(2m))`, with the braiding of the R-matrix.  Its Cartan
datum has the transpose of Mathlib's `CartanMatrix.B r` as Cartan matrix, and symmetrisers `2`
for the long simple roots and `1` for the short one, the last.

* `Metaplectic.finite_braidGroup_image_metaplecticAnyons`: the simple objects of `SO(m)₂`, and
  the finiteness of the braid group images of the two of dimension `√m`.
-/

open CategoryTheory MonoidalCategory

namespace Metaplectic

open QuantumGroup Tilting TensorCat

/-- **The metaplectic anyons of `SO(m)₂` have finite braid group images, so braiding them is not
universal.**  Let `m = 2r + 1 ≥ 3`, let `C` be the Cartan datum of `so(m)` (type `B_r`) and let
`q = exp(πi/(2m))`, written as `q = s ^ D` with `D` the Cartan determinant.  The category of the
quantum group at `q`, with the braiding of the R-matrix, has the following properties.

* Its simple objects are, up to isomorphism and without repetition, the unit, an invertible
  object `Z`, `r` objects `Y i` of dimension `2` and two objects `X 0`, `X 1` of dimension `√m`,
  the metaplectic anyons.
* For `W` either of these two anyons, every `n ≥ 1` and every simple object `A`, the image of the
  braid group `B_n` acting on `Hom(A, W^{⊗n})` is a finite group.
* On an irreducible subrepresentation `V` of dimension `d ≥ 2` the braid group acts by unitary
  matrices in some basis, and in every such basis the closure of its image in `U(d)` is finite
  and so does not contain `SU(d)`.

Catalogue: qt-thm-w-finite-braid-group-images-for-the-metaplectic-an
Convention: dimensions are Frobenius–Perron dimensions, which in the unitary category are the quantum dimensions; unitarity on a subrepresentation refers to any inner product that the braid group preserves, so covers the one of the unitary structure.
First proved or stated (we believe): Rowell, Wenzl (2014), SO(N)_2 braid group representations are Gaussian. -/
theorem finite_braidGroup_image_metaplecticAnyons (r : ℕ) (hr : 1 ≤ r)
    (C : CartanDatum (Fin r))
    (hC : C.cartan = (CartanMatrix.B r).transpose)
    (hd : ∀ i, C.d i = if i.val + 1 = r then 1 else 2) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * (2 * r + 1) * C.index))) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C s θ ∧
      ∃ L : Label (2 * r + 1) (odd_two_mul_add_one r) → quantumGroupCategory C (s ^ C.index),
        (∀ a, Simple (L a)) ∧
        (∀ a b, Nonempty (L a ≅ L b) → a = b) ∧
        (∀ S : quantumGroupCategory C (s ^ C.index), Simple S → ∃ a, Nonempty (S ≅ L a)) ∧
        Nonempty (L .one ≅ 𝟙_ (quantumGroupCategory C (s ^ C.index))) ∧
        Nonempty (L .Z ⊗ L .Z ≅ 𝟙_ (quantumGroupCategory C (s ^ C.index))) ∧
        (∀ a, a ≠ .one → a ≠ .Z → (∀ x : Fin 2, a ≠ .X x) → FPdim (L a) = 2) ∧
        (∀ x : Fin 2, FPdim (L (.X x)) = Real.sqrt (2 * r + 1)) ∧
        ∀ (x : Fin 2) (n : ℕ), 1 ≤ n → ∀ A : quantumGroupCategory C (s ^ C.index), Simple A →
          (Set.range (BraidRep.homRep ℂ A (L (.X x)) n)).Finite ∧
          ∀ V : Subrepresentation (BraidRep.homRep ℂ A (L (.X x)) n),
            V.toRepresentation.IsIrreducible → ∀ d : ℕ, 2 ≤ d →
              Module.finrank ℂ V.toSubmodule = d →
              (∃ b : Module.Basis (Fin d) ℂ V.toSubmodule, ∀ β,
                LinearMap.toMatrix b b (V.toRepresentation β) ∈
                  Matrix.unitaryGroup (Fin d) ℂ) ∧
              ∀ b : Module.Basis (Fin d) ℂ V.toSubmodule,
                (∀ β, LinearMap.toMatrix b b (V.toRepresentation β) ∈
                  Matrix.unitaryGroup (Fin d) ℂ) →
                (closure (Set.range fun β =>
                    LinearMap.toMatrix b b (V.toRepresentation β))).Finite ∧
                  ¬ (↑(Matrix.specialUnitaryGroup (Fin d) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ)) ⊆
                    closure (Set.range fun β =>
                      LinearMap.toMatrix b b (V.toRepresentation β)) :=
  sorry

end Metaplectic
