import Canon.Subfactor.BimodCat
import Canon.Lemmas.Subfactor.BimoduleTwist
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# The bimodule of a crossed product by an automorphism of order two, in the tensor category

Let `N ≤ M` be subalgebras of a complex algebra, with `N` a simple ring with trivial centraliser
in `M`, and let `u` be a unit of `M` outside `N` that normalises `N`, with `M = N + N u`. In the
tensor category of bimodules over `N` the bimodule `M` is the direct sum of the unit object and
of an object `X` that is not isomorphic to the unit object, with `X ⊗ X` isomorphic to the unit
object. The object `X` is the regular bimodule of `N` with the right action twisted by the
conjugation by `u`; the facts are those of `Canon.Lemmas.Subfactor.BimoduleTwist`.

## Main results

* `Subfactor.BimodCatB.biprodIsoProd`: the direct sum of two bimodules is the bimodule on the
  product of their underlying modules.
* `Subfactor.BimodCatB.exists_of_normalizing_unit`: the statement above.
-/

namespace Subfactor

open CategoryTheory TensorProduct MulOpposite MonoidalCategory Limits

universe w u

/-- The direct sum of two bimodules over `A` is the bimodule on the product of the underlying
modules over the enveloping algebra. -/
noncomputable def BimodCatB.biprodIsoProd {k : Type w} [CommRing k] {A : Type u} [Ring A]
    [Algebra k A] (X Y : BimodCatB k A) :
    (X ⊞ Y : BimodCatB k A) ≅ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (X × Y) :=
  IsLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit X Y)
    (ModuleCat.binaryProductLimitCone X.toModuleCat Y.toModuleCat).isLimit

variable {B : Type u} [Ring B] [Algebra ℂ B]

/-- The bimodule of a crossed product by an automorphism of order two, in the tensor category of
bimodules. Let `N ≤ M` be subalgebras of a complex algebra, with `N` a simple ring with trivial
centraliser in `M`, and let `u` be a unit of `M` outside `N` that normalises `N`, with
`M = N + N u`. Then the bimodule `M` over `N` is the direct sum of the unit object and of an
object `X` that is not isomorphic to the unit object, and `X ⊗ X` is isomorphic to the unit
object. -/
theorem BimodCatB.exists_of_normalizing_unit {N M : Subalgebra ℂ B} (h : N ≤ M)
    (hN : IsSimpleRing ↥(Subalgebra.comap M.val N)) (u : (↥M)ˣ)
    (hu : ∀ n ∈ Subalgebra.comap M.val N, ↑u * n * ↑u⁻¹ ∈ Subalgebra.comap M.val N)
    (hu' : ∀ n ∈ Subalgebra.comap M.val N, ↑u⁻¹ * n * ↑u ∈ Subalgebra.comap M.val N)
    (hdec : ∀ m : ↥M, ∃ a ∈ Subalgebra.comap M.val N, ∃ b ∈ Subalgebra.comap M.val N,
      m = a + b * ↑u)
    (hnot : (↑u : ↥M) ∉ Subalgebra.comap M.val N)
    (hcent : ∀ m : ↥M, (∀ n ∈ Subalgebra.comap M.val N, m * n = n * m) →
      ∃ c : ℂ, m = c • (1 : ↥M)) :
    ∃ X : BimodCatB ℂ ↥N,
      Nonempty (𝟙_ (BimodCatB ℂ ↥N) ⊞ X ≅
        algBimod (Subalgebra.inclusion h) (Subalgebra.inclusion h)) ∧
      IsEmpty (X ≅ 𝟙_ (BimodCatB ℂ ↥N)) ∧
      Nonempty ((X ⊗ X : BimodCatB ℂ ↥N) ≅ 𝟙_ (BimodCatB ℂ ↥N)) := by
  obtain ⟨θ, -, ⟨e1⟩, e2, e3⟩ := exists_twisted_of_normalizing_unit h hN u hu hu' hdec hnot hcent
  exact ⟨algBimod (AlgHom.id ℂ ↥N) θ,
    ⟨BimodCatB.biprodIsoProd (𝟙_ (BimodCatB ℂ ↥N)) (algBimod (AlgHom.id ℂ ↥N) θ) ≪≫ e1.symm⟩,
    e2, e3⟩

end Subfactor
