import Canon.Lemmas.Subfactor.InnerProductBimoduleTensor
import Canon.TensorCat.Unitary

/-!
# Unitary lifts of a functor to bimodules

Let `A` be a complex algebra with an involution, `D` a monoidal category with a dagger and `Φ` a
monoidal functor from `D` to the bimodules over `A`. A unitary lift of `Φ` is a choice of an
inner product with a finite frame on every bimodule `Φ d` for which `Φ` is a unitary monoidal
functor: `Φ (g†)` is the adjoint of `Φ g`, and the structure maps `Φ c ⊗ Φ d ⟶ Φ (c ⊗ d)` and
`A ⟶ Φ 𝟙` preserve the inner products. With a unitary lift, `Φ` factors through the category of
bimodules with inner products by a unitary monoidal functor.

## Main definitions

* `Subfactor.UnitaryLift Φ`: a unitary lift of the monoidal functor `Φ`.
-/

open CategoryTheory MonoidalCategory

universe v₁ u₁ u

namespace Subfactor

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [TensorCat.DaggerCategory D] {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
  (Φ : D ⥤ BimodCatB ℂ A) [Φ.Monoidal]

/-- A unitary lift of a monoidal functor `Φ` from a monoidal category with a dagger to the
bimodules over an algebra `A` with an involution: inner products with values in `A` on the
bimodules `Φ d` such that `Φ (g†)` is the adjoint of `Φ g`, and the structure maps
`Φ c ⊗ Φ d ⟶ Φ (c ⊗ d)` and `A ⟶ Φ 𝟙` preserve the inner products. -/
structure UnitaryLift where
  /-- The inner product of `Φ d`. -/
  form : ∀ d : D, BimodPairing (Φ.obj d).toModuleCat
  map_dagger : ∀ {c d : D} (g : c ⟶ d) (y : Φ.obj d) (x : Φ.obj c),
    form c ((Φ.map (TensorCat.DaggerCategory.dagger g)).hom y) x = form d y ((Φ.map g).hom x)
  μ_isometry : ∀ (c d : D) (s t : bimodTensor (Φ.obj c) (Φ.obj d)),
    form (c ⊗ d) ((Functor.LaxMonoidal.μ Φ c d).hom s) ((Functor.LaxMonoidal.μ Φ c d).hom t) =
      BimodPairing.tensor (form c) (form d) s t
  ε_isometry : ∀ s t : regularBimod ℂ A,
    form (𝟙_ D) ((Functor.LaxMonoidal.ε Φ).hom s) ((Functor.LaxMonoidal.ε Φ).hom t) =
      BimodPairing.unit A s t

end Subfactor
