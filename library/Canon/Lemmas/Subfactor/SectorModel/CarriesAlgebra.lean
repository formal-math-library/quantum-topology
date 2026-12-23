import Canon.Subfactor.EvenPartAlgebra
import Canon.TensorCat.Basic

/-!
# A functor to bimodules that carries an algebra to the large factor

For von Neumann algebras `N` and `R` on one Hilbert space, the algebra `R` is a monoid object
in the bimodules over `N`, the subalgebra of the elements of `R` that lie in `N`.  This file
states the hypothesis that a monoidal functor `Φ` from a fusion category `D` to these bimodules
carries an algebra object `a` of `D` to the algebra `R`: the model-independent end of the
construction of a subfactor from a module category identifies `D` with the even part of
`N ≤ R` under this hypothesis.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v₁ u₁

namespace Subfactor

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [IsFusion ℂ D] (a : D) [MonObj a]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N R : VonNeumannAlgebra H)
  (Φ : D ⥤ BimodCatB ℂ (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra))
  [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]

/-- The hypothesis "`Φ` carries the algebra `a` to the algebra `R`": an isomorphism of bimodules
`Φ a ≅ R` that carries the image of the unit and of the multiplication of `a` to those of `R`. -/
def CarriesAlgebra : Prop :=
  ∃ e : Φ.obj a ≅ inclusionBimodule (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra),
    Functor.LaxMonoidal.ε Φ ≫ Φ.map (MonObj.one : 𝟙_ D ⟶ a) ≫ e.hom =
        inclusionBimodule.unit (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra) ∧
      Functor.LaxMonoidal.μ Φ a a ≫ Φ.map (MonObj.mul : a ⊗ a ⟶ a) ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫
          inclusionBimodule.mul (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra)

end Subfactor
