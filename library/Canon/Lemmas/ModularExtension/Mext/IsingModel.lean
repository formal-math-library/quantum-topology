import Canon.Lemmas.ModularExtension.Mext.Universe
import Canon.Lemmas.ModularExtension.Sixteen.CentralChargeOfInvariant
import Canon.Lemmas.ModularExtension.Sixteen.ClassProduct
import Canon.Lemmas.ModularExtension.Sixteen.InvariantTransport
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A minimal extension of super vector spaces with a primitive sixteenth root as central charge

The standard modular extension of `sVec` with braiding invariant `ζ = exp(2πi/16)`, an Ising
category, has a model in any universes: a unitary modular category `I` and a minimal extension
`sVec ⥤ I` whose braiding invariant, hence whose multiplicative central charge for every ribbon
structure of positive dimensions, is `ζ`.

* `TensorCat.Mext.exists_isingModel`: the model.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **An Ising extension of `sVec` in any universes.**  There is a primitive sixteenth root of
unity `ζ` and, with objects in `Type u` and morphisms in `Type v`, a unitary modular category
`I` and a minimal extension `j : sVec ⥤ I` whose braiding invariant is `ζ`; the multiplicative
central charge of `I` is `ζ` for every choice of duals and every ribbon structure that gives every
simple object a positive dimension. -/
theorem Mext.exists_isingModel :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ 16 ∧
      ∃ (I : Type u) (_ : Category.{v} I) (_ : Preadditive I) (_ : Linear ℂ I)
        (_ : MonoidalCategory I) (_ : BraidedCategory I) (_ : IsFusion ℂ I)
        (_ : DaggerCategory I) (_ : IsUnitaryModular I) (j : SVec.1 ⥤ I) (_ : j.Braided),
        IsMinimalExtension j ∧ Sixteen.IsInvariant j ζ ∧
          ∀ [RightRigidCategory I] (θ : 𝟭 I ≅ 𝟭 I), IsPositiveTwist (RingHom.id ℂ) θ →
            centralCharge (RingHom.id ℂ) θ = ζ := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (16 : ℕ))) 16 :=
    Complex.isPrimitiveRoot_exp 16 (by norm_num)
  let ξ : {ξ : ℂ // ξ ^ 16 = 1} := ⟨_, hζ.pow_eq_one⟩
  obtain ⟨I, i1, i2, i3, i4, i5, i6, i7, i8, j, i9, hminI, heq⟩ :=
    (Sixteen.std ξ).isMinimalExtension.exists_unitaryModular_model.{v}
  have hinv : Sixteen.IsInvariant j ξ.1 :=
    (Sixteen.isInvariant_std ξ).of_isEquivalentExtension heq.symm
  exact ⟨_, hζ, I, i1, i2, i3, i4, i5, i6, i7, i8, j, i9, hminI, hinv,
    fun θ hθ => hminI.centralCharge_eq_of_isPositiveTwist hθ hinv⟩

end TensorCat
