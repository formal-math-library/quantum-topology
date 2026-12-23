import Canon.Lemmas.PrTensor.CompositeExistence
import Canon.Lemmas.PrTensor.CompositeUniqueness

/-!
# The tensor category of a composite of central algebras

An official composite `PrTensor.CentralAlg.Composite C D E` presents `E` by a universal balanced
functor `C × D → E` that is monoidal for the componentwise tensor product. The proofs put a tensor
product on an arbitrary relative Deligne–Kelly tensor product of `C` and `D`. The tensor category
that they get underlies a composite, and it is that of every composite up to monoidal equivalence.
-/

universe u

namespace Published3.Links.CompositeTensCat

open CategoryTheory PrTensor PrTensor.CentralAlg

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
  {D : CentralAlg A₂ A₃} {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {b : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier P}
  (hb : IsRelativeDeligneKellyProduct k b)

/-- The tensor category on a relative tensor product of `C` and `D` underlies a composite of
them. -/
theorem exists_composite :
    ∃ E : CentralAlg A₁ A₃, E.toTensCat = compositeTensCat hb ∧ Nonempty (Composite C D E) :=
  ⟨compositeCentralAlg hb, rfl, ⟨compositeOfUniversal hb⟩⟩

/-- The tensor category of every composite of `C` and `D` is equivalent to the tensor category on
a relative tensor product of them, compatibly with the universal balanced functors. -/
theorem exists_monoidal_equivalence {E : CentralAlg A₁ A₃} (c : Composite C D E) :
    ∃ F : (compositeTensCat hb).carrier ⥤ E.carrier,
      F.IsEquivalence ∧ IsCocontinuousLinear k F ∧ Nonempty F.Monoidal ∧
        Nonempty (Functor.uncurry.obj b.functor ⋙ F ≅
          Functor.uncurry.obj c.balanced.functor) := by
  obtain ⟨F, hF, he, hc, ⟨θ, -⟩, -⟩ := (compositeOfUniversal hb).exists_monoidal_equivalence c
  exact ⟨F, he, hc, ⟨hF⟩, ⟨θ⟩⟩

end Published3.Links.CompositeTensCat
