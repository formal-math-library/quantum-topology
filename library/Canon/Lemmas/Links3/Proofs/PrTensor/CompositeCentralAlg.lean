/-
The central algebra on a relative Deligne–Kelly product is the composite of central algebras.
-/
import Canon.Lemmas.PrTensor.CompositeExistence
import Canon.Lemmas.PrTensor.CompositeUniqueness

/-!
# The composite of two central algebras

The proofs put a central algebra on a relative Deligne–Kelly tensor product of two central algebras
`C` and `D`.  It is an official composite of `C` and `D`, with the given functor `(c, d) ↦ c ⊠ d`,
and every official composite is equivalent to it as a central algebra.

## Main results

* `Published3.Links.CompositeCentralAlg.exists_composite`: it is a composite.
* `Published3.Links.CompositeCentralAlg.exists_monoidal_equivalence`: every composite is equivalent
  to it.
-/

universe u

namespace Published3.Links.CompositeCentralAlg

open CategoryTheory MonoidalCategory PrTensor PrTensor.CentralAlg
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
attribute [local instance] Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
  {D : CentralAlg A₂ A₃} {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {b : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier P}
  (hb : IsRelativeDeligneKellyProduct k b)

/-- The central algebra of the proofs on a relative product is a composite, with the given functor
`(c, d) ↦ c ⊠ d`. -/
theorem exists_composite :
    ∃ c : Composite C D (compositeCentralAlg hb), c.balanced = compositeBalanced hb :=
  ⟨compositeOfUniversal hb, rfl⟩

/-- Every composite `E` of `C` and `D` is equivalent to the central algebra of the proofs: there is
a cocontinuous linear monoidal equivalence that carries `c ⊠ d` to `c ⊠ d`, monoidally and
compatibly with the balancings, and the central functor to that of `E`, monoidally and compatibly
with the half-braidings. -/
theorem exists_monoidal_equivalence {E : CentralAlg A₁ A₃} (c : Composite C D E) :
    ∃ (F : (compositeCentralAlg hb).carrier ⥤ E.carrier) (_ : F.Monoidal),
      F.IsEquivalence ∧ IsCocontinuousLinear k F ∧
      (∃ θ : Functor.uncurry.obj (compositeOfUniversal hb).balanced.functor ⋙ F ≅
          Functor.uncurry.obj c.balanced.functor,
        NatTrans.IsMonoidal θ.hom ∧
        ∀ (x : C.carrier) (a : A₂.carrier) (y : D.carrier),
          F.map ((compositeOfUniversal hb).balanced.balancing x a y).hom ≫
              θ.hom.app (x, a ⊙ₗ y) =
            θ.hom.app (x ⊙ᵣ a, y) ≫ (c.balanced.balancing x a y).hom) ∧
      ∃ e : ((compositeCentralAlg hb).functor ⋙ Center.forget _) ⋙ F ≅
          E.functor ⋙ Center.forget E.carrier,
        NatTrans.IsMonoidal e.hom ∧
        ∀ (p : A₁.carrier × A₃.bop.carrier) (q : (compositeCentralAlg hb).carrier),
          e.hom.app p ▷ F.obj q ≫ ((E.functor.obj p).2.β (F.obj q)).hom =
            μ F ((compositeCentralAlg hb).functor.obj p).1 q ≫
              F.map (((compositeCentralAlg hb).functor.obj p).2.β q).hom ≫
                δ F q ((compositeCentralAlg hb).functor.obj p).1 ≫ F.obj q ◁ e.hom.app p :=
  (compositeOfUniversal hb).exists_monoidal_equivalence c

end Published3.Links.CompositeCentralAlg
