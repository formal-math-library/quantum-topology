/-
Every relative Deligne–Kelly tensor product of two central algebras is their composite.
-/
import Canon.Lemmas.PrTensor.CompositeCentral
import Canon.PrTensor.RelativeProduct

/-!
# Existence of composites of central algebras

For an `A₁`–`A₂`-central algebra `C`, an `A₂`–`A₃`-central algebra `D` and a universal
balanced functor `b : C × D → P`, the category `P` carries a structure of
`A₁`–`A₃`-central algebra (`PrTensor.CentralAlg.compositeCentralAlg`) that is a composite of
`C` and `D` through `b` (`compositeOfUniversal`). Hence a composite exists whenever the
relative Deligne–Kelly tensor product exists (`exists_composite`).
-/

universe u

namespace PrTensor

open CategoryTheory MonoidalCategory

namespace CentralAlg

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
  {D : CentralAlg A₂ A₃}

section

variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {b : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier P}
  (hb : IsRelativeDeligneKellyProduct k b)

/-- The tensor category on a relative tensor product of the central algebras. -/
noncomputable def compositeTensCat : TensCat k :=
  (ProductTensor.ofUniversal b hb).toTensCat hb

/-- The universal balanced functor, with values in the tensor category. -/
noncomputable abbrev compositeBalanced :
    TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier (compositeTensCat hb).carrier :=
  b

/-- The monoidal structure on the universal balanced functor. -/
@[instance_reducible]
noncomputable def compositeMonoidal :
    (Functor.uncurry.obj (compositeBalanced hb).functor).Monoidal :=
  (ProductTensor.ofUniversal b hb).monoidalUncurry hb

attribute [local instance] compositeMonoidal

/-- The universal balanced functor is a monoidal presentation. -/
theorem monoidalPresentation : MonoidalPresentation (compositeBalanced hb) where
  isUniversal := hb
  balancing_left := (ProductTensor.ofUniversal b hb).balancing
  balancing_right := (ProductTensor.ofUniversal b hb).balancing'

/-- The central algebra on a relative tensor product of two central algebras. -/
noncomputable def compositeCentralAlg : CentralAlg A₁ A₃ :=
  (monoidalPresentation hb).toCentralAlg

/-- It is a composite of the two central algebras, with the given universal balanced
functor. -/
noncomputable def compositeOfUniversal : Composite C D (compositeCentralAlg hb) :=
  (monoidalPresentation hb).toComposite

end

/-- A composite of two central algebras exists on every relative Deligne–Kelly tensor
product. -/
theorem exists_composite
    (P : RelativeDeligneKellyProduct k A₂.carrier C.carrier D.carrier) :
    ∃ E : CentralAlg A₁ A₃, E.carrier = P.carrier ∧ Nonempty (Composite C D E) :=
  ⟨compositeCentralAlg P.isUniversal, rfl, ⟨compositeOfUniversal P.isUniversal⟩⟩

end CentralAlg

end PrTensor
