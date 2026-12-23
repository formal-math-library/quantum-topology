import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.MuegerCentre
import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Category.SuperVector
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Lemmas.Category.Unitary.Positive

/-!
# A super-modular category inside a unitary modular category with a self-dual odd object

For a category `B` whose Müger centre is super vector spaces, an odd ambient consists of a unitary
modular category containing `B` and a simple object `odd` of it on which the fermion has monodromy
`-1`, which is not fixed by the fermion and whose dual is itself or its product with the fermion.
The extension of `B` by the orbit of `odd` is a minimal modular extension.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable (B : Type u) [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- A unitary modular category containing `B`, with an odd simple object that is self-dual up to
the fermion and not fixed by it. -/
structure OddAmbient where
  /-- The objects of the modular category. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear ℂ carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear ℂ carrier]
  [rigid : RigidCategory carrier]
  [braided : BraidedCategory carrier]
  [ribbon : RibbonCategory carrier]
  [isModular : IsModularCategory ℂ carrier]
  /-- The dagger. -/
  unitary : UnitaryStructure carrier
  isPositiveDefinite : unitary.toMonoidalUnitaryStructure.IsPositiveDefinite
  hasPositiveDimensions : HasPositiveDimensions carrier
  /-- The embedding of `B`. -/
  incl : B ⥤ carrier
  [inclBraided : incl.Braided]
  [inclAdditive : incl.Additive]
  [inclLinear : incl.Linear ℂ]
  [inclFull : incl.Full]
  [inclFaithful : incl.Faithful]
  /-- The fermion of `B`. -/
  fermion : B
  isFermion_fermion : IsFermion fermion
  muegerCentre_fermion : muegerCentre B fermion
  eq_or_of_muegerCentre : ∀ b : B, Simple b → muegerCentre B b →
    Nonempty (b ≅ 𝟙_ B) ∨ Nonempty (b ≅ fermion)
  /-- The odd object. -/
  odd : carrier
  simple_odd : Simple odd
  monodromy_odd : (β_ odd (incl.obj fermion)).hom ≫ (β_ (incl.obj fermion) odd).hom =
    -𝟙 (odd ⊗ incl.obj fermion)
  not_iso_odd : ¬ Nonempty (odd ⊗ incl.obj fermion ≅ odd)
  dual_odd : Nonempty ((oddᘁ : carrier) ≅ odd) ∨
    Nonempty ((oddᘁ : carrier) ≅ odd ⊗ incl.obj fermion)

namespace OddAmbient

variable {B} (A : OddAmbient B)

noncomputable instance : Category.{v} A.carrier :=
  A.category

noncomputable instance : Abelian A.carrier :=
  A.abelian

noncomputable instance : Linear ℂ A.carrier :=
  A.linear

noncomputable instance : MonoidalCategory A.carrier :=
  A.monoidal

instance : MonoidalPreadditive A.carrier :=
  A.monoidalPreadditive

instance : MonoidalLinear ℂ A.carrier :=
  A.monoidalLinear

noncomputable instance : RigidCategory A.carrier :=
  A.rigid

noncomputable instance : BraidedCategory A.carrier :=
  A.braided

noncomputable instance : RibbonCategory A.carrier :=
  A.ribbon

instance : IsModularCategory ℂ A.carrier :=
  A.isModular

noncomputable instance : A.incl.Braided :=
  A.inclBraided

instance : A.incl.Additive :=
  A.inclAdditive

instance : A.incl.Linear ℂ :=
  A.inclLinear

instance : A.incl.Full :=
  A.inclFull

instance : A.incl.Faithful :=
  A.inclFaithful

instance : Simple A.odd :=
  A.simple_odd

end OddAmbient

end Canon
