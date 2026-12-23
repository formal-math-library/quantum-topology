import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.MuegerCentre
import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Category.SuperVector
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Lemmas.Category.Braided.Equivalence
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Basic

/-!
# Minimal modular extensions

A minimal modular extension of a braided category `B` is a modular category containing `B` in
which `B` is the centralizer of the Müger centre of `B`. Two extensions are equivalent when a
braided linear equivalence between them carries one inclusion to the other up to monoidal
isomorphism. A super-modular category is a unitary pre-modular category with super vector spaces
as its Müger centre.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable (B : Type u) [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- A super-modular category: a pre-modular category which is unitary, carries the spherical
structure with positive dimensions, and has super vector spaces as its Müger centre.


-/
def IsSuperModular [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B]
    [RibbonCategory B] : Prop :=
  IsFusionCategory ℂ B ∧ IsUnitary B ∧ HasPositiveDimensions B ∧ HasSuperVectorMuegerCentre B

/-- A minimal modular extension of a braided category `B`: a modular category, with or without a
unitary structure, and a braided, fully faithful, linear functor from `B` to it, such that the
objects centralizing the image of the Müger centre of `B` are exactly those in the image of `B`.


-/
structure MinimalModularExtension where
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
  /-- The embedding of `B`. -/
  incl : B ⥤ carrier
  [inclBraided : incl.Braided]
  [inclAdditive : incl.Additive]
  [inclLinear : incl.Linear ℂ]
  [inclFull : incl.Full]
  [inclFaithful : incl.Faithful]
  /-- The extension is minimal: the centralizer of the image of the Müger centre is the image. -/
  centralizer_eq : centralizer ((muegerCentre B).map incl) = incl.essImage

namespace MinimalModularExtension

variable {B}

noncomputable instance (M : MinimalModularExtension B) : Category.{v} M.carrier :=
  M.category

noncomputable instance (M : MinimalModularExtension B) : Abelian M.carrier :=
  M.abelian

noncomputable instance (M : MinimalModularExtension B) : Linear ℂ M.carrier :=
  M.linear

noncomputable instance (M : MinimalModularExtension B) : MonoidalCategory M.carrier :=
  M.monoidal

instance (M : MinimalModularExtension B) : MonoidalPreadditive M.carrier :=
  M.monoidalPreadditive

instance (M : MinimalModularExtension B) : MonoidalLinear ℂ M.carrier :=
  M.monoidalLinear

noncomputable instance (M : MinimalModularExtension B) : RigidCategory M.carrier :=
  M.rigid

noncomputable instance (M : MinimalModularExtension B) : BraidedCategory M.carrier :=
  M.braided

instance (M : MinimalModularExtension B) : IsFusionCategory ℂ M.carrier :=
  M.isModular.toIsFusionCategory

noncomputable instance (M : MinimalModularExtension B) : M.incl.Braided :=
  M.inclBraided

instance (M : MinimalModularExtension B) : M.incl.Additive :=
  M.inclAdditive

instance (M : MinimalModularExtension B) : M.incl.Linear ℂ :=
  M.inclLinear

instance (M : MinimalModularExtension B) : M.incl.Full :=
  M.inclFull

instance (M : MinimalModularExtension B) : M.incl.Faithful :=
  M.inclFaithful

/-- Two minimal modular extensions of `B` are equivalent if a `ℂ`-linear braided monoidal
equivalence between them carries the one embedding of `B` to the other, up to a monoidal natural
isomorphism.


-/
def IsEquivalent (M N : MinimalModularExtension B) : Prop :=
  ∃ (F : M.carrier ⥤ N.carrier) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ)
    (_ : F.IsEquivalence) (i : M.incl ⋙ F ≅ N.incl), NatTrans.IsMonoidal i.hom

theorem IsEquivalent.refl (M : MinimalModularExtension B) : IsEquivalent M M :=
  ⟨𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance, M.incl.rightUnitor,
    inferInstance⟩

theorem IsEquivalent.symm {M N : MinimalModularExtension B} (h : IsEquivalent M N) :
    IsEquivalent N M := by
  obtain ⟨F, _, _, _, _, i, _⟩ := h
  exact exists_braidedEquivalenceUnder_symm ℂ F i

theorem IsEquivalent.trans {M N P : MinimalModularExtension B} (h : IsEquivalent M N)
    (h' : IsEquivalent N P) : IsEquivalent M P := by
  obtain ⟨F, _, _, _, _, i, _⟩ := h
  obtain ⟨G, _, _, _, _, j, _⟩ := h'
  exact exists_braidedEquivalenceUnder_trans ℂ F i G j

/-- The extension is unitary: its category is unitary and its simple objects have positive
dimensions.


-/
def IsUnitaryExtension (M : MinimalModularExtension B) : Prop :=
  letI := M.ribbon
  IsUnitary M.carrier ∧ HasPositiveDimensions M.carrier

/-- Equivalence of unitary minimal modular extensions as a setoid. -/
instance unitarySetoid : Setoid {M : MinimalModularExtension B // M.IsUnitaryExtension} where
  r M N := IsEquivalent M.1 N.1
  iseqv := ⟨fun M => .refl M.1, fun h => h.symm, fun h h' => h.trans h'⟩

end MinimalModularExtension

/-- The set of unitary minimal modular extensions of `B` up to equivalence.


-/
def UnitaryMext : Type _ :=
  Quotient (MinimalModularExtension.unitarySetoid (B := B))

end Canon
