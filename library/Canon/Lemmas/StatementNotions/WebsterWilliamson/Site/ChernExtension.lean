import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantFibres
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CoordinateClass

/-!
# The Kummer sequence with constant ends

The Kummer sequence of a line bundle without its zero section, over the base, has constant sheaves
at its ends: the roots of unity and the multiples of the Kummer class of the coordinate. Its class
is the Chern class of the line bundle.

## Main definitions

* `WebsterWilliamson.QuotientStack.Character.constantRoots`: locally constant functions as roots of
  unity.
* `WebsterWilliamson.QuotientStack.Character.chernExtension`: the sequence of four terms.
-/

open CategoryTheory StatementNotions.EtaleCohomology Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack.Character

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] (χ : Character S) (J : UnitsResolution.{0, 0} k) (ℓ : ℕ)
  [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The locally constant functions as roots of unity on the line bundle without its zero section. -/
def constantRoots (b : ℤ) : constantSheaf F ℓ ∅ b ⟶ (adjointSections ℤ_[ℓ] χ.adjunction).obj
    (torsionCycles χ.puncture F ∅ ((isUnit_natCard k ℓ).unit ^ (1 - b)) J.toFlasqueComplex 0) :=
  (adjointSectionsAdjunction ℤ_[ℓ] χ.adjunction).homEquiv _ _
    ((constantIso F χ.isSmooth_projection ℓ b).hom ≫ inv (cocycleFunction F ℓ ∅ J b))

instance (b : ℤ) : IsIso (χ.constantRoots (F := F) J ℓ b) := by
  have : IsIso ((adjointSectionsAdjunction ℤ_[ℓ] χ.adjunction).unit.app
    (constantSheaf F ℓ ∅ b)) := χ.isIso_unit_locallyConstantSheaf _ _ _
  rw [constantRoots, Adjunction.homEquiv_unit]
  infer_instance

instance (b : ℤ) : IsIso (((adjointSectionsAdjunction ℤ_[ℓ] χ.adjunction).homEquiv _ _).symm
    (χ.constantRoots (F := F) J ℓ b)) := by
  rw [constantRoots, Equiv.symm_apply_apply]
  infer_instance

variable {b b' : ℤ} (h : b + 1 = b')

/-- The constant sheaf is the quotient in the Kummer sequence. -/
def kummerIso : constantSheaf F ℓ ∅ b ≅
    χ.kummerQuotient F ((isUnit_natCard k ℓ).unit ^ (1 - b')) J :=
  asIso (χ.kummerHom J ℓ (congrArg _ (by rw [← h]; ring)))

variable (F) in
/-- The sequence of four terms with the Chern class of the character. -/
def chernExtension : TwoExtension (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ b) (constantSheaf F ℓ ∅ b') :=
  (TwoExtension.direct (adjointSectionsAdjunction ℤ_[ℓ] χ.adjunction) (shortExact_torsionCycles
    χ.puncture F ∅ ((isUnit_natCard k ℓ).unit ^ (1 - b')) J 0)).ofIso (χ.kummerIso J ℓ h)
      (asIso (χ.constantRoots J ℓ b'))

end WebsterWilliamson.QuotientStack.Character
