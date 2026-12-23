import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RegularCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LociExact

/-!
# Sheaves on the common zeros of semi-invariant functions

Semi-invariant functions on a quotient stack are given. Every finite set of them has a closed
substack of common zeros. The constant sheaves on these substacks, and the functions on them with
values in the group ring of the Weil group, are families of sheaves. The inverse image under a
smooth map is the family for the composite functions.

## Main definitions

* `WebsterWilliamson.regularFunctor`: the functions with values in the group ring.
* `WebsterWilliamson.regularFrobenius`: the Frobenius automorphism of these functions.
* `WebsterWilliamson.constantFunctor`: the constant sheaves.
* `WebsterWilliamson.inverseImageIso`: the inverse image of the locally constant functions.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k}

variable (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {κ : Type}

/-- The sets of semi-invariant functions that belong to finite sets of indices. -/
def semiInvariantSets (c : κ → SemiInvariant S) : Finset κ ⥤ Set (SemiInvariant S) :=
  Monotone.functor (f := fun J ↦ c '' J) fun _ _ h ↦ Set.image_mono (Finset.coe_subset.2 h)

section Values

variable {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)

/-- The endomorphism `θ` of the values, as an endomorphism of the locally constant functions on all
closed substacks. -/
def valueEndFunctor :
    locallyConstantFunctor (S := S) F M θ ⟶ locallyConstantFunctor F M θ where
  app Z := valueEnd F θ Z
  naturality _ _ _ := rfl

variable {F} {φ : Map S T} (hφ : φ.IsSmooth)

/-- The zeros of semi-invariant functions and of their composites with a smooth map. -/
theorem locus_chartMap (c : κ → SemiInvariant T) (J : Finset κ) (p : Chart S F) :
    ((chartMap hφ).obj p).locus (c '' J) = p.locus ((fun i ↦ (c i).pullback φ) '' J) := by
  ext P
  constructor <;> rintro h _ ⟨i, hi, rfl⟩ <;> exact h _ ⟨i, hi, rfl⟩

/-- The inverse image of the locally constant functions on the common zeros of semi-invariant
functions. -/
def inverseImageIso (c : κ → SemiInvariant T) :
    (semiInvariantSets c ⋙ locallyConstantFunctor F M θ) ⋙ inverseImage hφ R ≅
      semiInvariantSets (fun i ↦ (c i).pullback φ) ⋙ locallyConstantFunctor F M θ where
  hom :=
    { app J := ObjectProperty.homMk
        { app p := ModuleCat.ofHom (LocallyConstant.comapₗ R
            ⟨Set.inclusion (locus_chartMap hφ c J p.unop).ge, continuous_inclusion _⟩)
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  inv :=
    { app J := ObjectProperty.homMk
        { app p := ModuleCat.ofHom (LocallyConstant.comapₗ R
            ⟨Set.inclusion (locus_chartMap hφ c J p.unop).le, continuous_inclusion _⟩)
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem whiskerRight_inverseImage_comp_inverseImageIso_hom (c : κ → SemiInvariant T) :
    Functor.whiskerRight (Functor.whiskerLeft (semiInvariantSets c) (valueEndFunctor F M θ))
      (inverseImage hφ R) ≫ (inverseImageIso M θ hφ c).hom = (inverseImageIso M θ hφ c).hom ≫
        Functor.whiskerLeft _ (valueEndFunctor F M θ) :=
  rfl

end Values

variable (ℓ : ℕ) [Fact ℓ.Prime] (c : κ → SemiInvariant S)

/-- The locally constant functions with values in the group ring of the Weil group, on the common
zeros of the semi-invariant functions of a finite set. -/
def regularFunctor : Finset κ ⥤ Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) :=
  semiInvariantSets c ⋙ locallyConstantFunctor F _ (regularAut ℓ)

/-- The Frobenius automorphism of these functions. -/
def regularFrobenius : regularFunctor F ℓ c ⟶ regularFunctor F ℓ c :=
  Functor.whiskerLeft _ (valueEndFunctor F _ (regularAut ℓ))

/-- The constant sheaves on the common zeros of the semi-invariant functions of a finite set. -/
def constantFunctor [NeZero (ℓ : k)] (b : ℤ) :
    Finset κ ⥤ Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) :=
  semiInvariantSets c ⋙ locallyConstantFunctor F
    (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : ℤ_[ℓ])})))
    (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b)))

end WebsterWilliamson
