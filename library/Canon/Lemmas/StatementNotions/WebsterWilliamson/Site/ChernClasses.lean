import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtFunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RegularCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Puncture
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Chern classes of characters

A character of the group of a quotient stack gives a line bundle, which has a Chern class. The
`ℓ`-adic cohomology of the line bundle without its zero section is described by the Gysin sequence,
in which the product with the Chern class occurs.

## Main definitions

* `WebsterWilliamson.QuotientStack.constantIso`, `WebsterWilliamson.QuotientStack.regularIso`: the
  inverse images of locally constant functions.
* `WebsterWilliamson.QuotientStack.ChernClasses`: Chern classes with their Gysin sequences.
-/

universe w

open CategoryTheory Limits Abelian

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

section Comp

variable {k : Type} [CommRing k] {S T U : QuotientStack k}

/-- The composite of two maps of quotient stacks. -/
@[simps]
def Map.comp (φ : Map T U) (θ : Map S T) : Map S U where
  onGroup A _ _ := (φ.onGroup A).comp (θ.onGroup A)
  onPoints x := φ.onPoints (θ.onPoints x)
  onGroup_mapGroup f g := (congrArg _ (θ.onGroup_mapGroup f g)).trans (φ.onGroup_mapGroup f _)
  onPoints_mapPoint f x := (congrArg _ (θ.onPoints_mapPoint f x)).trans (φ.onPoints_mapPoint f _)
  onPoints_smul g x := (congrArg _ (θ.onPoints_smul g x)).trans (φ.onPoints_smul _ _)

theorem Map.IsSmooth.comp {φ : Map T U} {θ : Map S T} (hφ : φ.IsSmooth) (hθ : θ.IsSmooth) :
    (φ.comp θ).IsSmooth :=
  fun h ↦ hφ (hθ h)

end Comp

variable {k : Type} [Field k] [Fintype k] {S T U : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F]

section Iso

variable {φ : Map S T} (hφ : φ.IsSmooth) {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}
  (θ : Aut M)

/-- The inverse image of the locally constant functions on a closed substack. -/
def locallyConstantIso {Z : Set (SemiInvariant T)} {Z' : Set (SemiInvariant S)}
    (h : ∀ p : Chart S F, ((chartMap hφ).obj p).locus Z = p.locus Z') :
    (inverseImage hφ R).obj (locallyConstantSheaf F M θ Z) ≅ locallyConstantSheaf F M θ Z' where
  hom := ObjectProperty.homMk
    { app p := ModuleCat.ofHom (LocallyConstant.comapₗ R
        ⟨Set.inclusion (h p.unop).ge, continuous_inclusion _⟩)
      naturality _ _ _ := rfl }
  inv := ObjectProperty.homMk
    { app p := ModuleCat.ofHom (LocallyConstant.comapₗ R
        ⟨Set.inclusion (h p.unop).le, continuous_inclusion _⟩)
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

omit [Fintype k] [Algebra.IsAlgebraic k F] in
theorem locus_empty (p : Chart S F) : p.locus ∅ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ h ↦ h.elim

variable (F) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The inverse image of the functions with values in the group ring of the Weil group. -/
def regularIso : (inverseImage hφ ℤ_[ℓ]).obj (regularSheaf T F ℓ) ≅ regularSheaf S F ℓ :=
  locallyConstantIso hφ _ fun p ↦ (locus_empty _).trans (locus_empty p).symm

/-- The inverse image of a twist of the constant sheaf. -/
def constantIso [NeZero (ℓ : k)] (b : ℤ) : (inverseImage hφ ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b) ≅
    constantSheaf F ℓ ∅ b :=
  locallyConstantIso hφ _ fun p ↦ (locus_empty _).trans (locus_empty p).symm

end Iso

variable (k F) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- Chern classes of the characters of all quotient stacks, with their Gysin sequences: the
cohomology of a line bundle without its zero section. -/
structure ChernClasses
    [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] where
  /-- The Chern class of a character. -/
  chern {S : QuotientStack k} (χ : Character S) {b b' : ℤ} (h : b + 1 = b') :
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ b') 2
  /-- The inverse image of the class of a character, for a map that takes it to a power. -/
  map_chern {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {χ : Character S}
    {χ' : Character T} {m : ℤ} (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      χ'.value A (φ.onGroup A g) = χ.value A g ^ m) {b b' : ℤ} (h : b + 1 = b') :
    ((chern χ' h).mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp
      (Ext.mk₀ (constantIso F hφ ℓ b').hom) (add_zero 2) =
        m • (Ext.mk₀ (constantIso F hφ ℓ b).hom).comp (chern χ h) (zero_add 2)
  /-- Maps to the constant sheaf do not change on the line bundle without its zero section. -/
  bijective_map {S : QuotientStack k} (χ : Character S) (b : ℤ)
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Bijective fun f : X ⟶ constantSheaf F ℓ ∅ b ↦
      (inverseImage χ.isSmooth_projection ℤ_[ℓ]).map f
  injective_map_one {S : QuotientStack k} (χ : Character S) (b : ℤ)
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Injective fun x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) X
      (constantSheaf F ℓ ∅ b) 1 ↦ x.mapExactFunctor (inverseImage χ.isSmooth_projection ℤ_[ℓ])
  /-- The classes that vanish on the line bundle without its zero section are the multiples of the
  Chern class. -/
  map_eq_zero_iff {S : QuotientStack k} (χ : Character S) {b b' : ℤ} (h : b + 1 = b')
    {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {n : ℕ}
    (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) X (constantSheaf F ℓ ∅ b')
      (n + 2)) : x.mapExactFunctor (inverseImage χ.isSmooth_projection ℤ_[ℓ]) = 0 ↔
        ∃ y : Ext X (constantSheaf F ℓ ∅ b) n, y.comp (chern χ h) rfl = x
  /-- The classes extend from the line bundle without its zero section if the product with the Chern
  class is injective. -/
  surjective_map_iff {S : QuotientStack k} (χ : Character S) {b b' : ℤ} (h : b + 1 = b')
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    (Function.Surjective fun x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) X
      (constantSheaf F ℓ ∅ b') (n + 1) ↦
        x.mapExactFunctor (inverseImage χ.isSmooth_projection ℤ_[ℓ])) ↔
      ∀ y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) X (constantSheaf F ℓ ∅ b) n,
        y.comp (chern χ h) rfl = 0 → y = 0

end WebsterWilliamson.QuotientStack
