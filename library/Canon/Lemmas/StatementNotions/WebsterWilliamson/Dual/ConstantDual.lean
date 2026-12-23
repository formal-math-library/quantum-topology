import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.UnitShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ClosedRestrictions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RepresentedSections
import Canon.StatementNotions.WebsterWilliamson.Charts.ClosedSubstack

/-!
# Maps from a constant sheaf on the common zeros of several functions

Let `O(u)` be the constant sheaf with values in the coefficient ring on the common zeros of several
functions on a quotient stack, with Frobenius acting by a unit `u`. The sheaf of the maps from
`O(u)` to a complex is the cohomology of the complex with support in these zeros, twisted by the
inverse of `u`.

## Main results

* `WebsterWilliamson.nonempty_sheafMaps_locallyConstantSheaf_iso`
* `WebsterWilliamson.nonempty_sheafMaps_constantValues_iso`
-/

open CategoryTheory DerivedCategory Limits Opposite

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

/-- Let a functor `κ` with a unit `π` invert a transformation, and let `π` be invertible on its
target. -/
def isoOfIsIsoMap {C A : Type*} [Category* C] [Category* A] {P Q : C ⥤ A} (α : P ⟶ Q) {κ : A ⥤ A}
    (π : 𝟭 A ⟶ κ) (hα : ∀ X, IsIso (κ.map (α.app X))) (hQ : ∀ X, IsIso (π.app (Q.obj X))) :
    P ⋙ κ ≅ Q :=
  NatIso.ofComponents (fun X ↦ asIso (κ.map (α.app X)) ≪≫ (asIso (π.app (Q.obj X))).symm)
    fun f ↦ by
      have h := (IsIso.inv_comp_eq _).2 (π.naturality (Q.map f))
      simp only [Functor.comp_map, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv,
        Category.assoc, IsIso.comp_inv_eq, ← κ.map_comp_assoc, α.naturality]
      simp only [κ.map_comp]
      exact congrArg _ h.symm

/-- The kernel of a transformation is linear. -/
theorem linear_kernel {A : Type*} [Category* A] [Abelian A] (R : Type*) [Semiring R] [Linear R A]
    {G : A ⥤ A} (η : 𝟭 A ⟶ G) : (kernel η).Linear R where
  map_smul {_ Y} f r := (cancel_mono ((kernel.ι η).app Y)).1 (by
    rw [Linear.smul_comp, (kernel.ι η).naturality, (kernel.ι η).naturality]
    exact Linear.comp_smul ..)

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  {R : Type} [CommRing R] [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]

variable (R) in
/-- The sheaves of the maps between complexes, as those for a family of exact functors. -/
theorem sheafMaps_eq : sheafMaps J R = mapsSheaf J R (derivedFamily (extendedRestriction J R)) :=
  congrArg (mapsSheaf J R) (rfl : derivedRestriction J R = _)

/-- Let the restrictions of sheaves to the objects of a site be obtained from those of a sheaf by
several exact left adjoints. Then the sheaf of the maps from these sheaves to a complex is that of
the maps from the given sheaf to the complex that the derived right adjoints give. -/
theorem nonempty_sheafMaps_foldl_iso {ι : Type*} {K : List ι → Sheaf J (ModuleCat.{0} R)}
    {G H : ι → Sheaf J (ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R)} [∀ i, (G i).Additive]
    [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)] [∀ i, (H i).Additive]
    [∀ i, (H i).Linear R] (adj : ∀ i, G i ⊣ H i)
    (e : ∀ i l, (extendedRestriction J R).flip.obj (K l) ⋙ G i ≅
      (extendedRestriction J R).flip.obj (K (i :: l))) (l : List ι)
    (L : Plus (Sheaf J (ModuleCat.{0} R))) :
    Nonempty (((sheafMaps J R).obj L).obj (op ((Plus.singleFunctor _ 0).obj (K l))) ≅
      ((sheafMaps J R).obj (l.foldl (fun L i ↦ (H i).rightDerivedFunctorPlus.obj L) L)).obj
        (op ((Plus.singleFunctor _ 0).obj (K [])))) := by
  rw [sheafMaps_eq]
  exact nonempty_mapsSheaf_foldl_iso J adj e l L

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The restrictions of sheaves of locally constant functions to charts and to the zeros of a
function. -/
def closedRestrictionIso (c : SemiInvariant S) (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
    (Z : Set (SemiInvariant S)) :
    (extendedRestriction (etaleTopology S F) R).flip.obj (locallyConstantSheaf F M θ Z) ⋙
        cokernel (extensionByZeroAdjunction F R c.openPart).counit ≅
      (extendedRestriction (etaleTopology S F) R).flip.obj
        (locallyConstantSheaf F M θ (insert c Z)) :=
  isoOfIsIsoMap ((extendedRestriction (etaleTopology S F) R).flip.map
      ((locallyConstantFunctor F M θ).map (homOfLE (Set.subset_insert c Z))))
    (cokernel.π (extensionByZeroAdjunction F R c.openPart).counit)
    (isIso_cokernel_map_extendedRestriction c M θ Z)
    fun X ↦ isIso_cokernel_π_app_extendedRestriction c M θ X (Set.mem_insert ..)

instance (u : Rˣ) : (unitTwist S F u).Linear R where

/-- The members of a list. -/
theorem setOf_mem_eq_foldr {ι : Type*} (l : List ι) :
    {c | c ∈ l} = l.foldr insert (∅ : Set ι) := by
  induction l with
  | nil => simp
  | cons c l h => rw [List.foldr_cons, ← h]; ext; simp

/-- The sheaf of the maps from the locally constant functions on the common zeros of several
functions `c` to a complex is that of the maps from all locally constant functions to the complex
with support in these zeros. -/
theorem nonempty_sheafMaps_locallyConstantSheaf_iso (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
    (l : List (SemiInvariant S)) (L : Plus (WeilSheaf S F R)) :
    Nonempty (((sheafMaps (etaleTopology S F) R).obj L).obj
        (op ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ {c | c ∈ l}))) ≅
      ((sheafMaps (etaleTopology S F) R).obj
        (l.foldl (fun L c ↦ (closedPart F R c.openPart true).obj L) L)).obj
          (op ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ ∅)))) := by
  have (c : SemiInvariant S) := (exact_cokernel_counit (extensionByZeroAdjunction F R c.openPart)
    (restrictionAdjunction F R c.openPart)).1
  have (c : SemiInvariant S) := (exact_cokernel_counit (extensionByZeroAdjunction F R c.openPart)
    (restrictionAdjunction F R c.openPart)).2
  have (c : SemiInvariant S) := linear_kernel R (restrictionAdjunction F R c.openPart).unit
  rw [setOf_mem_eq_foldr]
  exact nonempty_sheafMaps_foldl_iso (etaleTopology S F)
    (K := fun l ↦ locallyConstantSheaf F M θ (l.foldr insert ∅))
      (fun c ↦ closedAdjunction (extensionByZeroAdjunction F R c.openPart)
        (restrictionAdjunction F R c.openPart)) (fun c l ↦ closedRestrictionIso c M θ _) l L

/-- The sheaves of the maps from a constant sheaf with values in the coefficients to complexes. -/
theorem nonempty_sheafMaps_constantValues_iso (u : Rˣ) :
    Nonempty ((sheafMaps (etaleTopology S F) R).flip.obj (op ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (constantValues R) (scalarAut _ u) ∅))) ≅
      Plus.homologyFunctor _ 0 ⋙ unitTwist S F u⁻¹) := by
  have : (unitTwist S F u⁻¹).IsEquivalence := (unitTwistEquivalence S F u⁻¹).isEquivalence_functor
  rw [sheafMaps_eq]
  exact nonempty_mapsSheaf_represented_iso (E := extendedRestriction (etaleTopology S F) R)
    (T := unitTwist S F u⁻¹) (bijective_restrictedUnit u) (map_restrictedUnit u)

end WebsterWilliamson
