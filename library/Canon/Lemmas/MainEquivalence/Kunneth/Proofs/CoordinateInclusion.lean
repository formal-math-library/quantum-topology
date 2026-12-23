import Canon.Lemmas.InfinityCat.ElementsBaseChange
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurvePulledMaps
import Canon.Lemmas.MainEquivalence.Kunneth.CurveCoordinates

/-!
# Chains on the curve with coordinates among chains of Hecke actions

Over an operation with the module as output the chains of Hecke actions with a point of affine space
are those on the curve.

## Main definitions

* `MainEquivalence.coordinateInclusion`: the chains on the curve with a point of affine space among
  all chains with one.

## Main results

* `MainEquivalence.isPointEquivalence_coordinateInclusion`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry InfinityCat LanglandsTheory LanglandsTheory.Hecke SatakeTheory SatakeTheory.ModuleFibre

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (n : ℕ)

/-- The operation and the algebra of a chain of Hecke actions with a point of affine space. -/
abbrev coordinateBase : (globalCoordinates χ hχ n).Elements ⥤ HeckeOperationWithAlgebra k :=
  CategoryOfElements.π _ ⋙ HeckeChain.toBase χ hχ

/-- **The chains on the curve with a point of affine space** among all chains with one. -/
abbrev coordinateInclusion :
    (curveCoordinates L n).Elements ⥤ (globalCoordinates χ hχ n).Elements :=
  elementsPrecomp Collage.inclLeft (globalCoordinates χ hχ n)

/-- They lie over the same operations and algebras. -/
theorem coordinateInclusion_base : coordinateInclusion χ hχ n ⋙ coordinateBase χ hχ n =
    coordinateCurveBase L n ⋙ ModuleOperation.toOperation.prod (𝟭 _) :=
  rfl

variable {χ hχ n}
  {hlift : ∀ (a : (globalCoordinates χ hχ n).Elements) {d : HeckeOperationWithAlgebra k}
    (f : (coordinateBase χ hχ n).obj a ⟶ d),
    ∃ (b : (globalCoordinates χ hχ n).Elements) (φ : a ⟶ b), (coordinateBase χ hχ n).IsHomLift f φ}
  {hfac : ∀ {a b c : (globalCoordinates χ hχ n).Elements} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (coordinateBase χ hχ n).obj b ⟶ (coordinateBase χ hχ n).obj c),
    (coordinateBase χ hχ n).map φ ≫ w = (coordinateBase χ hχ n).map g →
      ∃! χ' : b ⟶ c, (coordinateBase χ hχ n).map χ' = w ∧ φ ≫ χ' = g}

/-- **Over an operation with the module as output** these are all. -/
theorem isPointEquivalence_coordinateInclusion (ρ : ModuleOperation.{u + 1}) :
    IsPointEquivalence (fibreFunctor (coordinateInclusion χ hχ n) ModuleOperation.toOperation
      (coordinateInclusion_base χ hχ n) (exists_lift_elements _ (rootedCurveBase_exists_lift L))
      (existsUnique_factor_elements _ (rootedCurveBase_existsUnique_factor L)) hlift hfac ρ) where
  bijective_map a b := by
    refine ⟨fun m m' h => Subtype.ext (Subtype.ext
      (congrArg Subtype.val (congrArg Subtype.val h) :)), fun m => ?_⟩
    have : ModuleOperation.toOperation.{u + 1}.Faithful := ⟨fun h => h⟩
    let m₀ : a.1 ⟶ b.1 := ⟨m.1.1, m.1.2⟩
    have hop : ((coordinateCurveBase L n).map m₀).1 = eqToHom (a.2.trans b.2.symm) :=
      ModuleOperation.toOperation.map_injective ((fiber_map_fst (coordinateBase χ hχ n) m).trans
        (eqToHom_map ModuleOperation.toOperation (a.2.trans b.2.symm)).symm)
    exact ⟨⟨m₀, IsHomLift.of_fac' _ _ _ a.2 b.2 (hop.trans (by simp))⟩, rfl⟩
  reachesPoints y := by
    obtain ⟨⟨A | B | s, z⟩, h⟩ := y
    · exact ⟨⟨⟨A, z⟩, eq_of_toOperationObj_eq h⟩, 𝟙 _, IsHomLift.id rfl⟩
    · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
    · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim

end MainEquivalence
