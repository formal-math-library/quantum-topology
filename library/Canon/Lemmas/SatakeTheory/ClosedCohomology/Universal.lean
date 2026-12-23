import Canon.SatakeTheory.ClosedSupportClass

/-!
# The universal property of the constant sheaf on a closed subset

Maps from the constant sheaf on a closed subset of a smooth proper variety to a holonomic complex
that vanishes off the subset are the maps from the structure sheaf, and this determines the constant
sheaf up to isomorphism.

## Main definitions

* `SatakeTheory.IsConstantComplex`: the universal property.

## Main results

* `SatakeTheory.isConstantComplex_toConstantComplex`, `SatakeTheory.IsConstantComplex.existsUnique_iso`
* `SatakeTheory.bijective_toConstantComplex_comp`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k]

/-- The holonomic complexes on `X` that vanish off a closed subset `Z`. -/
def holonomicOn (X : Over (Spec (CommRingCat.of k))) (Z : Closeds X.left) :
    ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
  holonomicComplexes X ⊓ supportOutside Z.compl (differentialOperatorSheaf X)

/-- A map `t` from the structure sheaf to a complex `K` makes `K` the restriction of the structure
sheaf to a closed subset `Z`: `K` is holonomic and vanishes off `Z`, and every map from the
structure sheaf to such a complex factors through `t` in exactly one way. -/
def IsConstantComplex {X : Over (Spec (CommRingCat.of k))} (Z : Closeds X.left)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (t : (singleFunctor _ 0).obj (structureModule X) ⟶ K) : Prop :=
  holonomicOn X Z K ∧ ∀ N, holonomicOn X Z N →
    ∀ f : (singleFunctor _ 0).obj (structureModule X) ⟶ N, ∃! g : K ⟶ N, t ≫ g = f

/-- **The constant sheaf is unique** up to a unique isomorphism that respects the restriction. -/
theorem IsConstantComplex.existsUnique_iso {X : Over (Spec (CommRingCat.of k))} {Z : Closeds X.left}
    {K L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {s : (singleFunctor _ 0).obj (structureModule X) ⟶ K}
    {t : (singleFunctor _ 0).obj (structureModule X) ⟶ L} (hs : IsConstantComplex Z s)
    (ht : IsConstantComplex Z t) : ∃! e : K ≅ L, s ≫ e.hom = t := by
  obtain ⟨f, hf, -⟩ := hs.2 L ht.1 t
  obtain ⟨g, hg, -⟩ := ht.2 K hs.1 s
  refine ⟨⟨f, g, (hs.2 K hs.1 s).unique ?_ (Category.comp_id s),
    (ht.2 L ht.1 t).unique ?_ (Category.comp_id t)⟩, hf, fun e he =>
      Iso.ext ((hs.2 L ht.1 t).unique he hf)⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hf).trans hg)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hg).trans hf)

variable [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]
  {Z : Set X.left} (hZ : IsClosed Z)

/-- The constant sheaf on `Z` is a holonomic complex. -/
theorem holonomicComplexes_constantComplex : holonomicComplexes X (constantComplex X hZ) :=
  ((complexesOn X ⟨Z, hZ⟩).ι.leftAdjoint.obj (structureComplex X)).obj.property

/-- The constant sheaf on `Z` vanishes off `Z`. -/
theorem supportOutside_constantComplex :
    supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X) (constantComplex X hZ) :=
  ((complexesOn X ⟨Z, hZ⟩).ι.leftAdjoint.obj (structureComplex X)).property

variable {X hZ}

/-- **The universal property of the constant sheaf.** -/
theorem bijective_toConstantComplex_comp
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : holonomicComplexes X N)
    (hN' : supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X) N) :
    Function.Bijective fun g : constantComplex X hZ ⟶ N => toConstantComplex X hZ ≫ g :=
  ObjectProperty.bijective_unit_comp (Adjunction.ofIsRightAdjoint (complexesOn X ⟨Z, hZ⟩).ι)
    (structureComplex X) ⟨⟨N, hN⟩, hN'⟩

variable (X hZ) in
/-- The constant sheaf on `Z` is the restriction of the structure sheaf. -/
theorem isConstantComplex_toConstantComplex :
    IsConstantComplex ⟨Z, hZ⟩ (toConstantComplex X hZ) :=
  ⟨⟨holonomicComplexes_constantComplex X hZ, supportOutside_constantComplex X hZ⟩, fun _ hN =>
    (Function.bijective_iff_existsUnique _).1 (bijective_toConstantComplex_comp hN.1 hN.2)⟩

/-- A holonomic complex has a part supported on `Z`, holonomic and universal. -/
theorem exists_holonomicSupportedPart (hZ : IsClosed Z)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : holonomicComplexes X N) :
    ∃ (G : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (ε : G ⟶ N),
      holonomicComplexes X G ∧
      supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X) G ∧
      ∀ A, supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X) A →
        Function.Bijective fun a : A ⟶ G => a ≫ ε := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  have : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  obtain ⟨J, adj, Γ, adj', -, -, hT⟩ :=
    exists_supportOutside_adjunction (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  refine ⟨(Γ.obj N).obj, adj'.counit.app N, boundedHomologyIn_of_distTriang_unit _ adj
    (NoetherianSpace.isCompact _) (hT N).choose_spec hN, (Γ.obj N).property, fun A hA => ?_⟩
  have h := (adj'.homEquiv ⟨A, hA⟩ N).symm.bijective.comp
    ((supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).fullyFaithfulι.homEquiv
      (X := ⟨A, hA⟩) (Y := Γ.obj N)).symm.bijective
  exact h

end SatakeTheory

end
