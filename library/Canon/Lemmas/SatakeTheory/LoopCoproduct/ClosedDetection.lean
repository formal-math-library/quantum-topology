/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.ExtThrough
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Duality
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.SupportComparison

/-!
# Classes on a closed subset detected by modules

Let `Z ⊆ Z'` be closed in a smooth proper variety. A class on `Z'` whose cup products with all
classes of some holonomic modules on `Z'` vanish restricts to zero on `Z`, as soon as the extensions
of `O_Z` by `O`, restricted to `O_{Z'}`, are sums of composites through these modules.

## Main definitions

* `SatakeTheory.IsRestrictedOn`: a map is the restriction of a module to a subset.
* `SatakeTheory.ExtensionsFactor`: extensions with supports are sums of composites through modules.

## Main results

* `SatakeTheory.eq_zero_of_comp_structureModule`: classes are detected by maps to `O`.
* `SatakeTheory.ExtensionsFactor.comp_eq_zero`: the classes detected by modules.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace
  SheafOfModules
open ExtExternal (through)

noncomputable section

namespace SatakeTheory

/-- A map out of an object that kills the maps back to a summand kills the summand. -/
theorem comp_eq_zero_of_retract {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {S A N : C} {ι : A ⟶ S} {r : S ⟶ A} (h : ι ≫ r = 𝟙 A)
    {y : S ⟶ N} {m : ℤ} {g : N ⟶ A⟦m⟧} (h₀ : y ≫ g ≫ ι⟦m⟧' = 0) : (ι ≫ y) ≫ g = 0 := by
  have h₁ := congrArg (fun z => ι ≫ z ≫ r⟦m⟧' ) h₀
  simpa [← Functor.map_comp, h] using h₁

/-- A map that composes to zero with all maps to an object that separates is zero. -/
theorem eq_zero_of_functional {k C : Type*} [CommRing k] [Category C] [Preadditive C] [Linear k C]
    {A B N : C} {t : Module.Dual k (A ⟶ B)}
    (ht : Function.Injective fun y : A ⟶ N => t.comp (Linear.leftComp k B y)) {y : A ⟶ N}
    (h : ∀ g : N ⟶ B, y ≫ g = 0) : y = 0 :=
  ht (LinearMap.ext fun g => congrArg t ((h g).trans zero_comp.symm))

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A map of D-modules is the restriction of its source to a subset `Z`: the target has no stalks
off `Z`, and the map is invertible on the stalks in `Z`. -/
def IsRestrictedOn (Z : Set X.left) {M E : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (π : M ⟶ E) : Prop :=
  (∀ x ∈ Z, IsIso ((stalkAb (differentialOperatorSheaf X) x).map π)) ∧
    ∀ x ∉ Z, IsZero ((stalkAb (differentialOperatorSheaf X) x).obj E)

/-- The extensions by `O` with support in `Z` become, over `Z'`, sums of composites through the
modules in `P`. -/
def ExtensionsFactor (P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (Z Z' : Set X.left) : Prop :=
  ∃ (E' E : SheafOfModules.{u} (differentialOperatorSheaf X)) (π' : structureModule X ⟶ E')
    (f : E' ⟶ E), IsRestrictedOn Z' π' ∧ IsRestrictedOn Z (π' ≫ f) ∧
      ∀ (n : ℕ) (y : Ext.{u} E (structureModule X) n),
        (Ext.mk₀ f).comp y (zero_add n) ∈ through P E' (structureModule X) n

variable {Z : Set X.left} {M E : SheafOfModules.{u} (differentialOperatorSheaf X)} {π : M ⟶ E}

/-- The target of a restriction vanishes off the subset as a complex. -/
theorem IsRestrictedOn.supportOutside_single (hZ : IsClosed Z) (hπ : IsRestrictedOn Z π) :
    supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
      ((singleFunctor _ 0).obj E) :=
  supportOutside_single_of_isZero_stalkAb (R := differentialOperatorSheaf X) (M := E)
    fun x hx => hπ.2 x hx

/-- A restriction is the restriction to the extension by zero, up to isomorphism. -/
theorem IsRestrictedOn.exists_iso (hZ : IsClosed Z) (hπ : IsRestrictedOn Z π) :
    ∃ e : (extendByZero hZ.isLocallyClosed).obj M ≅ E, restrictToClosed M hZ ≫ e.hom = π := by
  have := isIso_restrictToClosed hZ hπ.2
  have := isIso_extendByZero_map hZ.isLocallyClosed π hπ.1
  refine ⟨asIso ((extendByZero hZ.isLocallyClosed).map π) ≪≫
    (asIso (restrictToClosed E hZ)).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, ← Category.assoc, IsIso.comp_inv_eq]
  exact (restrictToClosed_naturality π hZ).symm

/-- **Maps to complexes on a closed subset** extend uniquely to the restriction. -/
theorem IsRestrictedOn.bijective_comp (hZ : IsClosed Z) (hπ : IsRestrictedOn Z π)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X) N) :
    Function.Bijective fun g : (singleFunctor _ 0).obj E ⟶ N => (singleFunctor _ 0).map π ≫ g := by
  obtain ⟨e, rfl⟩ := hπ.exists_iso hZ
  have h := bijective_map_restrictToClosed_comp hZ (U := Closeds.compl ⟨Z, hZ⟩) rfl M hN
  convert h.comp ((singleFunctor _ 0).mapIso e).symm.homFromEquiv.bijective using 1
  funext g
  simp

variable [CharZero k] [Smooth X.hom] [IsProper X.hom]

/-- **Maps out of the structure sheaf are detected by maps back to its shifts.** -/
theorem eq_zero_of_comp_structureModule [IsAlgClosed k]
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : holonomicComplexes X N) {y : (singleFunctor _ 0).obj (structureModule X) ⟶ N}
    (h : ∀ (m : ℤ) (g : N ⟶ ((singleFunctor _ 0).obj (structureModule X))⟦m⟧), y ≫ g = 0) :
    y = 0 := by
  refine hom_ext_parts fun n => Eq.trans ?_ comp_zero.symm
  obtain ⟨t, ht⟩ := exists_trace (X := X) n
  refine eq_zero_of_functional (ht N hN).1 fun g => comp_eq_zero_of_retract
    (r := (singleFunctor _ 0).map (structureModuleRetraction X n)) ?_ (h _ _)
  rw [← Functor.map_comp, sectionsSupportedInι_retraction_self, CategoryTheory.Functor.map_id]

variable {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
  {t : (singleFunctor _ 0).obj (structureModule X) ⟶ K}

/-- **Maps from the constant sheaf** to holonomic complexes are those from the restriction of the
structure sheaf. -/
theorem IsConstantComplex.bijective_comp (hZ : IsClosed Z) (ht : IsConstantComplex ⟨Z, hZ⟩ t)
    {π : structureModule X ⟶ E} (hπ : IsRestrictedOn Z π) {κ : (singleFunctor _ 0).obj E ⟶ K}
    (hκ : (singleFunctor _ 0).map π ≫ κ = t)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : holonomicComplexes X N) : Function.Bijective fun g : K ⟶ N => κ ≫ g := by
  obtain ⟨G, ε, hG, hG', hε⟩ := exists_holonomicSupportedPart hZ hN
  have h₁ := hε K ht.1.2
  have h₂ := hε _ (hπ.supportOutside_single hZ)
  have h₃ := hπ.bijective_comp hZ hG'
  have h₄ : Function.Bijective fun g : K ⟶ G => κ ≫ g := by
    refine (Function.Bijective.of_comp_iff' h₃ _).1 ?_
    convert (Function.bijective_iff_existsUnique _).2 (ht.2 G ⟨hG, hG'⟩) using 1
    funext g
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hκ)
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  convert h₂.comp h₄ using 1
  funext g
  exact (Category.assoc _ _ _).symm

variable {Z' : Set X.left} (hZ : IsClosed Z) (hZ' : IsClosed Z') (hZZ : Z ⊆ Z')
  {K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
  {t' : (singleFunctor _ 0).obj (structureModule X) ⟶ K'} (ht' : IsConstantComplex ⟨Z', hZ'⟩ t')
  (ht : IsConstantComplex ⟨Z, hZ⟩ t) {r : K' ⟶ K} (hr : t' ≫ r = t)
  {P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X))}
  (hP : ∀ A, P A → IsHolonomicDModule A) (hf : ExtensionsFactor P Z Z')
  {a : ℤ} {z : (singleFunctor _ 0).obj (structureModule X) ⟶ K'⟦a⟧}
  (hz : ∀ A, P A → ∀ (i : ℤ) (g : K' ⟶ ((singleFunctor _ 0).obj A)⟦i⟧), z ≫ g⟦a⟧' = 0)

include hZ hZ' hZZ ht' ht hr hP hf hz in
/-- **Detection of classes on a closed subset**: a class `z` on `Z'` whose products with all classes
of the modules in `P` vanish restricts to zero on `Z`, when the extensions by `O` with support in
`Z` factor through `P` over `Z'`. -/
theorem ExtensionsFactor.comp_eq_zero [IsAlgClosed k] : z ≫ r⟦a⟧' = 0 := by
  obtain ⟨E', E, π', f, hπ', hf, hthr⟩ := hf
  obtain ⟨κ', hκ'⟩ := (hπ'.bijective_comp hZ' ht'.1.2).2 t'
  obtain ⟨κ, hκ⟩ := (hf.bijective_comp hZ ht.1.2).2 t
  have hle : Closeds.compl ⟨Z', hZ'⟩ ≤ Closeds.compl ⟨Z, hZ⟩ := Set.compl_subset_compl.2 hZZ
  have hκr : κ' ≫ r = (singleFunctor _ 0).map f ≫ κ :=
    (hπ'.bijective_comp hZ' (supportOutside_mono hle ht.1.2)).1
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hκ').trans (hr.trans (hκ.symm.trans
        ((congrArg (· ≫ κ) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _))))))
  have h' : ∀ A, IsHolonomicDModule A → ∀ i : ℤ, Function.Bijective
      fun g : K' ⟶ ((singleFunctor _ 0).obj A)⟦i⟧ => κ' ≫ g := fun A hA i =>
    ht'.bijective_comp hZ' hπ' hκ' ((holonomicComplexes X).le_shift i _
      (LanglandsStatement.holonomicComplexes_single (X := X) hA))
  exact eq_zero_of_comp_structureModule ((holonomicComplexes X).le_shift a _ ht.1.1) fun m g =>
    ExtExternal.comp_shift_map_comp_eq_zero (fun A hA i => (h' A (hP A hA) i).2)
      (h' _ isHolonomicDModule_structureModule) hz hκr hthr g

end SatakeTheory

end
