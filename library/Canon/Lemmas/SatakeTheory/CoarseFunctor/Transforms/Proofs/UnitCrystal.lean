import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.CrystalProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModuleProducts

/-!
# The unit crystal of a smooth affine scheme

On an affine scheme with coordinates the unit of the tensor product of crystals is the crystal of
the module of functions.

## Main results

* `SatakeTheory.Transforms.nonempty_moduleCrystal_functions_iso`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint Opposite
open DerivedCategory (singleFunctor)
open SmoothCrystals (functionsModule)

namespace SatakeTheory.Transforms

open SmoothCrystalsLight

attribute [local instance] smooth_hom isSeparated_hom sectionsAlgebra functionsModule

variable {k : Type u} [Field k] [CharZero k]

section Functions

variable (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- The functions, as a module over the differential operators. -/
abbrev functionsOf : ModuleCat.{u} (differentialOperators k R) :=
  ModuleCat.of (differentialOperators k R) R

omit [CharZero k] [Algebra.Smooth k R] in
/-- They are projective over themselves. -/
theorem projective_functionsOf : Module.Projective R (functionsOf (k := k) R) :=
  let e : R ≃ₗ[R] functionsOf (k := k) R := { AddEquiv.refl R with map_smul' := fun _ _ => rfl }
  .of_equiv e

omit [CharZero k] in
/-- The sections of the structure sheaf of the spectrum are the functions. -/
theorem nonempty_specSections_structureSheaf_iso :
    Nonempty ((specSections k R).obj (DModule.structureSheaf (smoothSpec k R).obj) ≅
      functionsOf (k := k) R) := by
  let f := smoothSpecFunctions k R
  let M := (specSections k R).obj (DModule.structureSheaf (smoothSpec k R).obj)
  have h (P : differentialOperators k R) (m : M) :
      f (specSection (DModule.structureSheaf (smoothSpec k R).obj) (P • m)) =
        (P : Module.End k R) (f (specSection (DModule.structureSheaf (smoothSpec k R).obj) m)) := by
    refine (congrArg f (specOperator_apply P m)).trans ?_
    exact f.apply_symm_apply _
  let e : M ≃ₗ[differentialOperators k R] R := { f.toRingEquiv.toAddEquiv with map_smul' := h }
  exact ⟨e.toModuleIso⟩

end Functions

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Spectrum

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n))

include c in
/-- The crystal of the functions on the spectrum is the structure sheaf. -/
theorem nonempty_specCrystal_functions_iso :
    Nonempty ((specCrystal k R).obj ((singleFunctor _ 0).obj (functionsOf (k := k) R)) ≅
      SSet.hoObj (DerivedGeometry.Prestack.structureSheaf
        (LanglandsTheory.CrystalPoint.schemePrestack (smoothSpec k R).obj).deRham)) := by
  have (X : (smoothSeparatedFiniteType k).FullSubcategory) :
      HasDerivedCategory (DModule X.obj) := HasDerivedCategory.standard _
  refine (exists_monoidal_isCrystalComparison k).elim fun E hE => ?_
  have := hE.2.1 (smoothSpec k R)
  refine (ExtendsReductionPoints.nonempty_crystal_iso c hE.2.2.2.2.2.2).elim fun θ =>
    (hE.2.2.2.2.1 (smoothSpec k R)).elim fun u =>
      (nonempty_specSections_structureSheaf_iso (k := k) R).elim fun v => ?_
  exact ⟨(specCrystal k R).mapIso ((singleFunctor _ 0).mapIso v.symm ≪≫
    ((specSections k R).mapDerivedCategorySingleFunctor 0).symm.app _) ≪≫ θ.app _ ≪≫ u⟩

end Spectrum

/-- Surjective values of a functor on products stay surjective after an isomorphism. -/
theorem surjective_map_whiskerRight_comp {C C' R : Type*} [Category* C] [MonoidalCategory C]
    [Category* C'] [Ring R] {H : C ⥤ ModuleCat R} {G : C' ⥤ C} {K K' K'' : C'} {F : C}
    {f : K ⟶ K'} (h : Function.Surjective (H.map (G.map f ▷ F))) (u : K' ≅ K'') :
    Function.Surjective (H.map (G.map (f ≫ u.hom) ▷ F)) := by
  rw [G.map_comp, comp_whiskerRight, H.map_comp]
  exact (ConcreteCategory.bijective_of_isIso (H.map (G.map u.hom ▷ F))).2.comp h

variable (S : CommAlgCat.{u} k) [Algebra.Smooth k S] {n : ℕ} (c : CoordinateSystem k S (Fin n))

include c in
/-- **The crystal of the functions** on a smooth affine scheme is the unit. -/
theorem nonempty_moduleCrystal_functions_iso :
    Nonempty ((moduleCrystal S).obj (functionsOf (k := k) S) ≅ 𝟙_ (Crystals (affinePoints S))) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨i⟩ := nonempty_specCrystal_functions_iso c
  obtain ⟨j⟩ := nonempty_toColours_unitObject_iso (isCoCartesianFamily_moduleFamilyProj k)
    (affinePoints S).deRham
  exact ⟨(Crystals.ofStable (affinePoints S)).mapIso i ≪≫ j⟩

include c in
/-- **The free crystal maps onto the unit**: the map is surjective on the cohomology modules of
products with inverse images. -/
theorem exists_surjective_unit : ∃ ε : freeCrystal S ⟶ 𝟙_ (Crystals (affinePoints S)),
    ∀ {X : ClassicalPrestack k} (t : X.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory)
      {w : X.obj} [Algebra.Smooth k (X.p.obj w)] (_ : (affineImage t w).hom.toRingHom.Smooth)
      {m : ℕ} (_ : CoordinateSystem k (X.p.obj w) (Fin m)) (i : ℤ) (F : Crystals X),
        Function.Surjective ((pointCohomology w i).map ((Crystals.pull t).map ε ▷ F)) := by
  refine (nonempty_moduleCrystal_functions_iso S c).elim fun u => ?_
  let M : (flatModules S).FullSubcategory :=
    ⟨ModuleCat.of (differentialOperators k S) (differentialOperators k S),
      SmoothCrystals.projective_free k S⟩
  let O : (flatModules S).FullSubcategory := ⟨functionsOf (k := k) S, projective_functionsOf S⟩
  let f : M.obj ⟶ O.obj := ModuleCat.ofHom (LinearMap.toSpanSingleton _ S 1)
  refine ⟨(moduleCrystal S).map f ≫ u.hom, fun {X} t {w} _ ht {m} e i F => ?_⟩
  have h := surjective_map_moduleCrystal t ht e i (M := M) (M' := O) (f := f)
    (fun s => ⟨(mulOperator s : differentialOperators k S), mul_one s⟩) F
  exact surjective_map_whiskerRight_comp (H := pointCohomology w i)
    (G := Crystals.pull t) h u

end SatakeTheory.Transforms

end
