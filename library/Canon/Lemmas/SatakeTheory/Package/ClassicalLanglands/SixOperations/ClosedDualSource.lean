import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartComplex
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualSetting

/-!
# The terms of `D_{Y←X} ⊗ D_X ⊗ ω⁻¹[dim X]` on the parts of fixed dimensions

Let `g : X ⟶ Y` be given, and `L` the part of `X` where the dimensions of `X` and `Y` are `n` and
`m`. The tensor products with the two transfer bimodules, lifted to modules with two actions, are
local. So over `L` the image of `D_X ⊗ ω⁻¹[dim X]` is that of `D_X ⊗ ω⁻¹` in degree `-n`, and
the image of the term of degree `-m` of `D_Y ⊗ ω⁻¹[dim Y]` is that of `D_Y ⊗ ω⁻¹`. When
`D_{Y←X}` is flat from the right the first image is computed by the resolution of the duality.

## Main results

* `ClassicalLanglands.isZero_sectionsSupportedIn_transferSecondTerm`
* `ClassicalLanglands.nonempty_transferSecondTerm_iso`,
  `ClassicalLanglands.nonempty_transferFirstTerm_iso`
* `ClassicalLanglands.quasiIso_transferSecondTensor_dualityResolutionι`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

/-- A local functor sends a module without sections inside `V` to one without stalks inside the
preimage of `V`. -/
theorem IsLocalAlong.isZero_sectionsSupportedIn_obj {X Y : TopCat.{u}} {f : X ⟶ Y}
    {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S} [F.Additive] (hF : IsLocalAlong f F)
    {M : SheafOfModules.{u} R} {U : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V)
    (hM : ∀ W ≤ V, Subsingleton (M.val.obj (op W))) :
    IsZero (sectionsSupportedIn (F.obj M) U) := by
  have : IsIso ((sectionsSupportedInFunctor U).map (F.map (0 : M ⟶ M))) :=
    isIso_sectionsSupportedInMap U _ fun U' hU' => hF (0 : M ⟶ M) V
      (fun W hW => ⟨fun a b _ => (hM W hW).elim a b, fun a => ⟨a, (hM W hW).elim _ _⟩⟩)
      U' (hU'.trans hU)
  have h : (sectionsSupportedInFunctor U).map (F.map (0 : M ⟶ M)) = 0 :=
    (congrArg (sectionsSupportedInFunctor U).map (F.map_zero M M)).trans
      ((sectionsSupportedInFunctor U).map_zero _ _)
  exact (IsZero.iff_id_eq_zero _).2 ((@IsIso.hom_inv_id _ _ _ _ _ this).symm.trans
    ((congrArg (· ≫ _) h).trans zero_comp))

/-- A local functor sees the inclusion of supported sections as invertible inside the preimage of
the support. -/
theorem IsLocalAlong.isIso_sectionsSupportedInMap_map_ι {X Y : TopCat.{u}} {f : X ⟶ Y}
    {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S} (hF : IsLocalAlong f F)
    (M : SheafOfModules.{u} R) {U : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V) :
    IsIso (sectionsSupportedInMap (F.map (sectionsSupportedInι M V)) U) :=
  isIso_sectionsSupportedInMap U _ fun U' hU' => hF (sectionsSupportedInι M V) V
    (fun _ hW => ⟨fun _ _ h => Subtype.ext h, fun a => ⟨⟨a, fun _ hx hxV =>
      absurd (hW hx) hxV⟩, rfl⟩⟩) U' (hU'.trans hU)

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) (p : ℕ × ℕ)

/-- The lift of the tensor product with `D_{Y←X}` is local. -/
theorem isLocalAlong_transferSecondTensor : IsLocalAlong (𝟙 _) (transferSecondTensor g) :=
  fun _ _ m V hm W hW => (transferBimoduleLeft g).isLocalAlong_sheafTensorOnSheaves
    ((SheafOfModules.restrictScalars (secondFactor X)).map m) V hm W hW

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The lift of the tensor product with `D_{X→Y}` is local along `g`. -/
theorem isLocalAlong_transferFirstTensor : IsLocalAlong g.left.base (transferFirstTensor g) :=
  fun _ _ m V hm W hW => (transferBimodule g).isLocalAlong_sheafTensorOnSheaves_along
    ((SheafOfModules.restrictScalars (firstFactor Y)).map m) V hm W hW

/-- On the part of `X` of dimension `n`, `D_{Y←X} ⊗ D_X ⊗ ω⁻¹[dim X]` lives in degree `-n`. -/
theorem isZero_sectionsSupportedIn_transferSecondTerm {j : ℤ} (hj : j ≠ -(p.1 : ℤ)) :
    IsZero (sectionsSupportedIn ((transferSecondTensor g).obj ((dualityComplex X).X j))
      (dimensionPairLocus g p)) :=
  (isLocalAlong_transferSecondTensor g).isZero_sectionsSupportedIn_obj
    (V := dimensionLocus X p.1) inf_le_left fun _ hW =>
      ⟨fun a b => TopCat.Presheaf.section_ext
        (⟨((dualityComplex X).X j).val.presheaf, ((dualityComplex X).X j).isSheaf⟩ :
          TopCat.Sheaf AddCommGrpCat X.left.toTopCat) _ a b fun _ hx =>
        (AddCommGrpCat.subsingleton_of_isZero (isZero_stalkAb_sectionsSupportedIn (dualityTarget X)
          (notMem_dualityLocus le_rfl hj (hW hx)))).elim _ _⟩

/-- On the part of `X` of dimension `n`, the term of degree `-n` of
`D_{Y←X} ⊗ D_X ⊗ ω⁻¹[dim X]` is `D_{Y←X} ⊗ D_X ⊗ ω⁻¹`. -/
theorem nonempty_transferSecondTerm_iso :
    Nonempty (sectionsSupportedIn
        ((transferSecondTensor g).obj ((dualityComplex X).X (-(p.1 : ℤ))))
        (dimensionPairLocus g p) ≅
      sectionsSupportedIn ((transferSecondTensor g).obj (dualityTarget X))
        (dimensionPairLocus g p)) :=
  ⟨@asIso _ _ _ _ _ ((isLocalAlong_transferSecondTensor g).isIso_sectionsSupportedInMap_map_ι
    (dualityTarget X) (V := dualityLocus X (-(p.1 : ℤ)))
      (inf_le_left.trans (le_dualityLocus_neg le_rfl) :
        dimensionPairLocus g p ≤ dualityLocus X (-(p.1 : ℤ))))⟩

omit [Smooth X.hom] in
/-- Over the part of `Y` of dimension `m`, the term of degree `-m` of
`D_{X→Y} ⊗ D_Y ⊗ ω⁻¹[dim Y]` is `D_{X→Y} ⊗ D_Y ⊗ ω⁻¹`. -/
theorem nonempty_transferFirstTerm_iso :
    Nonempty (sectionsSupportedIn
        ((transferFirstTensor g).obj ((dualityComplex Y).X (-(p.2 : ℤ))))
        (dimensionPairLocus g p) ≅
      sectionsSupportedIn ((transferFirstTensor g).obj (dualityTarget Y))
        (dimensionPairLocus g p)) :=
  ⟨@asIso _ _ _ _ _ ((isLocalAlong_transferFirstTensor g).isIso_sectionsSupportedInMap_map_ι
    (dualityTarget Y) (V := dualityLocus Y (-(p.2 : ℤ)))
      (fun _ hx => le_dualityLocus_neg le_rfl hx.2))⟩

/-- With `D_{Y←X}` flat from the right, `D_{Y←X} ⊗ I_X` computes
`D_{Y←X} ⊗ D_X ⊗ ω⁻¹[dim X]`. -/
theorem quasiIso_transferSecondTensor_dualityResolutionι
    (hflat : (transferBimoduleLeft g).IsStalkFlat) :
    QuasiIso (((transferSecondTensor g).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (dualityResolutionι X)) := by
  have := RelativeBimodule.preservesMonomorphisms_secondTensor
    (hasConstants_transferBimoduleLeft g) (isTensorPair_biOperators X)
    (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X)
    (rfl : (secondFactor X).hom = secondFactorPresheaf X ≫ toBiOperatorSheaf X) hflat
  have : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X.left.toTopCat)
      (toBiOperatorSheaf X) :=
    inferInstanceAs (Presheaf.IsLocallyInjective (Opens.grothendieckTopology X.left)
      (toBiOperatorSheaf X))
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.left.toTopCat)
      (toBiOperatorSheaf X) :=
    inferInstanceAs (Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.left)
      (toBiOperatorSheaf X))
  have := RelativeBimodule.isLeftAdjoint_secondTensor (toE := toBiOperatorSheaf X)
    (hasConstants_transferBimoduleLeft g) (isTensorPair_biOperators X)
    (rfl : (firstFactor X).hom = firstFactorPresheaf X ≫ toBiOperatorSheaf X)
    (rfl : (secondFactor X).hom = secondFactorPresheaf X ≫ toBiOperatorSheaf X)
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels (transferSecondTensor g)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _

end SatakePackage.ClassicalLanglands

end
