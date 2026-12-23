import Canon.Lemmas.LanglandsSatake.Convolution.LiftImageVanishing
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedProducts
import Canon.Lemmas.LanglandsSatake.Pinning.ChernNaturality
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Universal
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ProperSmooth
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.SupportedImage
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.SupportedPart

/-!
# Products with pullbacks of classes along smooth maps

A class on a closed subset `Z` of `X` pulls back along a smooth map `f : Y ⟶ X`: it acts by cup
product on the cohomology of every holonomic complex on `Y` supported on `f⁻¹(Z)`. The space `Y`
need not be proper.

## Main definitions and results

* `SatakeTheory.IsPullbackCup`: the cup product with the pullback of a class.
* `SatakeTheory.existsUnique_isPullbackCup`: it exists and is unique.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  DerivedCategory LanglandsStatement LanglandsSatake TopologicalSpace
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

section Definition

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] [Smooth Y.hom] {Z : Set X.left} (hZ : IsClosed Z)

/-- The map from the structure sheaf of `Y` to the inverse image of the constant sheaf on `Z`. -/
def toInverseImageConstant (f : Y ⟶ X) : (singleFunctor _ 0).obj (structureModule Y) ⟶
    (derivedInverseImage f).obj (constantComplex X hZ) :=
  (derivedInverseImageStructureModuleIso f).inv ≫
    (derivedInverseImage f).map (toConstantComplex X hZ)

variable {hZ}

/-- The class `g'` in the cohomology of a complex `N` on `Y` is the cup product `f^*x ∪ g` of `g`
with the pullback of a class `x` on `Z` along a smooth map `f : Y ⟶ X`: the class `g` comes from a
map `r` from the inverse image of the constant sheaf on `Z`, and `g'` from the composite of the
inverse image of `x` with `r`. -/
def IsPullbackCup (f : Y ⟶ X) {a : ℕ} (x : closedCohomology X hZ a)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (g : (singleFunctor _ 0).obj (structureModule Y) ⟶ N)
    (g' : ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) N (a : ℤ)) : Prop :=
  ∃ r : (derivedInverseImage f).obj (constantComplex X hZ) ⟶ N,
    toInverseImageConstant hZ f ≫ r = g ∧
      toInverseImageConstant hZ f ≫ ShiftedHom.map (C := DerivedCategory _) x
        (derivedInverseImage (X := Y) (Y := X) f) ≫ r⟦(a : ℤ)⟧' = g'

end Definition

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  (hX : smoothSeparated k X) (hY : smoothSeparated k Y) (f : Y ⟶ X) [Smooth f.left]
  {Z : Set X.left} (hZ : IsClosed Z)

include hX hY in
/-- The right adjoint of the inverse image along a smooth map takes holonomic complexes supported
on the preimage of `Z` to holonomic complexes supported on `Z`. -/
theorem holonomicOn_kInjectiveDerived
    [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicOn Y ⟨f.left ⁻¹' Z, hZ.preimage f.left.continuous⟩ N) :
    holonomicOn X ⟨Z, hZ⟩ ((kInjectiveDerived (transferBimodule f).sheafHom).obj N) := by
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  have : (holonomicOn X ⟨Z, hZ⟩).IsTriangulated := inferInstanceAs ((holonomicComplexes X ⊓
    supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).IsTriangulated)
  have : (holonomicOn X ⟨Z, hZ⟩).IsClosedUnderIsomorphisms :=
    inferInstanceAs ((holonomicComplexes X ⊓ supportOutside (Closeds.compl ⟨Z, hZ⟩)
      (differentialOperatorSheaf X)).IsClosedUnderIsomorphisms)
  let R := kInjectiveDerived (transferBimodule f).sheafHom
  let S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf Y)) := fun K =>
    IsHolonomicDModule K ∧ IsZeroOn K (f.left ⁻¹ᵁ ⟨Zᶜ, hZ.isOpen_compl⟩)
  have : S.IsClosedUnderIsomorphisms := ⟨fun e h => ⟨IsHolonomicDModule.prop_of_iso e h.1,
    isZeroOn_iff_isZero_restrictModules.2 ((isZeroOn_iff_isZero_restrictModules.1 h.2).of_iso
      ((restrictModules _ _).mapIso e.symm))⟩⟩
  have h0 K (hK : S K) : holonomicOn X ⟨Z, hZ⟩ (R.obj ((singleFunctor _ 0).obj K)) :=
    ⟨holonomicComplexes_kInjectiveDerived hY hX f hK.1,
      (CupTransfer.supportOutside_iff_supportedOn hZ _).2 fun i x hx =>
        isZero_stalk_homology_kInjectiveDerived hY hX f hK.1 hK.2 i hx⟩
  have h1 (n : ℤ) K (hK : S K) : holonomicOn X ⟨Z, hZ⟩ (R.obj ((singleFunctor _ n).obj K)) :=
    ObjectProperty.prop_of_iso _
      ((R.commShiftIso (-n)).symm.app _ ≪≫
        R.mapIso (((singleFunctors _).shiftIso (-n) n 0 (by omega)).app K))
      ((holonomicOn X ⟨Z, hZ⟩).le_shift (-n) _ (h0 K hK))
  have h2 i : S ((homologyFunctor _ i).obj N) :=
    ⟨hN.1.2 i, isZeroOn_homology_of_isZero_restrict hN.2 i⟩
  obtain ⟨⟨⟨⟨a, ha⟩, b, hb⟩, -⟩, -⟩ := hN
  exact prop_of_homology_mem ((holonomicOn X ⟨Z, hZ⟩).inverseImage R) S h1 N a b fun i _ _ => h2 i

variable [IsProper X.hom]

include hY in
/-- **The universal property of the inverse image of the constant sheaf** on `Z` along a smooth map:
maps from it to a complex supported on the preimage of `Z` are classes of that complex. -/
theorem bijective_toInverseImageConstant_comp
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicOn Y ⟨f.left ⁻¹' Z, hZ.preimage f.left.continuous⟩ N) :
    Function.Bijective fun r : (derivedInverseImage f).obj (constantComplex X hZ) ⟶ N =>
      toInverseImageConstant hZ f ≫ r := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  have hX : smoothSeparated k X := ⟨‹_›, inferInstance, inferInstance⟩
  have h := holonomicOn_kInjectiveDerived hX hY f hZ hN
  let adj := derivedInverseImageAdjunction f
  let θ := derivedInverseImageStructureModuleIso f
  have e : (fun r : (derivedInverseImage f).obj (constantComplex X hZ) ⟶ N =>
      toInverseImageConstant hZ f ≫ r) = fun r => θ.homCongr (Iso.refl N)
        ((adj.homEquiv _ N).symm (toConstantComplex X hZ ≫ adj.homEquiv _ N r)) :=
    funext fun r => by
      rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
      exact (Category.assoc _ _ _).trans (congrArg (θ.inv ≫ ·) (Category.comp_id _).symm)
  rw [e]
  exact (((adj.homEquiv _ N).symm.trans (θ.homCongr (Iso.refl N))).bijective.comp
    ((bijective_toConstantComplex_comp h.1 h.2).comp (adj.homEquiv _ N).bijective))

include hY in
variable {f hZ} in
/-- **The cup product with the pullback of a class** along a smooth map exists and is unique, for
every class of a holonomic complex supported on the preimage of `Z`. -/
theorem existsUnique_isPullbackCup {a : ℕ} (x : closedCohomology X hZ a)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicOn Y ⟨f.left ⁻¹' Z, hZ.preimage f.left.continuous⟩ N)
    (g : (singleFunctor _ 0).obj (structureModule Y) ⟶ N) :
    ∃! g', IsPullbackCup f x g g' := by
  have h := bijective_toInverseImageConstant_comp hY f hZ hN
  obtain ⟨r, hr⟩ := h.2 g
  refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
  rintro _ ⟨r', hr', rfl⟩
  rw [h.1 (hr'.trans hr.symm)]

end SatakeTheory

end
