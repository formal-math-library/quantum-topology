import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.GapCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalBasis
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UniversalCofibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.CofibreMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ConstantMaps

/-!
# The crystal of the gaps

Let `t` be a uniformizer at a point `x` of a smooth projective curve, and let `J` be a set of
integers, bounded below, such that every Laurent series agrees outside `J` with the expansion of
exactly one function that is regular away from `x`.  Then the maps from the crystal of operators
with poles of order at most `n` at `x` to the shifts of the structure sheaf are given by their
coefficients in the degrees outside `J`, for large `n`.  So the cofibre of these coefficients is
compact and has no maps to constant crystals.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_poleCrystals_coef`: the coefficients of the maps.
* `SatakeTheory.CoarseFunctor.exists_gapCrystal`: the cofibre.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  Opposite SSet MonoidalCategory Pretriangulated LaurentSeries
open DerivedCategory (singleFunctor)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open ClassicalLanglands hiding schemePrestack
open LanglandsSpectral.RankOne LanglandsSpectral
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap
  commShiftToColours isTriangulated_toColours
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section Units

variable {k : Type u} [Field k] [CharZero k]

/-- The structure sheaf of the point has no maps to its shifts. -/
theorem subsingleton_hom_unitObject_shift {m : ℤ} (h : m ≠ 0) :
    Subsingleton (unitObject (point k) ⟶ (unitObject (point k))⟦m⟧) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨O', hO', -, -, -, -, hsh⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  subst hO'
  refine subsingleton_of_forall_eq 0 fun f => ?_
  let e := (shiftFunctorZero (StableHomotopy (isStableCategory_qcoh (point k))) ℤ).app
    (unitObject (point k))
  have h' : e.hom ≫ f = 0 := hsh 0 m h.symm (e.hom ≫ f)
  exact (cancel_epi e.hom).1 (h'.trans comp_zero.symm)

/-- The unit over the point has no maps to its shifts. -/
theorem subsingleton_hom_unit_shift [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {m : ℤ} (h : m ≠ 0) :
    Subsingleton (𝟙_ (ColoursQCoh hm (point k)) ⟶ (𝟙_ (ColoursQCoh hm (point k)))⟦m⟧) := by
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm (point k)
  have := subsingleton_hom_map_shift (toColours hm (point k)) (subsingleton_hom_unitObject_shift h)
  exact (e.homCongr ((shiftFunctor _ m).mapIso e)).symm.subsingleton

/-- An equivalence to crystals keeps the absence of maps to a shift. -/
theorem subsingleton_hom_crystal_shift [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      HasDerivedCategory.{w} (DModule X.obj)]
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    {X : (smoothSeparatedFiniteType k).FullSubcategory} (hE : IsCrystalComparison X (E X))
    {K L : DerivedCategory (DModule X.obj)} {m : ℤ} (h : Subsingleton (K ⟶ L⟦m⟧)) :
    Subsingleton ((E X).obj K ⟶ ((E X).obj L)⟦m⟧) := by
  have : (E X).IsEquivalence := hE.isEquivalence
  obtain ⟨e⟩ := StableHomotopy.nonempty_shift_iso (isStableCategory_qcoh _)
    (hE.isShift (K := L) (K' := L⟦m⟧) (Iso.refl _) (F := ((E X).obj L).as.as) (Iso.refl _)
      (F' := ((E X).obj (L⟦m⟧)).as.as) (Iso.refl _))
  exact e.homToEquiv.subsingleton_congr.2 (E X).map_surjective.subsingleton

end Units

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {X : (smoothSeparatedFiniteType k).FullSubcategory} {x : smoothPoint k ⟶ X}
  {z : point k ⟶ (schemePrestack X.obj).deRham} (hR : ExtendsReductionPoints E)
  (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom) [X.obj.left.IsSeparated]
  [IsSmoothProjectiveCurve X.obj.hom] [AlgebraicGeometry.IsIntegral X.obj.left]
  [IsDiscreteValuationRing (X.obj.left.presheaf.stalk (ratPointImage x.hom))]
  {t : X.obj.left.presheaf.stalk (ratPointImage x.hom)} (ht : IsUniformizerAt x.hom t)
  {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  (hW₀ : ∀ y, y ∈ W₀ ↔ y ≠ ratPointImage x.hom) (hW : W₀ ⊔ W₁ = ⊤)
  [Nonempty W₀] [Nonempty W₁] [Nonempty (W₀ ⊓ W₁ : X.obj.left.Opens)]
  (hx : ratPointImage x.hom ∈ W₁) {s : Γ(X.obj.left, W₁)}
  (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁) (hst : X.obj.left.presheaf.germ W₁ _ hx s = t)
  {σ : Γ(X.obj.left, W₁) →+* PowerSeries k}
  {δ : ℕ → (𝟙_ _ ⟶ (colourOf hm E X ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ _ σ s δ) (hσ : σ s = PowerSeries.X)
  (hσ' : ∀ f, ht.laurentExpansion (X.obj.left.germToFunctionField W₁ f) = σ f)
  (hE : IsCrystalComparison X (E X))

include hE hR hW₀ hst hσ' in
/-- **Maps from the crystals of operators with poles to the shifts of the functions** are given by
their coefficients outside the gaps. -/
theorem bijective_poleCrystals_coef {J : Set ℤ} {M n : ℤ} (hJ : ∀ m ∈ J, -M ≤ m)
    (hn : M ≤ n) (h : ∀ w : k⸨X⸩, ∃ a : Γ(X.obj.left, W₀), ∀ m ∉ J,
      (ht.laurentExpansion (X.obj.left.germToFunctionField W₀ a)).coeff m = w.coeff m)
    (h' : ∀ a : Γ(X.obj.left, W₀), (∀ m ∉ J,
      (ht.laurentExpansion (X.obj.left.germToFunctionField W₀ a)).coeff m = 0) → a = 0) (m : ℤ) :
    Function.Bijective fun (f : (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).obj n ⟶
        ((colourOf hm E X).obj (DModule.structureSheaf X.obj))⟦m⟧)
        (i : {i : ℤ // -n ≤ i ∧ i ∉ J}) =>
      (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).coef n i ≫ (pullbackColourMap hm z).map f := by
  have := isIso_fibreColour_gluedSnd hm hR hz h₀ h₁ hx hs
  have := isIso_fibreColour hm hR hz h₁ hx (extendUnit h₁ (DModule.structureSheaf X.obj))
    (isIso_operatorSections_extendUnit h₁ _ le_rfl)
  have : (E X).IsEquivalence := hE.isEquivalence
  obtain ⟨i⟩ := nonempty_colourOf_structureSheaf_iso hm hR (X := X)
  let G := pullbackColourMap hm z
  let j : G.obj ((colourOf hm E X).obj (DModule.structureSheaf X.obj)) ≅ 𝟙_ _ :=
    G.mapIso i ≪≫ (Functor.Monoidal.εIso G).symm
  refine bijective_comp_shift ?_ (fun m hm₀ => ?_) (fun m hm₀ => ?_) m
  · refine (Function.Bijective.of_comp_iff _ (g := (colourOf hm E X).map)
      ⟨(colourOf hm E X).map_injective, (colourOf hm E X).map_surjective⟩).1 ?_
    exact hδ.bijective_poleCoef_gaps ht h₀ h₁ hW₀ hW hs.ge hx hst hσ hσ'
      (fun a b ha => exists_eq_smul_of_ne_zero j.symm (exists_eq_smul_unit hm) ha b) hJ hn h h'
  · exact subsingleton_hom_map_shift (toColours hm _) (subsingleton_hom_crystal_shift hE
      (subsingleton_hom_shift_poleModules ht h₀ h₁ hW₀ hW hs.ge hx hst hJ (neg_le_neg hn) h hm₀))
  · have := subsingleton_hom_unit_shift hm hm₀
    exact (((G.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso j).homToEquiv
      (Z := 𝟙_ _)).subsingleton

include hE hR hW₀ hst hσ' in
/-- **The crystal of the gaps**: the coefficients outside `J` of the operators with poles, as maps
from an object with a universal vector, have a cofibre that is compact and without maps to constant
crystals. -/
theorem exists_gapCrystal {J : Set ℤ} {M n : ℤ} (hJ : ∀ m ∈ J, -M ≤ m)
    (hn : M ≤ n) (h : ∀ w : k⸨X⸩, ∃ a : Γ(X.obj.left, W₀), ∀ m ∉ J,
      (ht.laurentExpansion (X.obj.left.germToFunctionField W₀ a)).coeff m = w.coeff m)
    (h' : ∀ a : Γ(X.obj.left, W₀), (∀ m ∉ J,
      (ht.laurentExpansion (X.obj.left.germToFunctionField W₀ a)).coeff m = 0) → a = 0)
    {s₀ : ColoursQCoh hm (schemePrestack X.obj).deRham}
    {u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj s₀}
    (hu : (pullbackColourMap hm z).IsUniversalArrowTo u) {ι : Type*} [Finite ι]
    (e : ι ≃ {i : ℤ // -n ≤ i ∧ i ∉ J}) :
    ∃ (v : ι → (s₀ ⟶ (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).obj n))
      (K : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham))
      (q : (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).obj n ⟶ (toColours hm _).obj K) (ε : _),
      (∀ i, u ≫ (pullbackColourMap hm z).map (v i) =
        (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).coef n (e i)) ∧
      Triangle.mk (biproduct.desc v) q ε ∈ distTriang _ ∧
      factorsFiniteSums.{u} _ K ∧ ∀ V, Subsingleton (K ⟶ (hoPull (toPoint _)).obj V) := by
  let P := poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ
  let G := pullbackColourMap hm z
  let L := toColours hm (schemePrestack X.obj).deRham
  have : IsNoetherian X.obj.left :=
    SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  have : (E X).IsEquivalence := hE.isEquivalence
  have := hasCoproductsColours hm (point k)
  have := hasCoproductsColours hm (schemePrestack X.obj).deRham
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) G :=
    Tori.preservesCoproducts_pullbackColourMap z J
  choose v hv using fun i => (hu (P.obj n)).2 (P.coef n (e i))
  obtain ⟨K, q, ε, hT⟩ := exists_distTriang_obj L (biproduct.desc v)
  have hs₀ : factorsFiniteSums.{u} _ s₀ := factorsFiniteSums_of_isUniversalArrowTo hu
    (factorsFiniteSums_of_exactPairing (isPerfectArtinStack_pointPrestack k) (𝟙_ _) (𝟙_ _))
  have hK : factorsFiniteSums.{u} _ K := Triangulated.factorsFiniteSums_of_fullyFaithful (F := L)
    ((factorsFiniteSums.{u} _).ext_of_isTriangulatedClosed₃ _ hT (factorsFiniteSums_biproduct hs₀)
      (factorsFiniteSums_single (E X ⋙ L)
        (isCoherentDModule_glued h₀ h₁ hW (σ := polePower hs.ge (-n)) (Units.isUnit _))))
  have hc (m : ℤ) := subsingleton_hom_cofibre (fun m => bijective_comp_of_isUniversalArrowTo hu e hv
    (bijective_poleCrystals_coef hm hR hz ht h₀ h₁ hW₀ hW hx hs hst hδ hσ hσ' hE hJ hn h h' m)) hT m
  refine ⟨v, K, q, ε, hv, hT, hK, subsingleton_hom_map_toPoint hK rfl fun m => ?_⟩
  obtain ⟨e₁⟩ := nonempty_colourOf_structureSheaf_iso hm hR (X := X)
  obtain ⟨e₂⟩ := nonempty_toColours_unitObject_iso hm (schemePrestack X.obj).deRham
  exact subsingleton_hom_of_map_shift L (e₂ ≪≫ e₁.symm) (hc m)

end SatakeTheory.CoarseFunctor

end
