import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ProductSystems
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.Proofs.ExtendedSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.SingleCrystals

/-!
# Extending maps of crystals on powers of a curve

Let `X` be a proper scheme with affine opens `W₀` and `W₁` that cover it, such that their
intersection is where a function on `W₁` is invertible.  The crystals of differential operators with
zeros of growing order outside `W₀` form a system that shrinks off `W₀`.  So a map of crystals on a
product of such opens extends to the power of `X` when its source is an exterior product of such
crystals and the order of the zeros grows.

## Main results

* `SatakeTheory.CoarseFunctor.ShrinksOff.exists_extension`: extension of maps from a system.
* `SatakeTheory.CoarseFunctor.shrinksOff_poleModules`: the crystals of operators with zeros.

-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne CategoryTheory.Triangulated.CompactThick
open CategoryTheory.Limits (IsZero IsLimit Fan)
open LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

section

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {U T : Prestack k} {j : U ⟶ T}

/-- **Maps over the source of an affine inclusion come from lower terms** of a system that shrinks
off it. -/
theorem ShrinksOff.exists_extension {P : ℤ ⥤ ColoursQCoh hm T} (hP : ShrinksOff j P)
    {P' : ℤ ⥤ StableHomotopy (isStableCategory_qcoh T)} (e : P' ⋙ hoToColours hm T ≅ P) {n : ℤ}
    {K : StableHomotopy (isStableCategory_qcoh T)}
    (v : (hoPull j).obj (P'.obj n) ⟶ (hoPull j).obj K) :
    ∃ (m : ℤ) (h : m ≤ n) (φ : P'.obj m ⟶ K),
      (hoPull j).map φ = (hoPull j).map (P'.map (homOfLE h)) ≫ v := by
  obtain ⟨R, adj, _, _, -⟩ := hP.isAffineInclusion.exists_pushforward hm
  let E : StableHomotopy (isStableCategory_qcoh T) ⥤ ColoursQCoh hm T := hoToColours hm T
  let E' : StableHomotopy (isStableCategory_qcoh U) ⥤ ColoursQCoh hm U := hoToColours hm U
  have : E.IsEquivalence := isEquivalence_underlyingToColours _
  have : E'.IsEquivalence := isEquivalence_underlyingToColours _
  exact exists_map_eq_of_square (L' := hoPull j) (E := E) (E' := E')
    (Tori.hoToColoursSquare hm j) (exists_extension_of_adjunction adj
      (fun T hT => ⟨_, (pullbackColourMap hm j).map_distinguished _ hT⟩) (P' ⋙ E)
      (fun K hK => eventuallyOrthogonal_of_iso e.symm (hP.eventuallyOrthogonal K hK)) _)

end

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- The crystals of operators with zeros outside an affine open are eventually orthogonal to the
crystals that vanish on this open. -/
private theorem eventuallyOrthogonal_poleModules {k : Type u} [Field k] [CharZero k]
    (X : (smoothSeparatedFiniteType k).FullSubcategory) [X.obj.left.IsSeparated]
    [HasDerivedCategory.{w} (DModule X.obj)]
    {E : DerivedCategory (DModule X.obj) ⥤
      StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    (hE : IsCrystalComparison X E) {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀)
    (h₁ : IsAffineOpen W₁) (hW : W₀ ⊔ W₁ = ⊤) {s : Γ(X.obj.left, W₁)}
    (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁)
    {K : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    (hK : IsZero ((sheafPullback (openDeRham W₀)).obj K)) :
    eventuallyOrthogonal (poleModules hs.ge h₀ h₁ ⋙ DerivedCategory.singleFunctor _ 0 ⋙ E) K := by
  have h := eventuallyOrthogonal_comp fun n =>
    exists_map_comp_eq_zero_of_isZero X h₀ h₁ hW hs hE hK (n := n)
  exact h

variable {k : Type u} [Field k] [CharZero k] (X : (smoothSeparatedFiniteType k).FullSubcategory)
  [IsProper X.obj.hom] [X.obj.left.IsSeparated] [HasDerivedCategory.{w} (DModule X.obj)]
  {E : DerivedCategory (DModule X.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : IsCrystalComparison X E)

include hE in
/-- **The crystals of operators with zeros outside an affine open** shrink off this open. -/
theorem shrinksOff_poleModules [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W₀ W₁ : X.obj.left.Opens}
    (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) (hW : W₀ ⊔ W₁ = ⊤) {s : Γ(X.obj.left, W₁)}
    (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁) :
    ShrinksOff (openDeRham W₀) ((poleModules hs.ge h₀ h₁ ⋙ DerivedCategory.singleFunctor _ 0 ⋙ E) ⋙
      hoToColours hm (schemePrestack X.obj).deRham) := by
  obtain ⟨a, b, c⟩ := isAffineMorphism_openDeRham h₀
  have : E.IsEquivalence := hE.isEquivalence
  have (Y : Prestack k) : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  refine ⟨exists_isPerfectCover_schemeDeRham X.obj, ⟨a, b, c⟩, fun n => ?_, fun K hK => ?_⟩
  · have := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
    have : IsNoetherian X.obj.left := {}
    exact factorsFiniteSums_single (E ⋙ hoToColours hm (schemePrestack X.obj).deRham)
      (isCoherentDModule_glued h₀ h₁ hW (Units.isUnit _))
  · let Z := (schemePrestack X.obj).deRham
    let E₁ : DerivedCategory (DModule X.obj) ⥤ StableHomotopy (isStableCategory_qcoh Z) := E
    let E₂ : StableHomotopy (isStableCategory_qcoh Z) ⥤ ColoursQCoh hm Z := hoToColours hm Z
    have : E₂.IsEquivalence := isEquivalence_underlyingToColours _
    let E₃ : StableHomotopy (isStableCategory_qcoh (schemePrestack (openOver W₀)).deRham) ⥤
      ColoursQCoh hm (schemePrestack (openOver W₀)).deRham := hoToColours hm _
    have : E₃.IsEquivalence := isEquivalence_underlyingToColours _
    exact eventuallyOrthogonal_of_square (L' := hoPull (openDeRham W₀)) (E := E₂) (E' := E₃)
      (Tori.hoToColoursSquare hm (openDeRham W₀))
      (P := poleModules hs.ge h₀ h₁ ⋙ DerivedCategory.singleFunctor _ 0 ⋙ E₁)
      (fun _ => eventuallyOrthogonal_poleModules X (E := E₁) hE h₀ h₁ hW hs) hK

end SatakeTheory.CoarseFunctor
