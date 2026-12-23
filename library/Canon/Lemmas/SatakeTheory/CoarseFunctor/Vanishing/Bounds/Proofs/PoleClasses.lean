import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PoleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.BoundedClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.FlatCrystals

/-!
# Classes of crystals of operators with poles

The crystals of differential operators on a curve with poles at a point are connective and bounded
at field points.  Those for the bounds `n` and `-n` for the poles are values of one functor.

## Main results

* `SatakeTheory.CoarseFunctor.toSkeleton_poleCrystals_mem`: connective and bounded classes.
* `SatakeTheory.CoarseFunctor.exists_iso_poleCrystals_neg`: the crystals for the bounds `n` and `-n`.
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open InfinityCat LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement SatakeTheory.Tori
open LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The objects for the bounds `n` and `-n` for the poles are values of one functor. -/
theorem IsPowerBasis.exists_iso_poleVectors_neg {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [X.left.IsSeparated] {W₀ W₁ : X.left.Opens}
    (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) {s : Γ(X.left, W₁)}
    (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s) {C D : Type*} [Category* C] [MonoidalCategory C]
    [Category* D] [Preadditive D] [Linear k D] [MonoidalCategory D] {Ψ : DModule X ⥤ C} {G : C ⥤ D}
    {σ : Γ(X.left, W₁) →+* PowerSeries k} {δ : ℕ → (𝟙_ D ⟶ (Ψ ⋙ G).obj (extendOperators h₁))}
    (hδ : IsPowerBasis h₁ (Ψ ⋙ G) σ s δ) (hσ : σ s = PowerSeries.X)
    [∀ n : ℤ, IsIso ((Ψ ⋙ G).map (gluedSnd h₀ h₁ (polePower hs n)))] [G.LaxMonoidal]
    (hm : ∀ {n m e : ℤ} (_ : n + m = e), ∃ ν : Ψ.obj (glued h₀ h₁ (polePower hs (-e))) ⟶
      Ψ.obj (glued h₀ h₁ (polePower hs (-n))) ⊗ Ψ.obj (glued h₀ h₁ (polePower hs (-m))),
      ∀ l, poleCoef h₀ h₁ hs δ e l ≫ G.map ν = ∑ i ∈ Finset.Icc (-n) (l + m),
        vectorMul G (poleCoef h₀ h₁ hs δ n i) (poleCoef h₀ h₁ hs δ m (l - i))) (n : ℤ) :
    ∃ t : (hδ.poleVectors h₀ h₁ hs hσ hm).obj (-n) ≅ Ψ.obj ((poleModules hs h₀ h₁).obj n),
      ∀ h : -n ≤ n, (hδ.poleVectors h₀ h₁ hs hσ hm).incl h ≫ t.hom =
        Ψ.map ((poleModules hs h₀ h₁).map (homOfLE h)) :=
  ⟨(poleModules hs h₀ h₁ ⋙ Ψ).mapIso (eqToIso (neg_neg n)), fun h =>
    ((poleModules hs h₀ h₁ ⋙ Ψ).map_comp (homOfLE (neg_le_neg h)) _).symm⟩

attribute [local instance] preadditiveColours monoidalPreadditiveColours linearColours
  monoidalLinearColours smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {X : (smoothSeparatedFiniteType k).FullSubcategory} {x : smoothPoint k ⟶ X}
  {z : point k ⟶ (schemePrestack X.obj).deRham} (hR : ExtendsReductionPoints E)
  (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom) [X.obj.left.IsSeparated]
  {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  (hW : W₀ ⊔ W₁ = ⊤) (hx : ratPointImage x.hom ∈ W₁) {s : Γ(X.obj.left, W₁)}
  (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁) {σ : Γ(X.obj.left, W₁) →+* PowerSeries k}
  {δ : ℕ → (𝟙_ _ ⟶ (colourOf hm E X ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ _ σ s δ) (hσ : σ s = PowerSeries.X)

/-- **The crystals for the bounds `n` and `-n`** for the poles are values of one functor. -/
theorem exists_iso_poleCrystals_neg (n : ℤ) :
    ∃ t : (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).obj (-n) ≅
        (colourOf hm E X).obj ((poleModules hs.ge h₀ h₁).obj n), ∀ h : -n ≤ n,
      (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).incl h ≫ t.hom =
        (colourOf hm E X).map ((poleModules hs.ge h₀ h₁).map (homOfLE h)) :=
  have := isIso_fibreColour_gluedSnd hm hR hz h₀ h₁ hx hs
  hδ.exists_iso_poleVectors_neg h₀ h₁ hs.ge hσ
    ((hasPoleProducts_colourOf hm hR h₀ h₁ hW hs).exists_mul h₀ h₁ hs.ge hδ hσ
      (nonempty_colourOf_structureSheaf_iso hm hR).some
      (isIso_fibreColour hm hR hz h₁ hx _ (isIso_operatorSections_extendUnit h₁ _ le_rfl))) n

/-- **The crystals of operators with poles** at a point are connective and bounded at field
points. -/
theorem toSkeleton_poleCrystals_mem [IsAlgClosed k] (hE : ∀ X, IsCrystalComparison X (E X))
    (n : ℤ) :
    toSkeleton ((poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).obj n) ∈ connectiveClasses _ ∧
      toSkeleton ((poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).obj n) ∈ boundedClasses _ :=
  ⟨⟨_, connectiveHo_singleCrystal (hE X) (glued h₀ h₁ (polePower hs.ge (-n))), rfl⟩,
    ⟨_, fieldBound_flatCrystal hE hR.nonempty_pullback_iso
      (flatDModules_poleModules hs.ge h₀ h₁ hW (-n)), rfl⟩⟩

end SatakeTheory.CoarseFunctor

end
