import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PoleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OperatorFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OperatorPowers

/-!
# Bases of the fibres of the crystals of operators

The fibre of the crystal of the operators near a point of a curve has vectors that are dual to the
powers of a uniformiser.  So they give the coefficients at the point for the crystals of operators
with poles there.  Without poles these are the crystal of all operators.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isPowerBasis`: vectors dual to the powers of a uniformiser.
* `SatakeTheory.CoarseFunctor.exists_iso_poleCrystals_zero`: operators without poles.
-/

universe w u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat Opposite SSet
open DerivedCategory (singleFunctor)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Operators

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)

/-- Restriction of operators is the product with the unit. -/
theorem extendRestrict_operatorModule {W W' : X.left.Opens} (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (h : W' ≤ W) :
    extendRestrict hW hW' h (operatorModule X) = timesOperator hW hW' h 1 := by
  refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (timesOperator_one hW).symm).trans
    ((timesSectionHom_extendRestrict hW hW hW' le_rfl h (M := operatorModule X)
      (1 : OperatorsOn W)).trans ?_))
  exact congrArg (timesSectionHom hW hW' h (M := operatorModule X)) (map_one (resOperators h))

/-- **Operators are glued from two affine opens.** -/
theorem exists_glued_one_iso (hW : W₀ ⊔ W₁ = ⊤) : ∃ e : operatorModule X ≅ glued h₀ h₁ 1,
    e.inv ≫ extendUnit h₁ (operatorModule X) = gluedSnd h₀ h₁ 1 := by
  have h := isPullback_extendUnit (operatorModule X) h₀ h₁ hW
  rw [extendRestrict_operatorModule, extendRestrict_operatorModule] at h
  exact ⟨h.isoIsPullback _ _ (isPullback_glued h₀ h₁ 1), h.isoIsPullback_inv_snd _ _ _⟩

end Operators

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveColours monoidalPreadditiveColours linearColours monoidalLinearColours

variable {k : Type u} [Field k] [CharZero k]
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {X : (smoothSeparatedFiniteType k).FullSubcategory} {x : smoothPoint k ⟶ X}
  {z : point k ⟶ (schemePrestack X.obj).deRham} (hR : ExtendsReductionPoints E)
  (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom) [X.obj.left.IsSeparated]

include hR hz in
/-- **The fibre of the operators near a point of a curve** has vectors dual to the powers of a
uniformiser. -/
theorem exists_isPowerBasis (hE : ∀ X, IsCrystalComparison X (E X))
    (hL : ∀ X K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
    [SmoothOfRelativeDimension 1 X.obj.hom] {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    {hx : ratPointImage x.hom ∈ W} {s : Γ(X.obj.left, W)}
    (hs : IsUniformizerAt x.hom (X.obj.left.presheaf.germ W _ hx s)) :
    ∃ δ : ℕ → (𝟙_ _ ⟶ (colourOf hm E X ⋙ pullbackColourMap hm z).obj (extendOperators hW)),
      IsPowerBasis hW _ (seriesAt hs) s δ := by
  have hO (Y) : Nonempty ((crystalOf E Y).obj (DModule.structureSheaf Y.obj) ≅
      unitObject (schemePrestack Y.obj).deRham) := by
    obtain ⟨Φ, Λ, hΦ, -, h⟩ := hR
    obtain ⟨s, l, hs, hl, ⟨e⟩⟩ := h Y
    exact nonempty_structureSheaf_iso hΦ hs hl e
  obtain ⟨δ, h₁, h₂, h₃⟩ := exists_operatorFibre hE hL hR.nonempty_pullback_iso hO hz hW hs
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm (point k)
  have hδ : IsPowerBasis hW (crystalOf E X ⋙ hoPull z) (seriesAt hs) s δ := ⟨h₁, h₂, h₃⟩
  let τ : (crystalOf E X ⋙ hoPull z) ⋙ toColours hm _ ≅ colourOf hm E X ⋙ pullbackColourMap hm z :=
    Functor.isoWhiskerLeft (crystalOf E X) (toColoursPull hm z)
  exact ⟨_, (isPowerBasis_map_iff τ e.symm).2 hδ⟩

omit hD in
/-- The vector in the fibre of a sheaf, from one of its colour. -/
theorem inv_comp_map_pointVector {Z : Prestack k} {z : point k ⟶ Z}
    {A B : StableHomotopy (isStableCategory_qcoh Z)} {C : ColoursQCoh hm Z}
    (i : (toColours hm Z).obj A ≅ C) (u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj C) (f : A ⟶ B) :
    (nonempty_toColours_unitObject_iso hm (point k)).some.inv ≫
      (toColours hm _).map (pointVector hm i u ≫ (hoPull z).map f) ≫
        (toColoursPull hm z).hom.app B =
      u ≫ (pullbackColourMap hm z).map (i.inv ≫ (toColours hm Z).map f) := by
  have h := (toColoursPull hm z).hom.naturality f
  simp only [Functor.comp_map] at h
  simp [pointVector, h]

variable {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  (hW : W₀ ⊔ W₁ = ⊤) (hx : ratPointImage x.hom ∈ W₁) {s : Γ(X.obj.left, W₁)}
  (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁) {σ : Γ(X.obj.left, W₁) →+* PowerSeries k}
  {δ : ℕ → (𝟙_ _ ⟶ (colourOf hm E X ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ _ σ s δ) (hσ : σ s = PowerSeries.X)

/-- **The crystal of operators without poles** is the crystal of all operators, and the coefficients
are vectors dual to the powers of the function. -/
theorem exists_iso_poleCrystals_zero :
    ∃ e : (toColours hm _).obj ((crystalOf E X).obj (operatorModule X.obj)) ≅
        (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).obj 0,
      IsPowerBasis h₁ (crystalOf E X ⋙ hoPull z) σ s fun j =>
        pointVector hm e ((poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).coef 0 j) ≫
          (hoPull z).map ((crystalOf E X).map (extendUnit h₁ (operatorModule X.obj))) := by
  have h : polePower hs.ge (-0) = 1 := by
    rw [neg_zero, polePower, zpow_zero, Units.val_one]
  obtain ⟨e, he⟩ : ∃ e : operatorModule X.obj ≅ glued h₀ h₁ (polePower hs.ge (-0)),
      e.inv ≫ extendUnit h₁ _ = gluedSnd h₀ h₁ _ := h ▸ exists_glued_one_iso h₀ h₁ hW
  refine ⟨(colourOf hm E X).mapIso e, ?_⟩
  let τ : (crystalOf E X ⋙ hoPull z) ⋙ toColours hm _ ≅ colourOf hm E X ⋙ pullbackColourMap hm z :=
    Functor.isoWhiskerLeft (crystalOf E X) (toColoursPull hm z)
  refine (isPowerBasis_map_iff τ (nonempty_toColours_unitObject_iso hm (point k)).some.symm).1 ?_
  have := isIso_fibreColour_gluedSnd hm hR hz h₀ h₁ hx hs
  convert! hδ using 2 with j
  refine (inv_comp_map_pointVector hm ((colourOf hm E X).mapIso e) _
    ((crystalOf E X).map (extendUnit h₁ (operatorModule X.obj)))).trans ?_
  refine (congrArg (fun f => _ ≫ (pullbackColourMap hm z).map f)
    (((colourOf hm E X).map_comp _ _).symm.trans (congrArg _ he))).trans ?_
  exact poleCoef_comp_snd h₀ h₁ hs.ge δ (Int.add_zero _)

end SatakeTheory.CoarseFunctor

end
