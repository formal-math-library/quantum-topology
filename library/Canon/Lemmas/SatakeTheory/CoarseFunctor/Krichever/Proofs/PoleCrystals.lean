import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PoleProducts
import Canon.Lemmas.DerivedGeometry.Proofs.PointPerfect
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartArrows

/-!
# Crystals of operators with poles at a point of a curve

The crystals of the differential operators with poles at a point of a curve are objects for the
bounds for the poles: their fibres at the point have the coefficients as vectors.

## Main definitions

* `SatakeTheory.CoarseFunctor.HasPoleProducts`: products of the values of a functor at the operators
  with poles.
* `SatakeTheory.CoarseFunctor.colourOf`: crystals of D-modules, as objects of a monoidal category.
* `SatakeTheory.CoarseFunctor.poleCrystals`: the crystals of operators with poles.

## Main results

* `SatakeTheory.CoarseFunctor.exists_eq_smul_unit`: the endomorphisms of the unit on the point.
* `SatakeTheory.CoarseFunctor.HasPoleProducts.exists_mul`: products of coefficients.
-/

universe w u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat Opposite SSet
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (fromKFlat operatorSections)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveColours monoidalPreadditiveColours linearColours monoidalLinearColours

variable {k : Type u} [Field k] [CharZero k]

section Unit

/-- **The endomorphisms of the unit on the point** are the scalars. -/
theorem exists_eq_smul_unit [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (f : 𝟙_ (ColoursQCoh hm (point k)) ⟶ 𝟙_ (ColoursQCoh hm (point k))) : ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm (point k)
  obtain ⟨g, hg⟩ := (toColours hm _).map_surjective (e.hom ≫ f ≫ e.inv)
  obtain ⟨c, rfl⟩ := exists_eq_smul_unitObject g
  refine ⟨c, (cancel_epi e.hom).1 ((cancel_mono e.inv).1 ?_)⟩
  rw [Category.assoc, ← hg, Functor.map_smul, CategoryTheory.Functor.map_id]
  simp

end Unit

section Products

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [X.left.IsSeparated]
  {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) {s : Γ(X.left, W₁)}
  (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s) [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}
  (P : DModule X ⥤ ColoursQCoh hm Y)

/-- **Products of the values of a functor at the operators with poles** that are compatible with the
products of functions. -/
def HasPoleProducts : Prop :=
  let O := DModule.structureSheaf X
  let ι := P.map (extendUnit h₁ O)
  ∃ (ω₀ : P.obj O ≅ P.obj O ⊗ P.obj O) (ω : P.obj ((extendAffine h₁).obj O) ⟶
      P.obj ((extendAffine h₁).obj O) ⊗ P.obj ((extendAffine h₁).obj O)),
    ι ≫ ω = ω₀.hom ≫ (ι ⊗ₘ ι) ∧
    ∀ n m : ℤ, ∃ ν : P.obj ((poleModules hs h₀ h₁).obj (n + m)) ⟶
        P.obj ((poleModules hs h₀ h₁).obj n) ⊗ P.obj ((poleModules hs h₀ h₁).obj m),
      ∀ f g : Γ(X.left, W₁),
        ν ≫ (P.map (poleFunctional hs h₀ h₁ n f) ⊗ₘ P.map (poleFunctional hs h₀ h₁ m g)) =
          P.map (poleFunctional hs h₀ h₁ (n + m) (f * g)) ≫ ω

variable {P} {z : point k ⟶ Y} {σ : Γ(X.left, W₁) →+* PowerSeries k}
  {δ : ℕ → (𝟙_ _ ⟶ (P ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ (P ⋙ pullbackColourMap hm z) σ s δ) (hσ : σ s = PowerSeries.X)
  [∀ n : ℤ, IsIso ((P ⋙ pullbackColourMap hm z).map (gluedSnd h₀ h₁ (polePower hs n)))]

include hδ hσ in
/-- **Products of coefficients** from products of functions. -/
theorem HasPoleProducts.exists_mul (hP : HasPoleProducts h₀ h₁ hs P)
    (i : P.obj (DModule.structureSheaf X) ≅ 𝟙_ _)
    (hι : IsIso ((P ⋙ pullbackColourMap hm z).map (extendUnit h₁ (DModule.structureSheaf X))))
    {n m e : ℤ} (h : n + m = e) :
    ∃ ν : P.obj (glued h₀ h₁ (polePower hs (-e))) ⟶
      P.obj (glued h₀ h₁ (polePower hs (-n))) ⊗ P.obj (glued h₀ h₁ (polePower hs (-m))),
      ∀ l, poleCoef h₀ h₁ hs δ e l ≫ (pullbackColourMap hm z).map ν =
        ∑ i ∈ Finset.Icc (-n) (l + m), vectorMul (pullbackColourMap hm z)
          (poleCoef h₀ h₁ hs δ n i) (poleCoef h₀ h₁ hs δ m (l - i)) := by
  subst h
  have := linear_pullbackColourMap hm z
  have : IsIso ((pullbackColourMap hm z).map
    (P.map (extendUnit h₁ (DModule.structureSheaf X)))) := hι
  obtain ⟨ω₀, ω, hω, hν⟩ := hP
  have h := hν (-n) (-m)
  rw [← neg_add] at h
  obtain ⟨ν, hν⟩ := h
  exact hδ.exists_mul h₀ h₁ hs hσ (fun M => preservesCoproducts_tensorRight M _)
    (fun M => Tori.preservesCoproducts_tensorLeft M _)
    (factorsFiniteSums_of_exactPairing (isPerfectArtinStack_pointPrestack k) (𝟙_ _) (𝟙_ _))
    (exists_eq_smul_unit hm)
    (Functor.Monoidal.εIso (pullbackColourMap hm z) ≪≫ (pullbackColourMap hm z).mapIso i.symm)
    hω rfl (ν := ν) fun a b => hν _ _

end Products

variable [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The crystal of a D-module as an object of the monoidal category. -/
abbrev colourOf (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory
    (DModule X.obj) ⥤ StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham))
    (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    DModule X.obj ⥤ ColoursQCoh hm (schemePrestack X.obj).deRham :=
  crystalOf E X ⋙ toColours hm _

variable {X : (smoothSeparatedFiniteType k).FullSubcategory} {x : smoothPoint k ⟶ X}
  {z : point k ⟶ (schemePrestack X.obj).deRham} (hR : ExtendsReductionPoints E)
  (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom)

include hR in
/-- The crystal of the functions is the unit. -/
theorem nonempty_colourOf_structureSheaf_iso :
    Nonempty ((colourOf hm E X).obj (DModule.structureSheaf X.obj) ≅ 𝟙_ _) := by
  obtain ⟨Φ, Λ, hΦ, -, h⟩ := hR
  obtain ⟨s, l, hs, hl, ⟨e⟩⟩ := h X
  obtain ⟨e₁⟩ := nonempty_structureSheaf_iso hΦ hs hl e
  obtain ⟨e₂⟩ := nonempty_toColours_unitObject_iso hm (schemePrestack X.obj).deRham
  exact ⟨(toColours hm _).mapIso e₁ ≪≫ e₂⟩

include hR hz in
/-- Maps of D-modules that are invertible near a point are so in the fibres there. -/
theorem isIso_fibreColour {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    (hx : ratPointImage x.hom ∈ W) {M N : DModule X.obj} (f : M ⟶ N)
    (hf : IsIso ((operatorSections W).map f)) :
    IsIso ((colourOf hm E X ⋙ pullbackColourMap hm z).map f) := by
  have : IsIso ((crystalOf E X ⋙ hoPull z).map f) :=
    isIso_fibre_crystalOf hR.nonempty_pullback_iso hz hW hx f hf
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerLeft (crystalOf E X) (toColoursPull hm z)) f).1
    (inferInstanceAs (IsIso ((toColours hm _).map ((crystalOf E X ⋙ hoPull z).map f))))

variable [X.obj.left.IsSeparated] {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀)
  (h₁ : IsAffineOpen W₁) (hW : W₀ ⊔ W₁ = ⊤) (hx : ratPointImage x.hom ∈ W₁) {s : Γ(X.obj.left, W₁)}
  (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁)

include hR hz hx in
/-- Near the point the operators with poles are the operators. -/
theorem isIso_fibreColour_gluedSnd (n : ℤ) :
    IsIso ((colourOf hm E X ⋙ pullbackColourMap hm z).map
      (gluedSnd h₀ h₁ (polePower hs.ge n))) :=
  isIso_fibreColour hm hR hz h₁ hx _ (isIso_operatorSections_gluedSnd h₀ h₁ (Units.isUnit _))

include hR hW in
/-- **Products of crystals of operators with poles.** -/
theorem hasPoleProducts_colourOf : HasPoleProducts h₀ h₁ hs.ge (colourOf hm E X) := by
  rw [show colourOf hm E X = singleFunctor (DModule X.obj) 0 ⋙ E X ⋙ toColours hm _ from
    Functor.assoc _ _ _]
  exact exists_poleProduct hR hm X h₀ h₁ hW hs

variable {σ : Γ(X.obj.left, W₁) →+* PowerSeries k}
  {δ : ℕ → (𝟙_ _ ⟶ (colourOf hm E X ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}

/-- **The crystals of operators with poles at a point** of a curve, with the coefficients at the
point. -/
def poleCrystals (hδ : IsPowerBasis h₁ _ σ s δ) (hσ : σ s = PowerSeries.X) :
    PoleVectors (pullbackColourMap hm z) :=
  have := isIso_fibreColour_gluedSnd hm hR hz h₀ h₁ hx hs
  hδ.poleVectors h₀ h₁ hs.ge hσ ((hasPoleProducts_colourOf hm hR h₀ h₁ hW hs).exists_mul h₀ h₁ hs.ge
    hδ hσ (nonempty_colourOf_structureSheaf_iso hm hR).some
      (isIso_fibreColour hm hR hz h₁ hx _ (isIso_operatorSections_extendUnit h₁ _ le_rfl)))

end SatakeTheory.CoarseFunctor

end
