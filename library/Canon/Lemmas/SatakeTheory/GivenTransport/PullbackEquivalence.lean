import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres
import Canon.Lemmas.LanglandsTheory.Family.AdjointPush
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators
import Canon.Lemmas.SatakeTheory.PowerFamily.Values

/-!
# Pullbacks of tuples of sections along maps along which sections descend

If sections descend along a map of spaces over the base, then pullback along it is an equivalence
of the sections with all tuples.

## Main results

* `SatakeTheory.isEquivalence_sectionsPullback`
* `SatakeTheory.isUniversalOver_of_isEquivalence`: universality comes back along an equivalence at the
  source.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

section Category

variable {C C' C'' : Type*} [Category* C] [Category* C'] [Category* C''] {P : C ⥤ FinPtd.{w}}
  {P' : C' ⥤ FinPtd.{w}} {P'' : C'' ⥤ FinPtd.{w}}

/-- An equivalence over pointed sets out of a category of operators reaches every object by an
isomorphism over an identity. -/
theorem exists_iso_obj (hP'' : IsOperatorCategory P'') (F : C'' ⥤ C') [F.EssSurj]
    (hF : F ⋙ P' = P'') (W : C') :
    ∃ (Z : C'') (i : F.obj Z ≅ W), ∃ e, P'.map i.hom = eqToHom e := by
  subst hF
  let i := F.objObjPreimageIso W
  obtain ⟨Z, f, hf⟩ := hP''.exists_lift (F.objPreimage W) (P'.map i.hom)
  have := hf.isIso_of_base_isIso
  have hZ : P'.obj (F.obj Z) = P'.obj W := IsHomLift.codomain_eq (F ⋙ P') (P'.map i.hom) f
  refine ⟨Z, (F.mapIso (asIso f)).symm ≪≫ i, hZ, ?_⟩
  have e : P'.map (F.map f) = P'.map i.hom ≫ eqToHom hZ.symm := by
    simpa using IsHomLift.fac' (F ⋙ P') (P'.map i.hom) f
  rw [← cancel_epi (P'.map (F.map f)), ← P'.map_comp, e]
  simp

/-- **Universality comes back along an equivalence at the source.** -/
theorem isUniversalOver_of_isEquivalence (hP'' : IsOperatorCategory P'') {R : C' ⥤ C}
    (hR : R ⋙ P = P') {a b c : FinPtd.{w}} {φ : a ⟶ b} {ψ : b ⟶ c} {x : C} (F : C'' ⥤ C')
    [F.IsEquivalence] (hF : F ⋙ P' = P'') {z : C''} {θ : x ⟶ R.obj (F.obj z)}
    (hθ : IsUniversalOver P P'' (F ⋙ R) φ ψ θ) : IsUniversalOver P P' R φ ψ θ := by
  intro W g hg
  obtain ⟨Z, i, e, he⟩ := exists_iso_obj hP'' F hF W
  subst hF hR
  obtain rfl : P.obj (R.obj W) = c := IsHomLift.codomain_eq P (φ ≫ ψ) g
  have hi : (R ⋙ P).IsHomLift (𝟙 (P.obj (R.obj W))) i.hom :=
    IsHomLift.of_fac' _ _ _ e rfl (by simpa using he)
  have hi' : (R ⋙ P).IsHomLift (𝟙 (P.obj (R.obj W))) i.inv :=
    @IsHomLift.inv_lift_inv _ _ _ _ (R ⋙ P) _ _ _ _ (Iso.refl _) i hi
  have hRi := isHomLift_map_of_comp R P (𝟙 (P.obj (R.obj W))) i.inv
  obtain ⟨f, ⟨hf, hfg⟩, huniq⟩ := hθ (g ≫ R.map i.inv) inferInstance
  have hf₁ := isHomLift_map_of_comp F (R ⋙ P) ψ f
  refine ⟨F.map f ≫ i.hom, ⟨inferInstance, ?_⟩, fun f' ⟨hf', hfg'⟩ => ?_⟩
  · rw [R.map_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R.map i.hom) hfg).trans ?_)
    rw [Category.assoc, ← R.map_comp, i.inv_hom_id, R.map_id, Category.comp_id]
  · obtain ⟨f'', h''⟩ := F.map_surjective (f' ≫ i.inv)
    rw [← Iso.comp_inv_eq, ← h'']
    refine congrArg F.map (huniq f'' ⟨isHomLift_of_map rfl (P := R ⋙ P) ?_, ?_⟩)
    · rw [h'']
      infer_instance
    · refine (congrArg (θ ≫ R.map ·) h'').trans ?_
      rw [R.map_comp, reassoc_of% hfg']

/-- **Universality in a square of functors** that commutes up to an isomorphism over identities. -/
theorem isUniversalOver_of_iso_square {C₁ : Type*} [Category* C₁] {P₁ : C₁ ⥤ FinPtd.{w}}
    (hP'' : IsOperatorCategory P'') {G : C'' ⥤ C₁} {J : C₁ ⥤ C} [J.Full] [J.Faithful] {F : C'' ⥤ C'}
    [F.IsEquivalence] {R : C' ⥤ C} (hJ : J ⋙ P = P₁) (hF : F ⋙ P' = P'') (hR : R ⋙ P = P')
    {S T : C'' ⥤ C} (hS : G ⋙ J = S) (hT : F ⋙ R = T) (τ : S ≅ T)
    (hτ : ∀ Z, ∃ e, P.map (τ.hom.app Z) = eqToHom e) {a b c : FinPtd.{w}} {φ : a ⟶ b} {ψ : b ⟶ c}
    {x : C₁} {z : C''} {θ : x ⟶ G.obj z} (hθ : IsUniversalOver P₁ P'' G φ ψ θ) {x' : C} {y : C'}
    (hx : x' = J.obj x) (hy : y = F.obj z) {θ₁ : x' ⟶ S.obj z} (h₁ : θ₁ ≍ J.map θ)
    {θ' : x' ⟶ R.obj y} (h' : θ' ≍ θ₁ ≫ τ.hom.app z) : IsUniversalOver P P' R φ ψ θ' := by
  subst hS hT hx hy h₁
  rw [eq_of_heq h']
  exact isUniversalOver_of_isEquivalence hP'' hR F hF
    (isUniversalOver_comp_natIso τ hτ ((IsUniversalOver.map_iff hJ).2 hθ))

end Category

variable {B E K K' : SSet.{w}} [Quasicategory B] {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B}

/-- **Pullback along a map along which sections descend is an equivalence** of the sections with
all tuples. -/
theorem isEquivalence_sectionsPullback (hq : IsCoCartesianFamily p) {f : K' ⟶ K} (hf : f ≫ a = a')
    (hd : MarkedPair.Descends p (lift a (SSet.const (NFin.pt 1))) f) :
    IsEquivalence (sectionsPullback p f hf) := by
  have hs := isSymMonFunctor_sectionsPullback hq f hf
  refine hs.isEquivalence_of_underlying (hq.isSymmetricMonoidal_sections a)
    (hq.isSymmetricMonoidal_sections a') ?_
  refine (MarkedPair.Descends.iff_isEquivalence hq.1.1 (r := f)
    (v := lift a (SSet.const (NFin.pt 1))) ?_ ?_ ?_).2 hd
  · rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp]
  · rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp, comp_lift, hf, SSet.comp_const]
  · rw [sectionFamily_eq, sectionFamily_eq, ← whiskerLeft_comp_assoc, Straightening.fibreMap_ι,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sectionsPullback_familiesMap,
      whisker_exchange_assoc]

end SatakeTheory

end
