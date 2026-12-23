import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses
import Canon.Lemmas.MainEquivalence.DirectImages.Multiples
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.Modifications

/-!
# Twists of crystals by a line

A crystal on a scheme can be multiplied with an invertible class.  This takes an arrow universal to
inverse images to another one, with the action of an algebra.  The values of the twisted crystal are
those of the crystal, multiplied with the values of the class.

## Main definition and results

* `SatakeTheory.MainEquivalence.inverseClass`: inverse images of classes of crystals.
* `SatakeTheory.MainEquivalence.exists_twistedCrystal`: twists of universal arrows and their values.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open LanglandsStatement LanglandsSpectral InfinityCat DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctorMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- The products with an object of the values of a functor that have a factor. -/
theorem exists_iso_tensorLeft {𝒞 𝒟 S : Type*} [Category* 𝒞] [Category* 𝒟] [MonoidalCategory 𝒟]
    {T T' : 𝒞 ⥤ 𝒟} {o C D G : 𝒟} (w : T' ≅ T ⋙ tensorLeft o) (d : o ⊗ C ≅ D) {E : 𝒞}
    {γ : S → (E ⟶ E)} {δ : S → (G ⟶ G)}
    (hi : ∃ i : T.obj E ≅ C ⊗ G, ∀ r, T.map (γ r) ≫ i.hom = i.hom ≫ C ◁ δ r) :
    ∃ i : T'.obj E ≅ D ⊗ G, ∀ r, T'.map (γ r) ≫ i.hom = i.hom ≫ D ◁ δ r := by
  obtain ⟨i, hi⟩ := hi
  refine ⟨w.app E ≪≫ whiskerLeftIso o i ≪≫ (α_ o C G).symm ≪≫ whiskerRightIso d G, fun r => ?_⟩
  have h₁ : T'.map (γ r) ≫ w.hom.app E = w.hom.app E ≫ o ◁ T.map (γ r) := w.hom.naturality (γ r)
  have h₂ : o ◁ T.map (γ r) ≫ o ◁ i.hom = o ◁ i.hom ≫ o ◁ C ◁ δ r := by
    rw [← whiskerLeft_comp, hi, whiskerLeft_comp]
  simp only [Iso.trans_hom, Iso.app_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc, reassoc_of% h₁, reassoc_of% h₂, associator_inv_naturality_right_assoc,
    whisker_exchange]

variable {k : Type u} [Field k] [CharZero k]

/-- **Values of twisted sheaves.** -/
theorem exists_twistedValue {S : Type*} {Y Z : Prestack k} (q : Z ⟶ Y) (a : SheafClasses Y)
    {E : StableHomotopy (isStableCategory_qcoh Y)} {γ : S → (E ⟶ E)} {C D G : sheafColours Z}
    {δ : S → (G ⟶ G)} (h : toSkeleton C * pullbackClass q a = toSkeleton D)
    (hi : ∃ i : (toSheafColours Z).obj ((hoPull q).obj E) ≅ C ⊗ G,
      ∀ r, (toSheafColours Z).map ((hoPull q).map (γ r)) ≫ i.hom = i.hom ≫ C ◁ δ r) :
    ∃ i : (toSheafColours Z).obj ((hoPull q).obj ((hoTensor a).obj E)) ≅ D ⊗ G,
      ∀ r, (toSheafColours Z).map ((hoPull q).map ((hoTensor a).map (γ r))) ≫ i.hom =
        i.hom ≫ D ◁ δ r := by
  obtain ⟨o, ho⟩ := Quotient.exists_rep (pullbackClass q a)
  obtain ⟨t⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso q a
  obtain ⟨j⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso o
  have ho' : toSkeleton o = pullbackClass q a := ho
  rw [ho'] at j
  obtain ⟨d⟩ : Nonempty (o ⊗ C ≅ D) := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
    rw [Skeleton.toSkeleton_tensorObj, mul_comm, ho', h])
  let t' : hoTensor a ⋙ hoPull q ≅ hoPull q ⋙ hoTensor (pullbackClass q a) := t
  let w : hoTensor a ⋙ hoPull q ⋙ toSheafColours Z ≅
      (hoPull q ⋙ toSheafColours Z) ⋙ tensorLeft o :=
    Functor.isoWhiskerRight t' (toSheafColours Z) ≪≫ Functor.isoWhiskerLeft (hoPull q) j.symm ≪≫
      Functor.isoWhiskerLeft (hoPull q ⋙ toSheafColours Z)
        (BraidedCategory.tensorLeftIsoTensorRight o).symm
  exact exists_iso_tensorLeft w d hi

/-- Twists by an invertible class are multiples by an invertible sheaf. -/
theorem isMultipleBy_hoTensor {S : Type*} {Y : Prestack k} (a : (SheafClasses Y)ˣ)
    {M : StableHomotopy (isStableCategory_qcoh Y)} (β : S → (M ⟶ M)) :
    IsMultipleBy (ObjectProperty.ι fun N : sheafColours Y => IsUnit (toSkeleton N))
      (fun r => (toSheafColours Y).map ((hoTensor (a : SheafClasses Y)).map (β r)))
      (fun r => (toSheafColours Y).map (β r)) := by
  obtain ⟨o, ho⟩ := Quotient.exists_rep (a : SheafClasses Y)
  obtain ⟨j⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso o
  have ho' : toSkeleton o = a := ho
  rw [ho'] at j
  let w : hoTensor (a : SheafClasses Y) ⋙ toSheafColours Y ≅ toSheafColours Y ⋙ tensorLeft o :=
    j.symm ≪≫ Functor.isoWhiskerLeft (toSheafColours Y)
      (BraidedCategory.tensorLeftIsoTensorRight o).symm
  exact ⟨⟨o, ho' ▸ a.isUnit⟩, w.app M, fun r => w.hom.naturality (β r)⟩

/-- **Twisted universal arrows** with the action of an algebra. -/
theorem exists_twistedUniversal {A : Type*} [CommRing A] [Algebra k A] {Y Z : Prestack k}
    (p : Z ⟶ Y) (a : (SheafClasses Y)ˣ) {M : StableHomotopy (isStableCategory_qcoh Z)}
    {N : StableHomotopy (isStableCategory_qcoh Y)} {η : M ⟶ (hoPull p).obj N} (γ : A →ₐ[k] End M)
    (β : A →ₐ[k] End N) (hη : (hoPull p).IsUniversalArrowTo η)
    (h : ∀ r, (γ r : M ⟶ M) ≫ η = η ≫ (hoPull p).map (β r : N ⟶ N)) :
    ∃ (M' : StableHomotopy (isStableCategory_qcoh Z)) (γ' : A →ₐ[k] End M')
      (N' : StableHomotopy (isStableCategory_qcoh Y)) (β' : A →ₐ[k] End N')
      (θ : M' ⟶ (hoPull p).obj N'),
      IsMultipleBy (ObjectProperty.ι fun N : sheafColours Y => IsUnit (toSkeleton N))
        (fun r => (toSheafColours Y).map (β' r)) (fun r => (toSheafColours Y).map (β r)) ∧
      (hoPull p).IsUniversalArrowTo θ ∧
      (∀ r, (γ' r : M' ⟶ M') ≫ θ = θ ≫ (hoPull p).map (β' r : N' ⟶ N')) ∧
      sheafClass M'.as.as = pullbackClass p (a : SheafClasses Y) * sheafClass M.as.as ∧
      ∀ {W : Prestack k} (q : W ⟶ Z) {C D G : sheafColours W} {δ : A → (G ⟶ G)},
        toSkeleton C * pullbackClass q (pullbackClass p (a : SheafClasses Y)) = toSkeleton D →
        (∃ i : (toSheafColours W).obj ((hoPull q).obj M) ≅ C ⊗ G,
          ∀ r, (toSheafColours W).map ((hoPull q).map (γ r)) ≫ i.hom = i.hom ≫ C ◁ δ r) →
        ∃ i : (toSheafColours W).obj ((hoPull q).obj M') ≅ D ⊗ G,
          ∀ r, (toSheafColours W).map ((hoPull q).map (γ' r)) ≫ i.hom = i.hom ≫ D ◁ δ r := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_twistedArrow p a hη
  let K₁ := hoTensor (a : SheafClasses Y)
  let K₂ := hoTensor (pullbackClass p (a : SheafClasses Y))
  exact ⟨K₂.obj M, (K₂.mapEndAlgHom M).comp γ, K₁.obj N, (K₁.mapEndAlgHom N).comp β, θ,
    isMultipleBy_hoTensor a _, hθ, fun r => hθ' (h r),
    (sheafClass_hoTensor _ _).trans (mul_comm _ _), fun q => exists_twistedValue q _⟩

/-- Inverse images of classes of crystals along maps of schemes. -/
abbrev inverseClass {S S' : Over (Spec (CommRingCat.of k))} (f : S ⟶ S') :
    SheafClasses (LanglandsStatement.schemeDeRham S') →*
      SheafClasses (LanglandsStatement.schemeDeRham S) :=
  pullbackClass ((Prestack.schemeDeRham k).map f)

/-- Inverse images of classes along a composite. -/
theorem inverseClass_comp {S S' S'' : Over (Spec (CommRingCat.of k))} (f : S ⟶ S') (g : S' ⟶ S'')
    (c : SheafClasses (LanglandsStatement.schemeDeRham S'')) :
    inverseClass (f ≫ g) c = inverseClass f (inverseClass g c) :=
  (congrArg (fun q => pullbackClass q c) ((Prestack.schemeDeRham k).map_comp f g)).trans
    (Prestack.pullbackClass_pullbackClass _ _ _).symm

/-- **Twisted universal arrows** of crystals on schemes, with the action of an algebra. -/
theorem exists_twistedCrystal {A : Type*} [CommRing A] [Algebra k A]
    {Z Y : Over (Spec (CommRingCat.of k))} (f : Z ⟶ Y)
    (a : (SheafClasses (LanglandsStatement.schemeDeRham Y))ˣ) {M : SchemeCrystals Z}
    {N : SchemeCrystals Y} {η : M ⟶ (schemeInverse f).obj N} (γ : A →ₐ[k] End M)
    (β : A →ₐ[k] End N) (hη : (schemeInverse f).IsUniversalArrowTo η)
    (h : ∀ r, (γ r : M ⟶ M) ≫ η = η ≫ (schemeInverse f).map (β r : N ⟶ N)) :
    ∃ (N' : SchemeCrystals Y) (β' : A →ₐ[k] End N') (M' : SchemeCrystals Z)
      (γ' : A →ₐ[k] End M') (θ : M' ⟶ (schemeInverse f).obj N'),
      IsMultipleBy (ObjectProperty.ι fun N => IsUnit (toSkeleton N))
        (fun r => (toSheafColours _).map (β' r)) (fun r => (toSheafColours _).map (β r)) ∧
      (schemeInverse f).IsUniversalArrowTo θ ∧
      (∀ r, (γ' r : M' ⟶ M') ≫ θ = θ ≫ (schemeInverse f).map (β' r : N' ⟶ N')) ∧
      (∀ U, vanishesOff Z U M → vanishesOff Z U M') ∧
      ∀ {W : Over (Spec (CommRingCat.of k))} (q : W ⟶ Z)
        {C D G : sheafColours (LanglandsStatement.schemeDeRham W)} {δ : A → (G ⟶ G)},
        toSkeleton C * inverseClass (q ≫ f) (a : SheafClasses _) = toSkeleton D →
        (∃ i : (toSheafColours _).obj ((schemeInverse q).obj M) ≅ C ⊗ G,
          ∀ r, (toSheafColours _).map ((schemeInverse q).map (γ r)) ≫ i.hom = i.hom ≫ C ◁ δ r) →
        ∃ i : (toSheafColours _).obj ((schemeInverse q).obj M') ≅ D ⊗ G,
          ∀ r, (toSheafColours _).map ((schemeInverse q).map (γ' r)) ≫ i.hom = i.hom ≫ D ◁ δ r := by
  obtain ⟨M', γ', N', β', θ, h₁, h₂, h₃, h₄, h₅⟩ := exists_twistedUniversal
    (deRhamMap (ofFunctorMap ((Scheme.schemePoints (.of k)).map f))) a γ β hη h
  refine ⟨N', β', M', γ', θ, h₁, h₂, h₃, fun U hU => vanishesOff_of_sheafClass_eq_mul h₄ hU,
    fun {W} q {C D G} {δ} h₆ h₇ => ?_⟩
  refine h₅ (deRhamMap (ofFunctorMap ((Scheme.schemePoints (.of k)).map q))) ?_ h₇
  exact (congrArg (toSkeleton C * ·) (inverseClass_comp q f _).symm).trans h₆

/-- The inverse image along a composite, as a pullback of an object of the monoidal category. -/
theorem toSkeleton_schemeInverse_comp {S S' S'' : Over (Spec (CommRingCat.of k))} (f : S ⟶ S')
    (g : S' ⟶ S'') (K : SchemeCrystals S'') :
    toSkeleton ((toSheafColours (LanglandsStatement.schemeDeRham S)).obj
        ((schemeInverse (f ≫ g)).obj K)) =
      toSkeleton ((colourPullback ((Prestack.schemeDeRham k).map f)).obj
        ((toSheafColours (LanglandsStatement.schemeDeRham S')).obj ((schemeInverse g).obj K))) := by
  rw [schemeInverse_comp]
  exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(Operators.underlyingToColoursIso
    (isSymmetricMonoidalFunctor_pullback ((Prestack.schemeDeRham k).map f))).app
      ((schemeInverse g).obj K)⟩

end SatakeTheory.MainEquivalence

end
