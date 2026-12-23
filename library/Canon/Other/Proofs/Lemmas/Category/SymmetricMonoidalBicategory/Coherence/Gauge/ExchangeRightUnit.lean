import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Factor
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.RightUnitPentagon
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ShiftSquare
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Inverts

/-!
# Exchanges with the unit for their tail

An exchange with the unit for its tail is the braiding behind the right unitors. Behind the same
right unitors the splitting of an exchange with a product is the hexagonator `R`, and the
cancellation of two opposite exchanges is the syllepsis.

## Main definitions

* `swapHeadRightUnit`: the exchange with a unit tail as a square from the braiding.

## Main results

* `isNatural_pairInsertSquare_rightUnit`: the splitting is the hexagonator.
* `swapHeadRightUnit_involution`: the cancellation is the syllepsis.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData BicatSquare

universe w v u

namespace BicatSquare

/-- A 2-cell along which a square with an inserted pair is natural to another, in terms of the
squares without the pair. -/
theorem comp_insert_pasting {B : Type u} [Bicategory.{w, v} B] {o p o₁ o₂ o' o₃ : B} {r : o ⟶ p}
    {T : p ⟶ o₁} {K : o₁ ⟶ o₂} {K' : o₂ ⟶ o₁} {M : o ⟶ o₁} {L : o ⟶ o₂} {V L' : o' ⟶ o₃}
    {f₁ f₂ : o ⟶ o'} {g₁ : o₁ ⟶ o₃} {g₂ : o₂ ⟶ o₃} (ru : r ≫ T ≅ M) (c : M ≫ K ≅ L) {E : V ≅ L'}
    (hex : f₂ ≅ f₁) (be : g₂ ≅ K' ≫ g₁) (η : 𝟙 o₁ ≅ K ≫ K') {Xc : BicatSquare (r ≫ T) V f₁ g₁}
    {X₂ : BicatSquare (r ≫ T ≫ K) V f₂ g₂} {X₁ : BicatSquare (r ≫ T ≫ K) V f₁ (K' ≫ g₁)}
    {P : BicatSquare f₂ g₂ L L'} {Z : BicatSquare M L' f₁ g₁}
    (hX₁ : X₁.hom = 𝟙 _ ⊗≫ Xc.hom ⊗≫ r ◁ T ◁ η.hom ▷ g₁ ⊗≫ 𝟙 _)
    (h₀ : IsNatural X₂ X₁ hex.hom be.hom)
    (h₂ : IsCompatible X₂ P.symm ((α_ r T K).symm ≪≫ whiskerRightIso ru K ≪≫ c) E)
    (hc : IsCompatible Xc Z ru E) :
    hex.hom ▷ L' ≫ Z.hom = 𝟙 _ ⊗≫ P.inv ⊗≫ c.inv ▷ g₂ ⊗≫ M ◁ K ◁ be.hom ⊗≫
      M ◁ η.inv ▷ g₁ ⊗≫ 𝟙 _ := by
  simp only [IsNatural, IsCompatible, Iso.symm_hom, Iso.trans_hom, whiskerRightIso_hom]
    at h₀ h₂ hc
  have k₂ : X₂.hom = f₂ ◁ E.hom ≫ P.inv ≫ c.inv ▷ g₂ ≫ (ru.inv ▷ K) ▷ g₂ ≫
      (α_ r T K).hom ▷ g₂ := by
    rw [reassoc_of% h₂]
    simp only [← comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc,
      hom_inv_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  have kc : Xc.hom = f₁ ◁ E.hom ≫ Z.hom ≫ ru.inv ▷ g₁ := by
    rw [reassoc_of% hc, hom_inv_whiskerRight, Category.comp_id]
  rw [← cancel_epi (f₂ ◁ E.hom), ← cancel_mono (ru.inv ▷ g₁)]
  have e : hex.hom ▷ V ≫ Xc.hom =
      𝟙 _ ⊗≫ X₂.hom ⊗≫ r ◁ T ◁ (K ◁ be.hom ⊗≫ η.inv ▷ g₁ ⊗≫ 𝟙 g₁) ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ hex.hom ▷ V ⊗≫ Xc.hom ⊗≫ r ◁ T ◁ (η.hom ≫ η.inv) ▷ g₁ ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (hex.hom ▷ V ≫ X₁.hom) ⊗≫ r ◁ T ◁ η.inv ▷ g₁ ⊗≫ 𝟙 _ := by
        rw [hX₁]; bicategory
      _ = _ := by rw [h₀]; bicategory
  calc
    _ = hex.hom ▷ V ≫ f₁ ◁ E.hom ≫ Z.hom ≫ ru.inv ▷ g₁ := by
      rw [← whisker_exchange_assoc]; simp
    _ = hex.hom ▷ V ≫ Xc.hom := by rw [kc]
    _ = 𝟙 _ ⊗≫ X₂.hom ⊗≫ r ◁ T ◁ (K ◁ be.hom ⊗≫ η.inv ▷ g₁ ⊗≫ 𝟙 g₁) ⊗≫ 𝟙 _ := e
    _ = 𝟙 _ ⊗≫ f₂ ◁ E.hom ⊗≫ P.inv ⊗≫ c.inv ▷ g₂ ⊗≫ (ru.inv ▷ (K ≫ g₂) ≫
          (r ≫ T) ◁ (K ◁ be.hom ⊗≫ η.inv ▷ g₁ ⊗≫ 𝟙 g₁)) ⊗≫ 𝟙 _ := by
      rw [k₂]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A square pasted with one in which a pair of inverses is inserted is the composite of the
pastings with the pair inserted. -/
theorem paste_insert {B : Type u} [Bicategory.{w, v} B] {o o' o'' p p' p'' o₁ o₂ o₄ o₃ : B}
    {r : o ⟶ p} {r' : o' ⟶ p'} {r'' : o'' ⟶ p''} {f : o ⟶ o'} {f' : o' ⟶ o''} {F : p ⟶ p'}
    {F' : p' ⟶ p''} {G : p ⟶ p''} (t : F ≫ F' ≅ G) {T : p ⟶ o₁} {T' : o₁ ⟶ p}
    (τ : 𝟙 p ≅ T ≫ T') {K : o₁ ⟶ o₂} {K' : o₂ ⟶ o₁} (η : 𝟙 o₁ ≅ K ≫ K') {T₂ : p' ⟶ o₄}
    {A : o₄ ⟶ o₃} {V : p'' ⟶ o₃} (N : BicatSquare r r' f F) (N' : BicatSquare r' r'' f' F')
    (π : F' ≫ V ≅ T₂ ≫ A) :
    (BicatSquare.paste (BicatSquare.changeSides (Iso.refl _) t (BicatSquare.comp N N'))
        (whiskerRightIso t.symm V ≪⊗≫ whiskerLeftIso F π ≪⊗≫
          whiskerRightIso τ (F ≫ T₂ ≫ A) ≪⊗≫
          whiskerLeftIso T (whiskerRightIso η (T' ≫ F ≫ T₂ ≫ A)) ≪⊗≫ Iso.refl _ :
          BicatSquare (T ≫ K) V G (K' ≫ (T' ≫ F ≫ T₂) ≫ A))).hom =
      𝟙 _ ⊗≫
        (BicatSquare.comp
          (BicatSquare.paste N ((λ_ _).symm ≪≫ whiskerRightIso τ _ ≪≫ α_ _ _ _ :
            BicatSquare T T₂ F (T' ≫ F ≫ T₂)))
          (BicatSquare.paste N' (π : BicatSquare T₂ V F' A))).hom ⊗≫
        r ◁ T ◁ η.hom ▷ ((T' ≫ F ≫ T₂) ≫ A) ⊗≫ 𝟙 _ := by
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ N'.hom ▷ V ⊗≫ N.hom ▷ (F' ≫ V) ⊗≫ r ◁ (t.hom ≫ t.inv) ▷ V ⊗≫
          r ◁ F ◁ π.hom ⊗≫ r ◁ τ.hom ▷ (F ≫ T₂ ≫ A) ⊗≫
          r ◁ T ◁ η.hom ▷ (T' ≫ F ≫ T₂ ≫ A) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ N'.hom ▷ V ⊗≫ (N.hom ▷ (F' ≫ V) ≫ (r ≫ F) ◁ π.hom) ⊗≫
          r ◁ τ.hom ▷ (F ≫ T₂ ≫ A) ⊗≫
          r ◁ T ◁ η.hom ▷ (T' ≫ F ≫ T₂ ≫ A) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Compatibility with an identity square is carried along an invertible 2-cell. -/
theorem IsNatural.isCompatible_id {B : Type u} [Bicategory.{w, v} B] {a a' : B} {u : a ⟶ a}
    {v : a' ⟶ a'} {f f₁ : a ⟶ a'} {X : BicatSquare u v f f} {Y : BicatSquare u v f₁ f₁}
    {η : f ≅ f₁} {p : u ≅ 𝟙 a} {q : v ≅ 𝟙 a'} (h : IsNatural X Y η.hom η.hom)
    (hX : IsCompatible X (BicatSquare.id f) p q) :
    IsCompatible Y (BicatSquare.id f₁) p q := by
  simp only [IsNatural, IsCompatible] at h hX ⊢
  rw [← cancel_epi (η.hom ▷ v), reassoc_of% h, ← whisker_exchange_assoc, whisker_exchange,
    ← reassoc_of% hX]
  simp

/-- The squares of two opposite exchanges through equivalences cancel as their middle factors
do. -/
theorem isCompatible_bracket_cancel {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B}
    (e : a ≌ b) (e' : a' ≌ b') {F : a ⟶ a'} {G : a' ⟶ a} (q : F ≫ G ≅ 𝟙 a) :
    IsCompatible
      (BicatSquare.paste
        (Iso.symm ((λ_ _).symm ≪≫ whiskerRightIso e.unit _ ≪≫ α_ _ _ _ :
          BicatSquare e.hom e'.hom F (e.inv ≫ F ≫ e'.hom)) :
          BicatSquare F (e.inv ≫ F ≫ e'.hom) e.hom e'.hom)
        (Iso.symm ((λ_ _).symm ≪≫ whiskerRightIso e'.unit _ ≪≫ α_ _ _ _ :
          BicatSquare e'.hom e.hom G (e'.inv ≫ G ≫ e.hom)) :
          BicatSquare G (e'.inv ≫ G ≫ e.hom) e'.hom e.hom))
      (BicatSquare.id e.hom) q (cancelIso₃ e.counit q e'.unit.symm) := by
  have z := isZigzag_equivalence e
  simp only [IsZigzag, Iso.symm_hom] at z
  simp only [IsCompatible]
  dsimp [cancelIso₃, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (e.hom ≫ e.inv) ◁
          (𝟙 (F ≫ (e'.hom ≫ e'.inv) ≫ G ≫ e.hom) ⊗≫ F ◁ e'.unit.inv ▷ (G ≫ e.hom) ⊗≫
            q.hom ▷ e.hom ⊗≫ 𝟙 e.hom) ⊗≫
          ((α_ e.hom e.inv e.hom).hom ≫ e.hom ◁ e.counit.hom ≫ (ρ_ e.hom).hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ((e.hom ≫ e.inv) ◁
          (𝟙 (F ≫ (e'.hom ≫ e'.inv) ≫ G ≫ e.hom) ⊗≫ F ◁ e'.unit.inv ▷ (G ≫ e.hom) ⊗≫
            q.hom ▷ e.hom ⊗≫ 𝟙 e.hom) ≫ e.unit.inv ▷ e.hom) ⊗≫ 𝟙 _ := by
      rw [← z]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end BicatSquare

namespace SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The exchange with the unit for its tail is the braiding behind the right unitors. -/
def swapHeadRightUnit (x b : M) :
    BicatSquare (braiding x b) (swapHead x b unit) (tensorHom (𝟙 x) (rightUnitor b).hom)
      (tensorHom (𝟙 b) (rightUnitor x).hom) :=
  whiskerRightIso (rightUnit x b) _ ≪⊗≫
    whiskerLeftIso (rightUnitor (tensorObj x b)).hom
      (whiskerRightIso (associator x b unit).unit.symm
        (tensorHom (braiding x b) (𝟙 unit) ≫ (associator b x unit).hom)) ≪⊗≫
    whiskerRightIso (rightUnitorNat (braiding x b)).symm (associator b x unit).hom ≪⊗≫
    whiskerLeftIso (braiding x b) (rightUnit b x).symm

/-- Two exchanges with the unit for their tail are the bare ones behind the right unitors. -/
abbrev swapPairRightUnit (x a b : M) :
    BicatSquare (swapHead x a b ≫ tensorHom (𝟙 a) (braiding x b)) (swapPair x a b unit)
      (tensorHom (𝟙 x) (tensorHom (𝟙 a) (rightUnitor b).hom))
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (rightUnitor x).hom)) :=
  BicatSquare.paste (swapHeadNat (𝟙 x) (𝟙 a) (rightUnitor b).hom)
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadRightUnit x b))

/-- The exchange with a unit tail is the square of the right unitor at the braiding followed by the
bracketing. -/
theorem isCompatible_swapHeadRightUnit (x b : M) :
    IsCompatible
      (BicatSquare.paste (rightUnitorNat (braiding x b)) (exchangeSquare x b unit))
      (swapHeadRightUnit x b).symm (rightUnit x b).symm (rightUnit b x).symm := by
  simp only [IsCompatible, swapHeadRightUnit]
  generalize rightUnit x b = ρ, rightUnit b x = ρ', rightUnitorNat (braiding x b) = N
  dsimp [exchangeSquare, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  calc
    _ = 𝟙 _ ⊗≫ braiding x b ◁ (ρ'.inv ≫ ρ'.hom) ⊗≫ N.hom ▷ (associator b x unit).hom ⊗≫
          (rightUnitor (tensorObj x b)).hom ◁ (associator x b unit).unit.hom ▷
            (tensorHom (braiding x b) (𝟙 unit) ≫ (associator b x unit).hom) ⊗≫
          ρ.inv ▷ swapHead x b unit ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The bracketing of three factors behind the right unitors, with the tensorator split. -/
theorem isCompatible_pentagonator_rightUnit_tensor (a b c : M) :
    IsCompatible
      (BicatSquare.paste (rightUnitorNat (associator a b c).hom)
        (pentagonator a b c unit : BicatSquare (associator (tensorObj a b) c unit).hom
          (chartTriple a b c unit) (tensorHom (associator a b c).hom (𝟙 unit))
          (associator a b (tensorObj c unit)).hom))
      (associatorNat (𝟙 a) (𝟙 b) (rightUnitor c).hom).symm
      ((rightUnit (tensorObj a b) c).symm ≪≫ tensorIso (tensorId a b).symm (Iso.refl _))
      (chartTripleRightUnit a b c) := by
  have h : IsCompatible (associatorNatThird a b (rightUnitor c).hom).symm
      (associatorNat (𝟙 a) (𝟙 b) (rightUnitor c).hom).symm
      (tensorIso (tensorId a b).symm (Iso.refl _)) (Iso.refl _) := by
    simp [IsCompatible]
    rw [← comp_whiskerRight]
    erw [← tensor.map₂_comp]
    simp
    erw [tensor.map₂_id]
    simp
  convert (isCompatible_pentagonator_rightUnit a b c).trans h using 1
  exact (Iso.trans_refl _).symm

/-- The inverse bracketing behind the right unitors. -/
theorem isCompatible_invert_pentagonator_rightUnit (a b c : M) :
    IsCompatible
      (BicatSquare.paste (rightUnitorNat (associator a b c).inv)
        (BicatSquare.invert (u := (associator (tensorObj a b) c unit).hom)
          (v := chartTriple a b c unit) (f := tensorHom (associator a b c).hom (𝟙 unit))
          (g := (associator a b (tensorObj c unit)).hom) (pentagonator a b c unit)
          ((WeakInverse.ofEquivalence (associator a b c)).tensorRight unit)
          (.ofEquivalence (associator a b (tensorObj c unit)))))
      (associatorInvNat (𝟙 a) (𝟙 b) (rightUnitor c).hom).symm
      (chartTripleRightUnit a b c)
      ((rightUnit (tensorObj a b) c).symm ≪≫ tensorIso (tensorId a b).symm (Iso.refl _)) := by
  let i := (WeakInverse.ofEquivalence (associator a b c)).tensorRight (unit : M)
  have z : IsZigzag i.unit.symm i.counit := by
    convert isZigzag_cancelTensorRight (isZigzag_equivalence (associator a b c)) (unit : M) using 1
    ext; simp [i]
  have hp := Inverts.of_isNatural (ι := i.unit.symm)
    (κ := (associator a b (tensorObj c unit)).unit.symm)
    (isNatural_comp_invert (u := (associator (tensorObj a b) c unit).hom)
      (v := chartTriple a b c unit) (f := tensorHom (associator a b c).hom (𝟙 unit))
      (g := (associator a b (tensorObj c unit)).hom) (pentagonator a b c unit) i
      (.ofEquivalence (associator a b (tensorObj c unit))) z)
  have hr := inverts_rightUnitorNat (isTransformation (B := M)) (associator a b c).unit.symm
  rw [show tensorCancel (associator a b c).unit.symm (λ_ (𝟙 (unit : M))) = i.unit.symm by
    ext; simp [i]; rw [← Category.assoc]; erw [← tensor.map₂_comp]; simp] at hr
  have hX := hr.comp hp
  rw [← paste_symm, ← paste_symm] at hX
  have k := IsNatural.of_inverts (associator a b c).counit
    ((isCompatible_pentagonator_rightUnit_tensor a b c).isNatural_symm) hX
    (isCompatible_paste_mate (associatorNat (𝟙 a) (𝟙 b) (rightUnitor c).hom))
  exact isNatural_symm_iff.1 k

/-- A braiding tensored with an object behind the right unitors. -/
theorem isCompatible_associatorNatFirst_rightUnit (x a b : M) :
    IsCompatible
      (BicatSquare.paste (rightUnitorNat (tensorHom (braiding x a) (𝟙 b)))
        (associatorNatFirst (braiding x a) b unit :
          BicatSquare (associator (tensorObj x a) b unit).hom
            (associator (tensorObj a x) b unit).hom
            (tensorHom (tensorHom (braiding x a) (𝟙 b)) (𝟙 unit))
            (tensorHom (braiding x a) (𝟙 (tensorObj b unit)))))
      (BicatSquare.tensor (braidingNat (𝟙 x) (𝟙 a))
        (BicatSquare.id (rightUnitor b).hom)).symm
      ((rightUnit (tensorObj x a) b).symm ≪≫ tensorIso (tensorId x a).symm (Iso.refl _))
      ((rightUnit (tensorObj a x) b).symm ≪≫ tensorIso (tensorId a x).symm (Iso.refl _)) := by
  have hT := isTransformation (B := M)
  have e : (associatorNatFirst (braiding x a) b unit :
      BicatSquare (associator (tensorObj x a) b unit).hom (associator (tensorObj a x) b unit).hom
        _ _) = BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl _) (tensorId b unit))
          (associatorNat (braiding x a) (𝟙 b) (𝟙 unit)) := by ext; simp
  have h₁ := ((isModification.rightUnit_natural (braiding x a) (𝟙 b)).symm).changeSides
    (Iso.refl _) (tensorIso (Iso.refl (braiding x a)) (tensorId b (unit : M)))
  rw [← paste_changeSides (Iso.refl _) (Iso.refl _), changeSides_refl] at h₁
  have e' : BicatSquare.changeSides (Iso.refl _)
      (tensorIso (Iso.refl (braiding x a)) (tensorId b (unit : M)))
      (BicatSquare.tensor (BicatSquare.id (braiding x a)) (rightUnitorNat (𝟙 b))) =
        BicatSquare.tensor (BicatSquare.id (braiding x a))
          (BicatSquare.idSides (rightUnitor b).hom) := by
    rw [hT.rightUnitorNat_id' b, ← changeSides_refl (BicatSquare.id (braiding x a)),
      tensor_changeSides, changeSides_changeSides, changeSides_refl, tensorIso_refl,
      Iso.refl_trans]
    have et : tensorIso (Iso.refl (braiding x a)) (tensorId b (unit : M)).symm ≪≫
        tensorIso (Iso.refl (braiding x a)) (tensorId b (unit : M)) = Iso.refl _ := by
      ext
      simp
      erw [← tensor.map₂_comp]
      simp
      exact tensor.map₂_id _
    rw [et, changeSides_refl]
  have hβ : IsCompatible (BicatSquare.id (braiding x a)) (braidingNat (𝟙 x) (𝟙 a)).symm
      (tensorId x a).symm (tensorId a x).symm := by
    have h := (isNatural_changeSides (idSides (braiding x a)) (tensorId x a).symm
      (tensorId a x).symm).isCompatible_symm
    rw [← hT.braidingNat_id'] at h
    convert h using 1
    ext; simp
  rw [e, tensor_symm, id_symm]
  rw [e'] at h₁
  exact h₁.trans (hβ.tensor (isCompatible_refl _))

/-- The exchange of two factors behind the right unitors, with a unit for the tail. -/
theorem isCompatible_chartTripleHead_rightUnit (x a b : M) :
    IsCompatible (BicatSquare.paste (rightUnitorNat (swapHead x a b)) (chartTripleHead x a b unit))
      (swapHeadNat (𝟙 x) (𝟙 a) (rightUnitor b).hom).symm (chartTripleRightUnit x a b)
      (chartTripleRightUnit a x b) := by
  have hT := isTransformation (B := M)
  have h := (isCompatible_invert_pentagonator_rightUnit x a b).comp
    ((isCompatible_associatorNatFirst_rightUnit x a b).comp
      (isCompatible_pentagonator_rightUnit_tensor a x b))
  simp only [swapHeadNat, paste_symm, chartTripleHead, hT.rightUnitorNat_comp',
    comp_changeSides_right, changeSides_changeSides]
  rw [paste_changeSides, comp_paste, comp_paste]
  rw [show whiskerLeftIso (associator x a b).inv
      (Iso.refl (tensorHom (braiding x a) (𝟙 b) ≫ (associator a x b).hom)) ≪≫ Iso.refl _ =
        Iso.refl _ by ext; simp, changeSides_refl]
  exact h

/-- The exchange of the last two factors behind the right unitors, with a unit for the tail. -/
theorem isCompatible_chartTripleTail_rightUnit (x a b : M) :
    IsCompatible
      (BicatSquare.paste (rightUnitorNat (tensorHom (𝟙 a) (braiding x b)))
        (chartTripleTail a x b unit))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadRightUnit x b)).symm
      (chartTripleRightUnit a x b) (chartTripleRightUnit a b x) := by
  have h := (isCompatible_paste_assoc _ _ _).symm.trans
    (((isModification.rightUnit_natural (𝟙 a) (braiding x b)).symm.pasteRight
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare x b unit))).trans
      ((isCompatible_compTensorLeft (𝟙 a) (rightUnitorNat (braiding x b))
          (exchangeSquare x b unit)).trans
        ((isCompatible_refl (BicatSquare.id (𝟙 a))).tensor (isCompatible_swapHeadRightUnit x b))))
  rw [tensor_symm, id_symm, ← id_id]
  exact h

/-- The exchange with a product behind the right unitors, as a composite of its two factors. -/
abbrev blockRightUnit (x a b : M) :
    BicatSquare (tensorHom (𝟙 x) (rightUnitor (tensorObj a b)).hom)
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (rightUnitor x).hom))
      (braiding x (tensorObj a b) ≫ (associator a b x).hom)
      (swapHead x (tensorObj a b) unit ≫ (associator a b (tensorObj x unit)).hom) :=
  BicatSquare.comp (swapHeadRightUnit x (tensorObj a b)).symm
    (associatorNatThird a b (rightUnitor x).hom).symm

/-- The splitting of an exchange with a unit tail, behind the right unitors. -/
theorem blockExchange_rightUnit (x a b : M) :
    (hexagonExchange x a b).hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (rightUnitor x).hom) ≫
        (blockRightUnit x a b).hom =
      𝟙 _ ⊗≫ (swapPairRightUnit x a b).inv ⊗≫
        (compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (rightUnit a b).symm).inv ▷
          swapPair x a b unit ⊗≫
        tensorHom (𝟙 x) (rightUnitor (tensorObj a b)).hom ◁
          tensorHom (𝟙 x) (associator a b unit).hom ◁ (blockExchange x a b unit).hom ⊗≫
        tensorHom (𝟙 x) (rightUnitor (tensorObj a b)).hom ◁
          (WeakInverse.tensorLeft x (.ofEquivalence (associator a b unit))).unit.inv ▷
            (swapHead x (tensorObj a b) unit ≫ (associator a b (tensorObj x unit)).hom) ⊗≫ 𝟙 _ := by
  have hT := isTransformation (B := M)
  refine (comp_insert_pasting (rightUnit x (tensorObj a b)).symm
    (compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (rightUnit a b).symm)
    (hexagonExchange x a b) (blockExchange x a b unit)
    (WeakInverse.tensorLeft x (.ofEquivalence (associator a b unit))).unit
    (P := swapPairRightUnit x a b) (Xc := BicatSquare.comp
      (BicatSquare.paste (rightUnitorNat (braiding x (tensorObj a b)))
        (exchangeSquare x (tensorObj a b) unit))
      (BicatSquare.paste (rightUnitorNat (associator a b x).hom)
        (pentagonator a b x unit : BicatSquare (associator (tensorObj a b) x unit).hom
          (chartTriple a b x unit) (tensorHom (associator a b x).hom (𝟙 unit))
          (associator a b (tensorObj x unit)).hom)))
    (X₁ := BicatSquare.paste
      (rightUnitorNat (braiding x (tensorObj a b) ≫ (associator a b x).hom))
      (chartTripleBlock x a b unit))
    (X₂ := BicatSquare.paste
      (rightUnitorNat (swapHead x a b ≫ tensorHom (𝟙 a) (braiding x b)))
      (chartTripleTwoExchanges x a b unit)) ?_ ?_ ?_
    ((isCompatible_swapHeadRightUnit x (tensorObj a b)).comp
      (isCompatible_pentagonator_rightUnit a b x))).trans ?_
  · rw [hT.rightUnitorNat_comp']
    refine (paste_insert (compTensorRight (braiding x (tensorObj a b)) (associator a b x).hom unit)
      (associator x (tensorObj a b) unit).unit
      (WeakInverse.tensorLeft x (.ofEquivalence (associator a b unit))).unit
      (rightUnitorNat (braiding x (tensorObj a b))) (rightUnitorNat (associator a b x).hom)
      (pentagonator a b x unit)).trans ?_
    dsimp [exchangeSquare, whiskerLeftIso, whiskerRightIso]
    bicategory
  · exact (show IsNatural _ _ (hexagonExchange x a b).hom _ from
      hT.rightUnitorNat_natural (hexagonExchange x a b).hom).paste
        (isNatural_blockExchange x a b unit)
  · rw [hT.rightUnitorNat_comp', chartTripleTwoExchanges, paste_changeSides, changeSides_refl,
      comp_paste, paste_symm]
    exact (isCompatible_chartTripleHead_rightUnit x a b).comp
      (isCompatible_chartTripleTail_rightUnit x a b)
  · dsimp [swapPairRightUnit, whiskerLeftIso, whiskerRightIso]
    bicategory

/-- The splitting of an exchange with the unit for its tail is the hexagonator `R`. -/
theorem isNatural_pairInsertSquare_rightUnit (x a b : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapHeadRightUnit x (tensorObj a b)) (pairInsertSquare x a b unit))
      (BicatSquare.comp (hexagonSquare x a b) (swapPairRightUnit x a b))
      (compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (rightUnit a b).symm ≪≫ (λ_ _).symm).hom
      (associatorNatThird a b (rightUnitor x).hom).hom := by
  have h := blockExchange_rightUnit x a b
  unfold blockRightUnit at h
  unfold pairInsertSquare hexagonSquare
  rw [← Iso.trans_assoc (compTensorLeft x _ _)]
  generalize compTensorLeft x (rightUnitor (tensorObj a b)).hom (associator a b unit).hom ≪≫
      tensorIso (Iso.refl _) (rightUnit a b).symm = c,
    blockExchange x a b unit = be, hexagonExchange x a b = hex,
    swapPairRightUnit x a b = P, swapHeadRightUnit x (tensorObj a b) = U,
    associatorNatThird a b (rightUnitor x).hom = N,
    (WeakInverse.tensorLeft x (.ofEquivalence (associator a b unit))).unit = η at h ⊢
  simp only [IsNatural]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
    BicategoricalCoherence.iso] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ c.hom ▷ swapPair x a b unit ⊗≫ P.hom ⊗≫
          hex.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (rightUnitor x).hom) ⊗≫
          braiding x (tensorObj a b) ◁ (N.inv ≫ N.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ c.hom ▷ swapPair x a b unit ⊗≫ P.hom ⊗≫
          hex.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (rightUnitor x).hom) ⊗≫
          braiding x (tensorObj a b) ◁ N.inv ⊗≫
          (U.inv ≫ U.hom) ▷ (associator a b (tensorObj x unit)).hom ⊗≫
          braiding x (tensorObj a b) ◁ N.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id U]; bicategory
    _ = 𝟙 _ ⊗≫ c.hom ▷ swapPair x a b unit ⊗≫ P.hom ⊗≫
          (hex.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (rightUnitor x).hom) ≫ (α_ _ _ _).hom ≫
            braiding x (tensorObj a b) ◁ N.inv ≫ (α_ _ _ _).inv ≫
            U.inv ▷ (associator a b (tensorObj x unit)).hom ≫ (α_ _ _ _).hom) ⊗≫
          U.hom ▷ (associator a b (tensorObj x unit)).hom ⊗≫
          braiding x (tensorObj a b) ◁ N.hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ c.hom ▷ swapPair x a b unit ⊗≫ (P.hom ≫ P.inv) ⊗≫
          c.inv ▷ swapPair x a b unit ⊗≫
          tensorHom (𝟙 x) (rightUnitor (tensorObj a b)).hom ◁
            tensorHom (𝟙 x) (associator a b unit).hom ◁ be.hom ⊗≫
          tensorHom (𝟙 x) (rightUnitor (tensorObj a b)).hom ◁ η.inv ▷
            (swapHead x (tensorObj a b) unit ≫ (associator a b (tensorObj x unit)).hom) ⊗≫
          U.hom ▷ (associator a b (tensorObj x unit)).hom ⊗≫
          braiding x (tensorObj a b) ◁ N.hom ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (c.hom ≫ c.inv) ▷ swapPair x a b unit ⊗≫
          tensorHom (𝟙 x) (rightUnitor (tensorObj a b)).hom ◁
            tensorHom (𝟙 x) (associator a b unit).hom ◁ be.hom ⊗≫
          tensorHom (𝟙 x) (rightUnitor (tensorObj a b)).hom ◁ η.inv ▷
            (swapHead x (tensorObj a b) unit ≫ (associator a b (tensorObj x unit)).hom) ⊗≫
          U.hom ▷ (associator a b (tensorObj x unit)).hom ⊗≫
          braiding x (tensorObj a b) ◁ N.hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The involution with the unit for its tail is the syllepsis behind the right unitors. -/
theorem swapHeadRightUnit_involution (x b : M) :
    IsCompatible (BicatSquare.paste (swapHeadRightUnit x b) (swapHeadRightUnit b x))
      (BicatSquare.id (tensorHom (𝟙 x) (rightUnitor b).hom))
      (syllepsis x b).symm (swapHeadInvolution x b unit) := by
  have h₁ := inverts_rightUnitorNat (isTransformation (B := M)) (syllepsis x b).symm
  have e : tensorCancel (syllepsis x b).symm (λ_ (𝟙 (unit : M))) =
      cancelTensorRight (syllepsis x b).symm (unit : M) := by
    ext; simp; rw [← Category.assoc]; erw [← tensor.map₂_comp]; simp
  rw [e] at h₁
  have h₂ := isCompatible_bracket_cancel (associator x b (unit : M)) (associator b x (unit : M))
    (cancelTensorRight (syllepsis x b).symm (unit : M))
  have h := IsCompatible.comp h₁ h₂
  rw [id_comp, ← comp_paste, ← paste_symm, ← paste_symm] at h
  have hn := (isCompatible_swapHeadRightUnit x b).isNatural_symm.paste
    (isCompatible_swapHeadRightUnit b x).isNatural_symm
  rw [swapHeadInvolution_eq]
  exact hn.isCompatible_id h

end SymmetricMonoidalBicategoryData

end Canon
