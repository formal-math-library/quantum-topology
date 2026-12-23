import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport

/-!
# Cancelling composites against their inverses

Three 1-morphisms with one-sided inverses cancel as a composite. The triangle identity passes to
this cancellation, and squares on the factors that are compatible with the single cancellations
paste to squares compatible with the cancellation of the composite. The square on chosen inverses
cancels the square it comes from.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- A composite of three cancels against the composite of its inverses, innermost first. -/
def cancelIso₃ {e₁ : a ⟶ b} {e₂ : b ⟶ c} {e₃ : c ⟶ d} {f₃ : d ⟶ c} {f₂ : c ⟶ b} {f₁ : b ⟶ a}
    (p₁ : e₁ ≫ f₁ ≅ 𝟙 a) (p₂ : e₂ ≫ f₂ ≅ 𝟙 b) (p₃ : e₃ ≫ f₃ ≅ 𝟙 c) :
    (e₁ ≫ e₂ ≫ e₃) ≫ (f₃ ≫ f₂ ≫ f₁) ≅ 𝟙 a :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _
      (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso p₃ _ ≪≫ λ_ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso p₂ _ ≪≫ λ_ _) ≪≫
    p₁

/-- The two ways of cancelling in a composite of three with an inverse agree. -/
def IsZigzag {f : a ⟶ b} {g : b ⟶ a} (p : f ≫ g ≅ 𝟙 a) (q : g ≫ f ≅ 𝟙 b) : Prop :=
  p.hom ▷ f ≫ (λ_ f).hom = (α_ f g f).hom ≫ f ◁ q.hom ≫ (ρ_ f).hom

/-- An equivalence with its inverse satisfies the triangle identity. -/
theorem isZigzag_equivalence (e : a ≌ b) : IsZigzag e.unit.symm e.counit := by
  have h := e.left_triangle_hom
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    Iso.trans_hom] at h
  simp only [IsZigzag, Iso.symm_hom]
  rw [← cancel_epi (e.unit.hom ▷ e.hom), hom_inv_whiskerRight_assoc]
  simp at h
  rw [reassoc_of% h]
  simp

/-- The inverse of an equivalence satisfies the triangle identity. -/
theorem isZigzag_equivalence_inv (e : a ≌ b) : IsZigzag e.counit e.unit.symm := by
  have h := e.right_triangle_hom
  simp only [IsZigzag, Iso.symm_hom]
  rw [← cancel_epi (α_ e.inv e.hom e.inv).inv, Iso.inv_hom_id_assoc,
    ← cancel_epi (e.inv ◁ e.unit.hom), whiskerLeft_hom_inv_assoc]
  simp [rightZigzag, bicategoricalComp] at h
  simp [reassoc_of% h]

/-- The image of a triangle identity is one. -/
theorem IsZigzag.map {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C] (F : B ⥤ᵖ C)
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} {p : f ≫ g ≅ 𝟙 a} {q : g ≫ f ≅ 𝟙 b} (h : IsZigzag p q) :
    IsZigzag ((F.mapComp f g).symm ≪≫ F.map₂Iso p ≪≫ F.mapId a)
      ((F.mapComp g f).symm ≪≫ F.map₂Iso q ≪≫ F.mapId b) := by
  have h' := congrArg F.map₂ h
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    F.map₂_left_unitor, F.map₂_right_unitor, F.map₂_associator] at h'
  simp only [IsZigzag]
  rw [← cancel_epi ((F.mapComp (f ≫ g) f).hom ≫ (F.mapComp f g).hom ▷ F.map f)]
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc, Iso.trans_hom,
    Iso.symm_hom]
  simp at h' ⊢
  exact h'

/-- The triangle identity passes to a composite of three. -/
theorem IsZigzag.cancel₃ {e₁ : a ⟶ b} {e₂ : b ⟶ c} {e₃ : c ⟶ d} {f₃ : d ⟶ c} {f₂ : c ⟶ b}
    {f₁ : b ⟶ a} {p₁ : e₁ ≫ f₁ ≅ 𝟙 a} {q₁ : f₁ ≫ e₁ ≅ 𝟙 b} {p₂ : e₂ ≫ f₂ ≅ 𝟙 b}
    {q₂ : f₂ ≫ e₂ ≅ 𝟙 c} {p₃ : e₃ ≫ f₃ ≅ 𝟙 c} {q₃ : f₃ ≫ e₃ ≅ 𝟙 d} (h₁ : IsZigzag p₁ q₁)
    (h₂ : IsZigzag p₂ q₂) (h₃ : IsZigzag p₃ q₃) :
    IsZigzag (cancelIso₃ p₁ p₂ p₃) (cancelIso₃ q₃ q₂ q₁) := by
  simp only [IsZigzag] at h₁ h₂ h₃ ⊢
  dsimp [cancelIso₃, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ e₁ ◁ e₂ ◁ p₃.hom ▷ (f₂ ≫ f₁ ≫ e₁ ≫ e₂ ≫ e₃) ⊗≫
          e₁ ◁ p₂.hom ▷ (f₁ ≫ e₁ ≫ e₂ ≫ e₃) ⊗≫
          (p₁.hom ▷ e₁ ≫ (λ_ e₁).hom) ▷ (e₂ ≫ e₃) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ e₁ ◁ e₂ ◁ p₃.hom ▷ (f₂ ≫ f₁ ≫ e₁ ≫ e₂ ≫ e₃) ⊗≫
          e₁ ◁ (p₂.hom ▷ ((f₁ ≫ e₁) ≫ e₂ ≫ e₃) ≫ 𝟙 b ◁ q₁.hom ▷ (e₂ ≫ e₃)) ⊗≫ 𝟙 _ := by
      rw [h₁]; bicategory
    _ = 𝟙 _ ⊗≫ e₁ ◁ e₂ ◁ (p₃.hom ▷ (f₂ ≫ (f₁ ≫ e₁) ≫ e₂ ≫ e₃) ≫
            𝟙 c ◁ f₂ ◁ q₁.hom ▷ (e₂ ≫ e₃)) ⊗≫
          e₁ ◁ (p₂.hom ▷ e₂ ≫ (λ_ e₂).hom) ▷ e₃ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e₁ ◁ e₂ ◁ e₃ ◁ f₃ ◁ f₂ ◁ q₁.hom ▷ (e₂ ≫ e₃) ⊗≫
          e₁ ◁ e₂ ◁ (p₃.hom ▷ ((f₂ ≫ e₂) ≫ e₃) ≫ 𝟙 c ◁ q₂.hom ▷ e₃) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, h₂]; bicategory
    _ = 𝟙 _ ⊗≫ e₁ ◁ e₂ ◁ e₃ ◁ f₃ ◁ f₂ ◁ q₁.hom ▷ (e₂ ≫ e₃) ⊗≫
          e₁ ◁ e₂ ◁ e₃ ◁ f₃ ◁ q₂.hom ▷ e₃ ⊗≫
          e₁ ◁ e₂ ◁ (p₃.hom ▷ e₃ ≫ (λ_ e₃).hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h₃]; bicategory

namespace BicatSquare

/-- Squares compatible with the cancellation of each of three factors paste to squares compatible
with the cancellation of the composite. -/
theorem IsCompatible.cancel₃ {a' b' c' d' : B} {h₀ : a ⟶ a'} {h₁ : b ⟶ b'} {h₂ : c ⟶ c'}
    {h₃ : d ⟶ d'} {e₁ : a ⟶ b} {e₂ : b ⟶ c} {e₃ : c ⟶ d} {f₃ : d ⟶ c} {f₂ : c ⟶ b} {f₁ : b ⟶ a}
    {e₁' : a' ⟶ b'} {e₂' : b' ⟶ c'} {e₃' : c' ⟶ d'} {f₃' : d' ⟶ c'} {f₂' : c' ⟶ b'}
    {f₁' : b' ⟶ a'} {p₁ : e₁ ≫ f₁ ≅ 𝟙 a} {p₁' : e₁' ≫ f₁' ≅ 𝟙 a'} {p₂ : e₂ ≫ f₂ ≅ 𝟙 b}
    {p₂' : e₂' ≫ f₂' ≅ 𝟙 b'} {p₃ : e₃ ≫ f₃ ≅ 𝟙 c} {p₃' : e₃' ≫ f₃' ≅ 𝟙 c'}
    {s₁ : BicatSquare e₁ e₁' h₀ h₁} {s₂ : BicatSquare e₂ e₂' h₁ h₂}
    {s₃ : BicatSquare e₃ e₃' h₂ h₃} {t₁ : BicatSquare f₁ f₁' h₁ h₀}
    {t₂ : BicatSquare f₂ f₂' h₂ h₁} {t₃ : BicatSquare f₃ f₃' h₃ h₂}
    (H₁ : IsCompatible (BicatSquare.paste s₁ t₁) (id h₀) p₁ p₁')
    (H₂ : IsCompatible (BicatSquare.paste s₂ t₂) (id h₁) p₂ p₂')
    (H₃ : IsCompatible (BicatSquare.paste s₃ t₃) (id h₂) p₃ p₃') :
    IsCompatible
      (BicatSquare.paste (BicatSquare.paste s₁ (BicatSquare.paste s₂ s₃))
        (BicatSquare.paste t₃ (BicatSquare.paste t₂ t₁)))
      (id h₀) (cancelIso₃ p₁ p₂ p₃) (cancelIso₃ p₁' p₂' p₃') := by
  have k₃ := (isCompatible_paste_assoc s₃ t₃ (BicatSquare.paste t₂ t₁)).symm.trans
    ((H₃.paste (isCompatible_refl (BicatSquare.paste t₂ t₁))).trans (isCompatible_id_paste _))
  have k₂ := (isCompatible_paste_assoc s₂ s₃ (BicatSquare.paste t₃ (BicatSquare.paste t₂ t₁))).trans
    (((isCompatible_refl s₂).paste k₃).trans ((isCompatible_paste_assoc s₂ t₂ t₁).symm.trans
      ((H₂.paste (isCompatible_refl t₁)).trans (isCompatible_id_paste t₁))))
  have k₁ := (isCompatible_paste_assoc s₁ (BicatSquare.paste s₂ s₃)
      (BicatSquare.paste t₃ (BicatSquare.paste t₂ t₁))).trans
    (((isCompatible_refl s₁).paste k₂).trans H₁)
  convert k₁ using 1 <;> ext <;> simp [cancelIso₃]

/-- A square pasted with its mate is compatible with an identity square along the units. -/
theorem isCompatible_paste_mate {a' b' : B} {e : a ≌ b} {e' : a' ≌ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare e.hom e'.hom f g) :
    IsCompatible (BicatSquare.paste s s.mate) (id f) e.unit.symm e'.unit.symm := by
  have h := isZigzag_equivalence e
  simp only [IsZigzag, Iso.symm_hom] at h
  simp only [IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ s.hom ▷ e'.inv ⊗≫ e.hom ◁ e.counit.inv ▷ (g ≫ e'.inv) ⊗≫
          ((e.hom ≫ e.inv) ◁ (s.inv ▷ e'.inv ⊗≫ f ◁ e'.unit.inv) ≫
            e.unit.inv ▷ (f ≫ 𝟙 a')) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ s.hom ▷ e'.inv ⊗≫ e.hom ◁ e.counit.inv ▷ (g ≫ e'.inv) ⊗≫
          (e.unit.inv ▷ e.hom ≫ (λ_ e.hom).hom) ▷ (g ≫ e'.inv) ⊗≫
          s.inv ▷ e'.inv ⊗≫ f ◁ e'.unit.inv ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ s.hom ▷ e'.inv ⊗≫ e.hom ◁ (e.counit.inv ≫ e.counit.hom) ▷ (g ≫ e'.inv) ⊗≫
          s.inv ▷ e'.inv ⊗≫ f ◁ e'.unit.inv ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (s.hom ≫ s.inv) ▷ e'.inv ⊗≫ f ◁ e'.unit.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A mate pasted with its square is compatible with an identity square along the counits. -/
theorem isCompatible_mate_paste {a' b' : B} {e : a ≌ b} {e' : a' ≌ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare e.hom e'.hom f g) :
    IsCompatible (BicatSquare.paste s.mate s) (id g) e.counit e'.counit := by
  have h := isZigzag_equivalence e'
  simp only [IsZigzag, Iso.symm_hom] at h
  simp only [IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 b ◁ g ◁ 𝟙 (e'.inv ≫ e'.hom) ≫ e.counit.inv ▷ (g ≫ e'.inv ≫ e'.hom)) ⊗≫
          e.inv ◁ (s.inv ▷ e'.inv ▷ e'.hom ⊗≫ f ◁ (e'.unit.inv ▷ e'.hom ≫ (λ_ e'.hom).hom) ⊗≫
            s.hom) ⊗≫ e.counit.hom ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 b ◁ g ◁ 𝟙 (e'.inv ≫ e'.hom) ≫ e.counit.inv ▷ (g ≫ e'.inv ≫ e'.hom)) ⊗≫
          e.inv ◁ ((s.inv ▷ (e'.inv ≫ e'.hom) ≫ (f ≫ e'.hom) ◁ e'.counit.hom) ⊗≫
            s.hom) ⊗≫ e.counit.hom ▷ g ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (e.counit.inv ▷ (g ≫ e'.inv ≫ e'.hom) ≫
            (e.inv ≫ e.hom) ◁ g ◁ e'.counit.hom) ⊗≫
          e.inv ◁ (s.inv ≫ s.hom) ⊗≫ e.counit.hom ▷ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (θ := e'.counit.hom)]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ e'.counit.hom ⊗≫ (e.counit.inv ≫ e.counit.hom) ▷ g ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Squares natural along the cancellation of each of three factors compose to squares natural
along the cancellation of the composite. -/
theorem IsNatural.cancel₃ {a' b' c' d' : B} {u₀ : a ⟶ a'} {u₁ : b ⟶ b'} {u₂ : c ⟶ c'}
    {u₃ : d ⟶ d'} {e₁ : a ⟶ b} {e₂ : b ⟶ c} {e₃ : c ⟶ d} {f₃ : d ⟶ c} {f₂ : c ⟶ b} {f₁ : b ⟶ a}
    {e₁' : a' ⟶ b'} {e₂' : b' ⟶ c'} {e₃' : c' ⟶ d'} {f₃' : d' ⟶ c'} {f₂' : c' ⟶ b'}
    {f₁' : b' ⟶ a'} {p₁ : e₁ ≫ f₁ ≅ 𝟙 a} {p₁' : e₁' ≫ f₁' ≅ 𝟙 a'} {p₂ : e₂ ≫ f₂ ≅ 𝟙 b}
    {p₂' : e₂' ≫ f₂' ≅ 𝟙 b'} {p₃ : e₃ ≫ f₃ ≅ 𝟙 c} {p₃' : e₃' ≫ f₃' ≅ 𝟙 c'}
    {s₁ : BicatSquare u₀ u₁ e₁ e₁'} {s₂ : BicatSquare u₁ u₂ e₂ e₂'}
    {s₃ : BicatSquare u₂ u₃ e₃ e₃'} {t₁ : BicatSquare u₁ u₀ f₁ f₁'}
    {t₂ : BicatSquare u₂ u₁ f₂ f₂'} {t₃ : BicatSquare u₃ u₂ f₃ f₃'}
    (H₁ : IsNatural (BicatSquare.comp s₁ t₁) (idSides u₀) p₁.hom p₁'.hom)
    (H₂ : IsNatural (BicatSquare.comp s₂ t₂) (idSides u₁) p₂.hom p₂'.hom)
    (H₃ : IsNatural (BicatSquare.comp s₃ t₃) (idSides u₂) p₃.hom p₃'.hom) :
    IsNatural
      (BicatSquare.comp (BicatSquare.comp s₁ (BicatSquare.comp s₂ s₃))
        (BicatSquare.comp t₃ (BicatSquare.comp t₂ t₁)))
      (idSides u₀) (cancelIso₃ p₁ p₂ p₃).hom (cancelIso₃ p₁' p₂' p₃').hom := by
  have k₃ := (isNatural_comp_assoc s₃ t₃ (BicatSquare.comp t₂ t₁)).inv_cells.trans
    ((H₃.comp (isNatural_refl (BicatSquare.comp t₂ t₁))).trans (isNatural_idSides_comp _))
  have k₂ := (isNatural_comp_assoc s₂ s₃ (BicatSquare.comp t₃ (BicatSquare.comp t₂ t₁))).trans
    (((isNatural_refl s₂).comp k₃).trans ((isNatural_comp_assoc s₂ t₂ t₁).inv_cells.trans
      ((H₂.comp (isNatural_refl t₁)).trans (isNatural_idSides_comp t₁))))
  have k₁ := (isNatural_comp_assoc s₁ (BicatSquare.comp s₂ s₃)
      (BicatSquare.comp t₃ (BicatSquare.comp t₂ t₁))).trans
    (((isNatural_refl s₁).comp k₂).trans H₁)
  convert k₁ using 1 <;> simp [cancelIso₃]

/-- The square on inverses of `f` and `g` followed by the square cancels. -/
theorem isNatural_invert_comp {a' b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {f' : a' ⟶ a} {g' : b' ⟶ b} (s : BicatSquare u v f g) (i : WeakInverse f f')
    (j : WeakInverse g g') (z : IsZigzag j.unit.symm j.counit) :
    IsNatural (BicatSquare.comp (invert s i j) s) (idSides v) i.counit.hom j.counit.hom := by
  simp only [IsNatural, IsZigzag, Iso.symm_hom] at z ⊢
  dsimp [invert, whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ f' ◁ s.hom ⊗≫ f' ◁ u ◁ j.unit.hom ▷ g ⊗≫ f' ◁ s.inv ▷ (g' ≫ g) ⊗≫
          (i.counit.hom ▷ (v ≫ g' ≫ g) ≫ 𝟙 a' ◁ v ◁ j.counit.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ s.hom ⊗≫ f' ◁ u ◁ j.unit.hom ▷ g ⊗≫
          f' ◁ (s.inv ▷ (g' ≫ g) ≫ (f ≫ v) ◁ j.counit.hom) ⊗≫ i.counit.hom ▷ v ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ s.hom ⊗≫ f' ◁ u ◁ (j.unit.hom ▷ g ≫ (α_ g g' g).hom ≫
          g ◁ j.counit.hom ≫ (ρ_ g).hom) ⊗≫ f' ◁ s.inv ⊗≫ i.counit.hom ▷ v ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ s.hom ⊗≫ f' ◁ u ◁ ((j.unit.hom ≫ j.unit.inv) ▷ g) ⊗≫ f' ◁ s.inv ⊗≫
          i.counit.hom ▷ v ⊗≫ 𝟙 _ := by rw [← z]; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ (s.hom ≫ s.inv) ⊗≫ i.counit.hom ▷ v ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The square followed by the square on inverses of `f` and `g` cancels. -/
theorem isNatural_comp_invert {a' b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {f' : a' ⟶ a} {g' : b' ⟶ b} (s : BicatSquare u v f g) (i : WeakInverse f f')
    (j : WeakInverse g g') (z : IsZigzag i.unit.symm i.counit) :
    IsNatural (BicatSquare.comp s (invert s i j)) (idSides u) i.unit.inv j.unit.inv := by
  simp only [IsNatural, IsZigzag, Iso.symm_hom] at z ⊢
  dsimp [invert, whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ f ◁ f' ◁ u ◁ j.unit.hom ⊗≫ f ◁ f' ◁ s.inv ▷ g' ⊗≫
          ((α_ f f' f).hom ≫ f ◁ i.counit.hom ≫ (ρ_ f).hom) ▷ (v ≫ g') ⊗≫
          s.hom ▷ g' ⊗≫ u ◁ j.unit.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ f' ◁ u ◁ j.unit.hom ⊗≫ ((f ≫ f') ◁ (s.inv ▷ g') ≫
            i.unit.inv ▷ ((f ≫ v) ≫ g')) ⊗≫
          s.hom ▷ g' ⊗≫ u ◁ j.unit.inv ⊗≫ 𝟙 _ := by rw [← z]; bicategory
    _ = 𝟙 _ ⊗≫ ((f ≫ f') ◁ (u ◁ j.unit.hom) ≫ i.unit.inv ▷ (u ≫ g ≫ g')) ⊗≫
          (s.inv ≫ s.hom) ▷ g' ⊗≫ u ◁ j.unit.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ i.unit.inv ▷ u ⊗≫ u ◁ (j.unit.hom ≫ j.unit.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end BicatSquare

end Canon
