import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.InvertSidesNatural
import Canon.Other.Proofs.Lemmas.Category.TensorSquare

/-!
# Squares with squares on inverse sides

A square `s` is inverted by `s'` when their pasting is compatible with an identity square along
given cancellations of the sides. Inversion is respected by composition and tensor products and
holds for the squares of the associator, the unitors and the braiding; squares inverted along the
same cancellations are natural along 2-cells exactly as the squares they invert.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

/-- The tensor product of weak inverses. -/
abbrev WeakInverse.tensor {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]
    {a a' b b' : B} {f : a ⟶ a'} {f' : a' ⟶ a} {g : b ⟶ b'} {g' : b' ⟶ b}
    (i : WeakInverse f f') (j : WeakInverse g g') :
    WeakInverse (tensorHom f g) (tensorHom f' g') where
  unit := (tensorId a b).symm ≪≫ tensorIso i.unit j.unit ≪≫ (tensorComp f g f' g').symm
  counit := tensorComp f' g' f g ≪≫ tensorIso i.counit j.counit ≪≫ tensorId a' b'

/-- The identity as its own weak inverse. -/
abbrev WeakInverse.id {B : Type u} [Bicategory.{w, v} B] (a : B) : WeakInverse (𝟙 a) (𝟙 a) :=
  ⟨(λ_ _).symm, λ_ _⟩

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B]
  {a a' a'' b b' b'' c c' c'' : B} {u : a ⟶ b} {v : a' ⟶ b'} {w₀ : a'' ⟶ b''}
  {u' : b ⟶ a} {v' : b' ⟶ a'} {w₀' : b'' ⟶ a''} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}

/-- A square pasted with a second one is compatible with an identity square along cancellations
of the sides. -/
def Inverts (s : BicatSquare u v f g) (s' : BicatSquare u' v' g f) (ι : u ≫ u' ≅ 𝟙 a)
    (κ : v ≫ v' ≅ 𝟙 a') : Prop :=
  IsCompatible (BicatSquare.paste s s') (BicatSquare.id f) ι κ

/-- A square is inverted by the square on inverses. -/
theorem inverts_invertSides (s : BicatSquare u v f g) (i : WeakInverse u u')
    (j : WeakInverse v v') :
    Inverts s (invertSides s i j) i.unit.symm j.unit.symm :=
  isCompatible_paste_invertSides s i j

/-- Squares compatible with identity squares along the same cancellations are natural along equal
2-cells on their sides. -/
theorem isNatural_of_compatible_id {v₀ : a' ⟶ a'} {u₀ : a ⟶ a} {ι : u₀ ≅ 𝟙 a} {κ : v₀ ≅ 𝟙 a'}
    {s : BicatSquare u₀ v₀ f f} {s₁ : BicatSquare u₀ v₀ f₁ f₁}
    (h : IsCompatible s (BicatSquare.id f) ι κ) (h₁ : IsCompatible s₁ (BicatSquare.id f₁) ι κ)
    (η : f ⟶ f₁) : IsNatural s s₁ η η := by
  simp only [IsCompatible, Iso.trans_hom, Iso.symm_hom] at h h₁
  simp only [IsNatural]
  rw [← cancel_mono (ι.hom ▷ f₁), Category.assoc, Category.assoc, ← h₁, ← whisker_exchange_assoc,
    whisker_exchange, ← reassoc_of% h]
  simp [id_whiskerLeft]

/-- Squares inverting squares natural along 2-cells are natural along the exchanged 2-cells. -/
theorem IsNatural.of_inverts {u₀ : b ⟶ a} (i : u₀ ≫ u ≅ 𝟙 b) {A : BicatSquare u v f g}
    {B' : BicatSquare u v f₁ g₁} {A' : BicatSquare u' v' g f} {B₁ : BicatSquare u' v' g₁ f₁}
    {ι : u ≫ u' ≅ 𝟙 a} {κ : v ≫ v' ≅ 𝟙 a'} {p : f ⟶ f₁} {q : g ⟶ g₁}
    (h : IsNatural A B' p q) (hA : Inverts A A' ι κ) (hB : Inverts B' B₁ ι κ) :
    IsNatural A' B₁ q p :=
  IsNatural.of_paste_left i h (isNatural_of_compatible_id hA hB p)

/-- Squares whose composite is natural to a square with identity sides are inverted, transposed. -/
theorem Inverts.of_isNatural {f' : a' ⟶ a} {g' : b' ⟶ b} {s : BicatSquare u v f g}
    {s' : BicatSquare v u f' g'} {ι : f ≫ f' ≅ 𝟙 a} {κ : g ≫ g' ≅ 𝟙 b}
    (h : IsNatural (BicatSquare.comp s s') (idSides u) ι.hom κ.hom) :
    Inverts (u := f) (v := g) (f := u) (g := v) s.symm
      (s'.symm : BicatSquare f' g' v u) ι κ := by
  rw [Inverts, IsCompatible]
  have e : (BicatSquare.paste (u := f) (v := g) (f := u) (g := v) s.symm
      (s'.symm : BicatSquare f' g' v u)).symm = BicatSquare.comp s s' := by
    rw [paste_symm]; rfl
  have e' : (BicatSquare.id u).symm = idSides u := by ext; simp
  refine isNatural_symm_iff.1 ?_
  rw [e, e']
  exact h

/-- Squares inverted along cancellations give composites natural to a square with identity
sides. -/
theorem Inverts.isNatural {f' : a' ⟶ a} {g' : b' ⟶ b} {s : BicatSquare u v f g}
    {s' : BicatSquare v u f' g'} {ι : f ≫ f' ≅ 𝟙 a} {κ : g ≫ g' ≅ 𝟙 b}
    (h : Inverts (u := f) (v := g) (f := u) (g := v) s.symm
      (s'.symm : BicatSquare f' g' v u) ι κ) :
    IsNatural (BicatSquare.comp s s') (idSides u) ι.hom κ.hom := by
  have e : (BicatSquare.paste (u := f) (v := g) (f := u) (g := v) s.symm
      (s'.symm : BicatSquare f' g' v u)).symm = BicatSquare.comp s s' := by
    rw [paste_symm]; rfl
  have e' : (BicatSquare.id u).symm = idSides u := by ext; simp
  rw [← e, ← e']
  exact IsCompatible.isNatural_symm h

/-- An identity square transposed has identity sides. -/
theorem id_symm (h : a ⟶ a') : (BicatSquare.id h).symm = idSides h := by
  ext; simp

/-- Composites of inverted squares are inverted. -/
theorem Inverts.comp {f₂ : a' ⟶ a''} {g₂ : b' ⟶ b''} {s : BicatSquare u v f g}
    {t : BicatSquare v w₀ f₂ g₂} {s' : BicatSquare u' v' g f} {t' : BicatSquare v' w₀' g₂ f₂}
    {ι : u ≫ u' ≅ 𝟙 a} {κ : v ≫ v' ≅ 𝟙 a'} {ρ : w₀ ≫ w₀' ≅ 𝟙 a''}
    (hs : Inverts s s' ι κ) (ht : Inverts t t' κ ρ) :
    Inverts (BicatSquare.comp s t) (BicatSquare.comp s' t') ι ρ := by
  have h := IsCompatible.comp hs ht
  rw [id_comp, ← comp_paste] at h
  exact h

/-- Squares with identity sides are inverted along one cancellation. -/
theorem inverts_idSides (ι : u ≫ u' ≅ 𝟙 a) : Inverts (idSides u) (idSides u') ι ι := by
  have h := isCompatible_idSides ι
  rw [← id_id, ← paste_idSides] at h
  exact h

section

variable [SymmetricMonoidalBicategoryData B]

/-- The cancellation of a tensor product from cancellations of the factors. -/
abbrev tensorCancel {f : a ⟶ a'} {f' : a' ⟶ a} {g : b ⟶ b'} {g' : b' ⟶ b} (ι : f ≫ f' ≅ 𝟙 a)
    (κ : g ≫ g' ≅ 𝟙 b) : tensorHom f g ≫ tensorHom f' g' ≅ 𝟙 (tensorObj a b) :=
  tensorComp f g f' g' ≪≫ tensorIso ι κ ≪≫ tensorId a b

/-- The tensor product of invertible 2-cells composes. -/
theorem tensorIso_trans {f f' f'' : a ⟶ a'} {g g' g'' : b ⟶ b'} (η : f ≅ f') (η' : f' ≅ f'')
    (θ : g ≅ g') (θ' : g' ≅ g'') :
    tensorIso (η ≪≫ η') (θ ≪≫ θ') = tensorIso η θ ≪≫ tensorIso η' θ' := by
  ext
  exact SymmetricMonoidalBicategoryData.tensor.map₂_comp (f := f ×ₘ g) (g := f' ×ₘ g')
    (h := f'' ×ₘ g'') (η.hom, θ.hom) (η'.hom, θ'.hom)

/-- Tensor products of inverted squares are inverted. -/
theorem Inverts.tensor {d d' e e' : B} {x : d ⟶ e} {y : d' ⟶ e'} {x' : e ⟶ d} {y' : e' ⟶ d'}
    {h : d ⟶ d'} {k : e ⟶ e'} {s : BicatSquare u v f g} {s' : BicatSquare u' v' g f}
    {t : BicatSquare x y h k} {t' : BicatSquare x' y' k h} {ι : u ≫ u' ≅ 𝟙 a}
    {κ : v ≫ v' ≅ 𝟙 a'} {ι' : x ≫ x' ≅ 𝟙 d} {κ' : y ≫ y' ≅ 𝟙 d'}
    (hs : Inverts s s' ι κ) (ht : Inverts t t' ι' κ') :
    Inverts (BicatSquare.tensor s t) (BicatSquare.tensor s' t') (tensorCancel ι ι')
      (tensorCancel κ κ') :=
  (isCompatible_tensor_paste s s' t t').symm.trans
    ((IsCompatible.tensor hs ht).trans (isCompatible_tensor_id f h))

variable (hB : IsTransformation B)
include hB

/-- The associator squares at inverse 1-morphisms invert each other. -/
theorem inverts_associatorNat {f' : a' ⟶ a} {g₀ : b ⟶ b'} {g' : b' ⟶ b} {h : c ⟶ c'}
    {h' : c' ⟶ c} (ι : f ≫ f' ≅ 𝟙 a) (κ : g₀ ≫ g' ≅ 𝟙 b) (ρ : h ≫ h' ≅ 𝟙 c) :
    Inverts (associatorNat f g₀ h).symm (associatorNat f' g' h').symm
      (tensorCancel (tensorCancel ι κ) ρ) (tensorCancel ι (tensorCancel κ ρ)) := by
  refine Inverts.of_isNatural ?_
  have h₁ := isNatural_changeSides (BicatSquare.comp (associatorNat f g₀ h)
    (associatorNat f' g' h')) (tensorComp (tensorHom f g₀) h (tensorHom f' g') h' ≪≫
      tensorIso (tensorComp f g₀ f' g') (Iso.refl _))
    (tensorComp f (tensorHom g₀ h) f' (tensorHom g' h') ≪≫
      tensorIso (Iso.refl _) (tensorComp g₀ h g' h'))
  rw [← hB.associatorNat_comp'] at h₁
  have h₂ : IsNatural (associatorNat (f ≫ f') (g₀ ≫ g') (h ≫ h'))
      (associatorNat (𝟙 a) (𝟙 b) (𝟙 c)) (tensorIso (tensorIso ι κ) ρ).hom
      (tensorIso ι (tensorIso κ ρ)).hom :=
    hB.associatorNat_natural ι.hom κ.hom ρ.hom
  rw [hB.associatorNat_id'] at h₂
  have h₃ := (h₁.trans h₂).trans (IsNatural.inv_cells (isNatural_changeSides
    (idSides (SymmetricMonoidalBicategoryData.associator a b c).hom)
    (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) c).symm
    (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c)).symm))
  convert h₃ using 1
  · rw [show tensorCancel (tensorCancel ι κ) ρ = tensorComp _ _ _ _ ≪≫
      tensorIso (tensorComp f g₀ f' g' ≪≫ tensorIso ι κ ≪≫ tensorId a b)
        (Iso.refl _ ≪≫ ρ ≪≫ Iso.refl _) ≪≫ tensorId (tensorObj a b) c by simp,
      tensorIso_trans, tensorIso_trans]
    simp
  · rw [show tensorCancel ι (tensorCancel κ ρ) = tensorComp _ _ _ _ ≪≫
      tensorIso (Iso.refl _ ≪≫ ι ≪≫ Iso.refl _)
        (tensorComp g₀ h g' h' ≪≫ tensorIso κ ρ ≪≫ tensorId b c) ≪≫
          tensorId a (tensorObj b c) by simp,
      tensorIso_trans, tensorIso_trans]
    simp

/-- The left unitor squares at inverse 1-morphisms invert each other. -/
theorem inverts_leftUnitorNat {f' : a' ⟶ a} (ι : f ≫ f' ≅ 𝟙 a) :
    Inverts (leftUnitorNat f).symm (leftUnitorNat f').symm
      (tensorCancel (λ_ (𝟙 (unit : B))) ι) ι := by
  refine Inverts.of_isNatural ?_
  have h₁ := isNatural_changeSides (BicatSquare.comp (leftUnitorNat f) (leftUnitorNat f'))
    (compTensorLeft unit f f') (Iso.refl _)
  rw [← hB.leftUnitorNat_comp'] at h₁
  have h₂ : IsNatural (leftUnitorNat (f ≫ f')) (leftUnitorNat (𝟙 a))
      (tensorIso (Iso.refl (𝟙 (unit : B))) ι).hom ι.hom := hB.leftUnitorNat_natural ι.hom
  rw [hB.leftUnitorNat_id'] at h₂
  have h₃ := (h₁.trans h₂).trans (IsNatural.inv_cells (isNatural_changeSides
    (idSides (SymmetricMonoidalBicategoryData.leftUnitor a).hom)
    (tensorId (unit : B) a).symm (Iso.refl _)))
  convert h₃ using 1
  · rw [show tensorCancel (λ_ (𝟙 (unit : B))) ι = tensorComp _ _ _ _ ≪≫
      tensorIso (λ_ (𝟙 (unit : B)) ≪≫ Iso.refl _) (Iso.refl _ ≪≫ ι) ≪≫ tensorId unit a by simp,
      tensorIso_trans]
    simp
  · simp

/-- The right unitor squares at inverse 1-morphisms invert each other. -/
theorem inverts_rightUnitorNat {f' : a' ⟶ a} (ι : f ≫ f' ≅ 𝟙 a) :
    Inverts (rightUnitorNat f).symm (rightUnitorNat f').symm
      ι (tensorCancel ι (λ_ (𝟙 (unit : B)))) := by
  refine Inverts.of_isNatural ?_
  have h₁ := isNatural_changeSides (BicatSquare.comp (rightUnitorNat f) (rightUnitorNat f'))
    (Iso.refl _) (compTensorRight f f' unit)
  rw [← hB.rightUnitorNat_comp'] at h₁
  have h₂ : IsNatural (rightUnitorNat (f ≫ f')) (rightUnitorNat (𝟙 a))
      ι.hom (tensorIso ι (Iso.refl (𝟙 (unit : B)))).hom := hB.rightUnitorNat_natural ι.hom
  rw [hB.rightUnitorNat_id'] at h₂
  have h₃ := (h₁.trans h₂).trans (IsNatural.inv_cells (isNatural_changeSides
    (idSides (SymmetricMonoidalBicategoryData.rightUnitor a).hom)
    (Iso.refl _) (tensorId a (unit : B)).symm))
  convert h₃ using 1
  · simp
  · rw [show tensorCancel ι (λ_ (𝟙 (unit : B))) = tensorComp _ _ _ _ ≪≫
      tensorIso (Iso.refl _ ≪≫ ι) (λ_ (𝟙 (unit : B)) ≪≫ Iso.refl _) ≪≫ tensorId a unit by simp,
      tensorIso_trans]
    simp

/-- The braiding squares at inverse 1-morphisms invert each other. -/
theorem inverts_braidingNat {f' : a' ⟶ a} {g₀ : b ⟶ b'} {g' : b' ⟶ b} (ι : f ≫ f' ≅ 𝟙 a)
    (κ : g₀ ≫ g' ≅ 𝟙 b) :
    Inverts (braidingNat f g₀).symm (braidingNat f' g').symm
      (tensorCancel ι κ) (tensorCancel κ ι) := by
  refine Inverts.of_isNatural ?_
  have h₁ := isNatural_changeSides (BicatSquare.comp (braidingNat f g₀) (braidingNat f' g'))
    (tensorComp f g₀ f' g') (tensorComp g₀ f g' f')
  rw [← hB.braidingNat_comp'] at h₁
  have h₂ : IsNatural (braidingNat (f ≫ f') (g₀ ≫ g')) (braidingNat (𝟙 a) (𝟙 b))
      (tensorIso ι κ).hom (tensorIso κ ι).hom := hB.braidingNat_natural ι.hom κ.hom
  rw [hB.braidingNat_id'] at h₂
  have h₃ := (h₁.trans h₂).trans (IsNatural.inv_cells (isNatural_changeSides
    (idSides (SymmetricMonoidalBicategoryData.braiding a b))
    (tensorId a b).symm (tensorId b a).symm))
  convert h₃ using 1 <;> simp

end

end BicatSquare

end Canon
