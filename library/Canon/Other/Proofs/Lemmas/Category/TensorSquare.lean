import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square

/-!
# Tensor products of squares

The tensor product of squares respects composition, pasting, changes of sides and identity
squares, up to the tensorator. The squares of the associator, the unitors and the braiding at
composites and identities are rewritten in the same terms.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {B : Type u} [Bicategory.{w, v} B]

namespace BicatSquare

/-- Changing a side there and back on the right does nothing. -/
theorem whiskerRightIso_symm_trans {a b c : B} {f g : a ⟶ b} (p : f ≅ g) (v : b ⟶ c) {k : a ⟶ c}
    (A : g ≫ v ≅ k) : whiskerRightIso p.symm v ≪≫ whiskerRightIso p v ≪≫ A = A := by
  ext; simp [whiskerRightIso]

/-- Solving for a 2-cell followed by a whiskered one. -/
theorem eq_trans_whiskerLeftIso_symm {a b c : B} {u : a ⟶ b} {f g : b ⟶ c} {k : a ⟶ c}
    {A : k ≅ u ≫ f} {q : f ≅ g} {R : k ≅ u ≫ g} (e : A ≪≫ whiskerLeftIso u q = R) :
    A = R ≪≫ whiskerLeftIso u q.symm := by
  subst e
  ext; simp [whiskerLeftIso]

/-- A pair of squares as a square in the product bicategory. -/
abbrev pair {a a' b b' c c' d d' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {u' : c ⟶ d} {v' : c' ⟶ d'} {f' : c ⟶ c'} {g' : d ⟶ d'} (s : BicatSquare u v f g)
    (t : BicatSquare u' v' f' g') :
    BicatSquare (B := B × B) (a := (a, c)) (a' := (a', c')) (b := (b, d)) (b' := (b', d'))
      (u ×ₘ u') (v ×ₘ v') (f ×ₘ f') (g ×ₘ g') :=
  Iso.prod s t

variable [SymmetricMonoidalBicategoryData B]
variable {a a' a'' b b' b'' c c' c'' d d' d'' x x' y y' : B}

/-- The tensor product of squares is the image of their pair. -/
theorem tensor_eq_mapPseudofunctor {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {u' : c ⟶ d} {v' : c' ⟶ d'} {f' : c ⟶ c'} {g' : d ⟶ d'} (s : BicatSquare u v f g)
    (t : BicatSquare u' v' f' g') :
    BicatSquare.tensor s t = mapPseudofunctor SymmetricMonoidalBicategoryData.tensor (pair s t) :=
  rfl

/-- The tensor product of composed squares is a composition. -/
theorem tensor_comp {u : a ⟶ b} {v : a' ⟶ b'} {w₀ : a'' ⟶ b''} {f : a ⟶ a'} {f₂ : a' ⟶ a''}
    {g : b ⟶ b'} {g₂ : b' ⟶ b''} {u' : c ⟶ d} {v' : c' ⟶ d'} {w' : c'' ⟶ d''} {f' : c ⟶ c'}
    {f₂' : c' ⟶ c''} {g' : d ⟶ d'} {g₂' : d' ⟶ d''} (s : BicatSquare u v f g)
    (t : BicatSquare v w₀ f₂ g₂) (s' : BicatSquare u' v' f' g')
    (t' : BicatSquare v' w' f₂' g₂') :
    BicatSquare.tensor (comp s t) (comp s' t') =
      changeSides (tensorComp f f' f₂ f₂') (tensorComp g g' g₂ g₂')
        (comp (BicatSquare.tensor s s') (BicatSquare.tensor t t')) :=
  mapPseudofunctor_comp SymmetricMonoidalBicategoryData.tensor (pair s s') (pair t t')

/-- The tensor product of squares with changed sides. -/
theorem tensor_changeSides {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}
    {u' : c ⟶ d} {v' : c' ⟶ d'} {f' f₁' : c ⟶ c'} {g' g₁' : d ⟶ d'} (p : f ≅ f₁) (q : g ≅ g₁)
    (s : BicatSquare u v f g) (p' : f' ≅ f₁') (q' : g' ≅ g₁') (t : BicatSquare u' v' f' g') :
    BicatSquare.tensor (changeSides p q s) (changeSides p' q' t) =
      changeSides (tensorIso p p') (tensorIso q q') (BicatSquare.tensor s t) :=
  mapPseudofunctor_changeSides SymmetricMonoidalBicategoryData.tensor
    (Iso.prod p p' : (f ×ₘ f' : (a, c) ⟶ (a', c')) ≅ (f₁ ×ₘ f₁'))
    (Iso.prod q q' : (g ×ₘ g' : (b, d) ⟶ (b', d')) ≅ (g₁ ×ₘ g₁')) (pair s t)

/-- The tensor product of squares with identity sides. -/
theorem tensor_idSides (u : a ⟶ b) (u' : c ⟶ d) :
    BicatSquare.tensor (idSides u) (idSides u') =
      changeSides (tensorId a c).symm (tensorId b d).symm (idSides (tensorHom u u')) :=
  mapPseudofunctor_idSides SymmetricMonoidalBicategoryData.tensor (u ×ₘ u' : (a, c) ⟶ (b, d))

/-- The tensor product of identity squares is compatible with an identity square. -/
theorem isCompatible_tensor_id (f : a ⟶ a') (g : b ⟶ b') :
    IsCompatible (BicatSquare.tensor (id f) (id g)) (id (tensorHom f g)) (tensorId a b) (tensorId
        a' b') :=
  isCompatible_mapPseudofunctor_id SymmetricMonoidalBicategoryData.tensor
    (f ×ₘ g : (a, b) ⟶ (a', b'))

/-- The tensor product of pasted squares is compatible with the pasted tensor products. -/
theorem isCompatible_tensor_paste {u : a ⟶ b} {v : a' ⟶ b'} {u₂ : b ⟶ x} {v₂ : b' ⟶ x'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : x ⟶ x'} {u' : c ⟶ d} {v' : c' ⟶ d'} {u₂' : d ⟶ y}
    {v₂' : d' ⟶ y'} {f' : c ⟶ c'} {g' : d ⟶ d'} {h' : y ⟶ y'} (s : BicatSquare u v f g)
    (t : BicatSquare u₂ v₂ g h) (s' : BicatSquare u' v' f' g')
    (t' : BicatSquare u₂' v₂' g' h') :
    IsCompatible (BicatSquare.tensor (BicatSquare.paste s t) (BicatSquare.paste s' t'))
      (BicatSquare.paste (BicatSquare.tensor s s') (BicatSquare.tensor t t'))
      (tensorComp u u' u₂ u₂').symm (tensorComp v v' v₂ v₂').symm :=
  isCompatible_mapPseudofunctor_paste SymmetricMonoidalBicategoryData.tensor (pair s s')
    (pair t t')

/-- The tensor product respects compatibility. -/
theorem IsCompatible.tensor {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {u' u₁' : c ⟶ d} {v' v₁' : c' ⟶ d'} {f' : c ⟶ c'} {g' : d ⟶ d'}
    {s : BicatSquare u v f g} {s₁ : BicatSquare u₁ v₁ f g} {t : BicatSquare u' v' f' g'}
    {t₁ : BicatSquare u₁' v₁' f' g'} {p : u ≅ u₁} {q : v ≅ v₁} {p' : u' ≅ u₁'}
    {q' : v' ≅ v₁'} (hs : IsCompatible s s₁ p q) (ht : IsCompatible t t₁ p' q') :
    IsCompatible (BicatSquare.tensor s t) (BicatSquare.tensor s₁ t₁) (tensorIso p p')
      (tensorIso q q') :=
  IsCompatible.mapPseudofunctor SymmetricMonoidalBicategoryData.tensor (s := pair s t)
    (t := pair s₁ t₁) (p := Iso.prod p p') (p' := Iso.prod q q') (Prod.ext hs ht)

end BicatSquare

namespace SymmetricMonoidalBicategoryData

variable [SymmetricMonoidalBicategoryData B] {a a' a'' b b' b'' c c' c'' : B}

/-- The tensor product of identity 2-cells is the identity. -/
theorem tensorIso_refl (f : a ⟶ a') (g : b ⟶ b') :
    tensorIso (Iso.refl f) (Iso.refl g) = Iso.refl (tensorHom f g) := by
  ext
  exact tensor.map₂_id _

/-- The tensor product of inverse 2-cells. -/
theorem tensorIso_symm {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ≅ f') (θ : g ≅ g') :
    (tensorIso η θ).symm = tensorIso η.symm θ.symm :=
  rfl

/-- The associator square at composites. -/
theorem IsTransformation.associatorNat_comp' (h : IsTransformation B) (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') (k : c ⟶ c') (k' : c' ⟶ c'') :
    associatorNat (f ≫ f') (g ≫ g') (k ≫ k') =
      BicatSquare.changeSides
        (tensorComp (tensorHom f g) k (tensorHom f' g') k' ≪≫ tensorIso (tensorComp f g f' g')
            (Iso.refl _))
        (tensorComp f (tensorHom g k) f' (tensorHom g' k') ≪≫ tensorIso (Iso.refl _) (tensorComp g
            k g' k'))
        (BicatSquare.comp (associatorNat f g k) (associatorNat f' g' k')) := by
  rw [BicatSquare.changeSides, ← h.associatorNat_comp, BicatSquare.whiskerRightIso_symm_trans]

/-- The left unitor square at a composite. -/
theorem IsTransformation.leftUnitorNat_comp' (h : IsTransformation B) (f : a ⟶ a')
    (f' : a' ⟶ a'') :
    leftUnitorNat (f ≫ f') = BicatSquare.changeSides (compTensorLeft unit f f') (Iso.refl _)
      (BicatSquare.comp (leftUnitorNat f) (leftUnitorNat f')) := by
  rw [BicatSquare.changeSides, ← h.leftUnitorNat_comp, Iso.trans_assoc,
    BicatSquare.whiskerRightIso_symm_trans]
  ext; simp [whiskerLeftIso]

/-- The right unitor square at a composite. -/
theorem IsTransformation.rightUnitorNat_comp' (h : IsTransformation B) (f : a ⟶ a')
    (f' : a' ⟶ a'') :
    rightUnitorNat (f ≫ f') = BicatSquare.changeSides (Iso.refl _) (compTensorRight f f' unit)
      (BicatSquare.comp (rightUnitorNat f) (rightUnitorNat f')) := by
  rw [BicatSquare.changeSides, h.rightUnitorNat_comp]
  ext; simp [whiskerRightIso, whiskerLeftIso]

/-- The braiding square at composites. -/
theorem IsTransformation.braidingNat_comp' (h : IsTransformation B) (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    braidingNat (f ≫ f') (g ≫ g') = BicatSquare.changeSides (tensorComp f g f' g')
      (tensorComp g f g' f') (BicatSquare.comp (braidingNat f g) (braidingNat f' g')) := by
  rw [BicatSquare.changeSides, ← h.braidingNat_comp]
  ext; simp [whiskerRightIso]

/-- The associator square at identities. -/
theorem IsTransformation.associatorNat_id' (h : IsTransformation B) (a b c : B) :
    associatorNat (𝟙 a) (𝟙 b) (𝟙 c) = BicatSquare.changeSides
      (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) c).symm
      (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c)).symm
      (BicatSquare.idSides (associator a b c).hom) := by
  rw [BicatSquare.eq_trans_whiskerLeftIso_symm (h.associatorNat_id a b c)]
  ext; simp [whiskerLeftIso, whiskerRightIso]

/-- The left unitor square at an identity. -/
theorem IsTransformation.leftUnitorNat_id' (h : IsTransformation B) (a : B) :
    leftUnitorNat (𝟙 a) = BicatSquare.changeSides (tensorId unit a).symm (Iso.refl _)
      (BicatSquare.idSides (leftUnitor a).hom) := by
  rw [BicatSquare.changeSides, h.leftUnitorNat_id]
  ext; simp [whiskerRightIso, whiskerLeftIso]

/-- The right unitor square at an identity. -/
theorem IsTransformation.rightUnitorNat_id' (h : IsTransformation B) (a : B) :
    rightUnitorNat (𝟙 a) = BicatSquare.changeSides (Iso.refl _) (tensorId a unit).symm
      (BicatSquare.idSides (rightUnitor a).hom) := by
  ext
  have e := congrArg Iso.hom (h.rightUnitorNat_id a)
  simp only [Iso.trans_hom, whiskerLeftIso, Iso.symm_hom] at e
  rw [← cancel_mono ((rightUnitor a).hom ◁ (tensorId a unit).hom), e]
  simp [whiskerLeftIso, whiskerRightIso]

/-- The braiding square at identities. -/
theorem IsTransformation.braidingNat_id' (h : IsTransformation B) (a b : B) :
    braidingNat (𝟙 a) (𝟙 b) = BicatSquare.changeSides (tensorId a b).symm (tensorId b a).symm
      (BicatSquare.idSides (braiding a b)) := by
  ext
  have e := congrArg Iso.hom (h.braidingNat_id a b)
  simp only [Iso.trans_hom, whiskerLeftIso, whiskerRightIso, Iso.symm_hom] at e
  rw [← cancel_mono (braiding a b ◁ (tensorId b a).hom), e]
  simp [whiskerLeftIso, whiskerRightIso]

end SymmetricMonoidalBicategoryData

end Canon
