import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Calculus of squares in a bicategory

Pasting along the two directions commutes, both respect changes of the sides by invertible 2-cells
and compatibility with 2-cells between the other two sides, and a pseudofunctor respects all of
these.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon.BicatSquare

open CategoryTheory Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

attribute [local simp] whiskerLeftIso whiskerRightIso Iso.trans_hom

/-- A square with its two sides `f`, `g` changed along invertible 2-cells. -/
abbrev changeSides {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}
    (p : f ≅ f₁) (q : g ≅ g₁) (s : BicatSquare u v f g) : BicatSquare u v f₁ g₁ :=
  whiskerRightIso p.symm v ≪≫ s ≪≫ whiskerLeftIso u q

/-- The square on a 1-morphism with identities as its sides. -/
abbrev idSides {a b : B} (u : a ⟶ b) : BicatSquare u u (𝟙 a) (𝟙 b) :=
  λ_ u ≪≫ (ρ_ u).symm

variable {a a' a'' b b' b'' c c' c'' : B}

/-- Changing the sides along identities does nothing. -/
theorem changeSides_refl {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) : changeSides (Iso.refl f) (Iso.refl g) s = s := by
  ext; simp

/-- Changing the sides twice is changing them once. -/
theorem changeSides_changeSides {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ f₂ : a ⟶ a'} {g g₁ g₂ : b ⟶ b'}
    (p : f ≅ f₁) (p' : f₁ ≅ f₂) (q : g ≅ g₁) (q' : g₁ ≅ g₂) (s : BicatSquare u v f g) :
    changeSides p' q' (changeSides p q s) = changeSides (p ≪≫ p') (q ≪≫ q') s := by
  ext; simp

/-- Pasting respects a change of the sides. -/
theorem paste_changeSides {u : a ⟶ b} {v : a' ⟶ b'} {u' : b ⟶ c} {v' : b' ⟶ c'}
    {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {h h₁ : c ⟶ c'} (p : f ≅ f₁) (q : g ≅ g₁) (r : h ≅ h₁)
    (s : BicatSquare u v f g) (t : BicatSquare u' v' g h) :
    paste (changeSides p q s) (changeSides q r t) = changeSides p r (paste s t) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ p.inv ▷ (v ≫ v') ⊗≫ s.hom ▷ v' ⊗≫ u ◁ (q.hom ≫ q.inv) ▷ v' ⊗≫ u ◁ t.hom ⊗≫
          (u ≫ u') ◁ r.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The two compositions of four squares agree. -/
theorem comp_paste {u : a ⟶ b} {u' : b ⟶ c} {v : a' ⟶ b'} {v' : b' ⟶ c'} {w : a'' ⟶ b''}
    {w' : b'' ⟶ c''} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {f' : a' ⟶ a''} {g' : b' ⟶ b''}
    {h' : c' ⟶ c''} (s : BicatSquare u v f g) (t : BicatSquare u' v' g h)
    (s' : BicatSquare v w f' g') (t' : BicatSquare v' w' g' h') :
    paste (comp s s') (comp t t') = comp (paste s t) (paste s' t') := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ s'.hom ▷ w' ⊗≫ (s.hom ▷ (g' ≫ w') ≫ (u ≫ g) ◁ t'.hom) ⊗≫
          u ◁ t.hom ▷ h' ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A composite respects changes of the sides of its first factor. -/
theorem comp_changeSides_left {u : a ⟶ b} {v : a' ⟶ b'} {w : a'' ⟶ b''} {f f₁ : a ⟶ a'}
    {g g₁ : b ⟶ b'} {f' : a' ⟶ a''} {g' : b' ⟶ b''} (p : f ≅ f₁) (q : g ≅ g₁)
    (s : BicatSquare u v f g) (t : BicatSquare v w f' g') :
    comp (changeSides p q s) t =
      changeSides (whiskerRightIso p f') (whiskerRightIso q g') (comp s t) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (f₁ ◁ t.hom ≫ p.inv ▷ (v ≫ g')) ⊗≫ s.hom ▷ g' ⊗≫ u ◁ q.hom ▷ g' ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A composite respects changes of the sides of its second factor. -/
theorem comp_changeSides_right {u : a ⟶ b} {v : a' ⟶ b'} {w : a'' ⟶ b''} {f : a ⟶ a'}
    {g : b ⟶ b'} {f' f₁' : a' ⟶ a''} {g' g₁' : b' ⟶ b''} (p : f' ≅ f₁') (q : g' ≅ g₁')
    (s : BicatSquare u v f g) (t : BicatSquare v w f' g') :
    comp s (changeSides p q t) =
      changeSides (whiskerLeftIso f p) (whiskerLeftIso g q) (comp s t) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ p.inv ▷ w ⊗≫ f ◁ t.hom ⊗≫ ((f ≫ v) ◁ q.hom ≫ s.hom ▷ g₁') ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The identity square of a composite. -/
theorem id_comp (f : a ⟶ a') (f' : a' ⟶ a'') : comp (id f) (id f') = id (f ≫ f') := by
  ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- The identity square of an identity. -/
theorem id_id (a : B) : id (𝟙 a) = idSides (𝟙 a) := by
  ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- A pasting of squares with identity sides has identity sides. -/
theorem paste_idSides (u : a ⟶ b) (u' : b ⟶ c) :
    paste (idSides u) (idSides u') = idSides (u ≫ u') := by
  ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- Pasting turned over is composition. -/
theorem paste_symm {u : a ⟶ b} {v : a' ⟶ b'} {u' : b ⟶ c} {v' : b' ⟶ c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (s : BicatSquare u v f g)
    (t : BicatSquare u' v' g h) : (paste s t).symm = comp s.symm t.symm := by
  ext; simp

/-! ### Compatibility -/

/-- Compatibility is transitive. -/
theorem IsCompatible.trans {u u' u'' : a ⟶ b} {v v' v'' : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {s : BicatSquare u v f g} {s' : BicatSquare u' v' f g} {s'' : BicatSquare u'' v'' f g}
    {p : u ≅ u'} {q : v ≅ v'} {p' : u' ≅ u''} {q' : v' ≅ v''} (h : IsCompatible s s' p q)
    (h' : IsCompatible s' s'' p' q') : IsCompatible s s'' (p ≪≫ p') (q ≪≫ q') := by
  simp only [IsCompatible] at h h' ⊢
  simp [h', reassoc_of% h]

/-- Compatibility is symmetric. -/
theorem IsCompatible.symm {u u' : a ⟶ b} {v v' : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {s : BicatSquare u v f g} {s' : BicatSquare u' v' f g} {p : u ≅ u'} {q : v ≅ v'}
    (h : IsCompatible s s' p q) : IsCompatible s' s p.symm q.symm := by
  simp only [IsCompatible] at h ⊢
  simp only [Iso.symm_hom]
  rw [← cancel_epi (f ◁ q.hom), whiskerLeft_hom_inv_assoc, reassoc_of% h]
  simp

/-- Pasting respects compatibility. -/
theorem IsCompatible.paste {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'} {u' u₁' : b ⟶ c}
    {v' v₁' : b' ⟶ c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {s : BicatSquare u v f g}
    {s₁ : BicatSquare u₁ v₁ f g} {t : BicatSquare u' v' g h} {t₁ : BicatSquare u₁' v₁' g h}
    {p : u ≅ u₁} {q : v ≅ v₁} {p' : u' ≅ u₁'} {q' : v' ≅ v₁'} (hs : IsCompatible s s₁ p q)
    (ht : IsCompatible t t₁ p' q') :
    IsCompatible (BicatSquare.paste s t) (BicatSquare.paste s₁ t₁)
      (whiskerRightIso p u' ≪≫ whiskerLeftIso u₁ p')
      (whiskerRightIso q v' ≪≫ whiskerLeftIso v₁ q') := by
  simp only [IsCompatible] at hs ht ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ q.hom ▷ v' ⊗≫ ((f ≫ v₁) ◁ q'.hom ≫ s₁.hom ▷ v₁') ⊗≫ u₁ ◁ t₁.hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (f ◁ q.hom ≫ s₁.hom) ▷ v' ⊗≫ u₁ ◁ (g ◁ q'.hom ≫ t₁.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ s.hom ▷ v' ⊗≫ (p.hom ▷ (g ≫ v') ≫ u₁ ◁ t.hom) ⊗≫ u₁ ◁ p'.hom ▷ h ⊗≫ 𝟙 _ := by
      rw [hs, ht]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Reassociating a pasting is compatible. -/
theorem isCompatible_paste_assoc {d d' : B} {u : a ⟶ b} {v : a' ⟶ b'} {u' : b ⟶ c}
    {v' : b' ⟶ c'} {u'' : c ⟶ d} {v'' : c' ⟶ d'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {k : d ⟶ d'} (s : BicatSquare u v f g) (t : BicatSquare u' v' g h)
    (r : BicatSquare u'' v'' h k) :
    IsCompatible (BicatSquare.paste (BicatSquare.paste s t) r)
      (BicatSquare.paste s (BicatSquare.paste t r)) (α_ u u' u'') (α_ v v' v'') := by
  simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- An identity square pasted on the left is compatible with doing nothing. -/
theorem isCompatible_id_paste {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) :
    IsCompatible (BicatSquare.paste (id f) s) s (λ_ u) (λ_ v) := by
  simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- An identity square pasted on the right is compatible with doing nothing. -/
theorem isCompatible_paste_id {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) :
    IsCompatible (BicatSquare.paste s (id g)) s (ρ_ u) (ρ_ v) := by
  simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- A square is compatible with itself along identities. -/
theorem isCompatible_refl {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) : IsCompatible s s (Iso.refl u) (Iso.refl v) := by
  simp [IsCompatible]

/-- Squares with identity sides are compatible along any 2-cell. -/
theorem isCompatible_idSides {u u' : a ⟶ b} (p : u ≅ u') :
    IsCompatible (idSides u) (idSides u') p p := by
  simp [IsCompatible]

/-- Composition respects compatibility. -/
theorem IsCompatible.comp {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'} {w w₁ : a'' ⟶ b''} {f : a ⟶ a'}
    {f' : a' ⟶ a''} {g : b ⟶ b'} {g' : b' ⟶ b''} {s : BicatSquare u v f g}
    {s₁ : BicatSquare u₁ v₁ f g} {t : BicatSquare v w f' g'} {t₁ : BicatSquare v₁ w₁ f' g'}
    {p : u ≅ u₁} {q : v ≅ v₁} {r : w ≅ w₁} (hs : IsCompatible s s₁ p q)
    (ht : IsCompatible t t₁ q r) :
    IsCompatible (BicatSquare.comp s t) (BicatSquare.comp s₁ t₁) p r := by
  simp only [IsCompatible] at hs ht ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (f' ◁ r.hom ≫ t₁.hom) ⊗≫ s₁.hom ▷ g' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ t.hom ⊗≫ (f ◁ q.hom ≫ s₁.hom) ▷ g' ⊗≫ 𝟙 _ := by rw [ht]; bicategory
    _ = _ := by rw [hs]; bicategory

/-- A change of the sides respects compatibility. -/
theorem IsCompatible.changeSides {u u' : a ⟶ b} {v v' : a' ⟶ b'} {f f₁ : a ⟶ a'}
    {g g₁ : b ⟶ b'} {s : BicatSquare u v f g} {t : BicatSquare u' v' f g} {p : u ≅ u'}
    {p' : v ≅ v'} (h : IsCompatible s t p p') (q : f ≅ f₁) (r : g ≅ g₁) :
    IsCompatible (BicatSquare.changeSides q r s) (BicatSquare.changeSides q r t) p p' := by
  simp only [IsCompatible] at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [whisker_exchange_assoc, reassoc_of% h, ← whisker_exchange]
  simp

/-! ### Images under a pseudofunctor -/

section

variable (F : B ⥤ᵖ C)

/-- The image of an inverse associator. -/
theorem map₂_associator_inv {p q r t : B} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ t) :
    F.map₂ (α_ f g h).inv = (F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom ≫
      (α_ (F.map f) (F.map g) (F.map h)).inv ≫ (F.mapComp f g).inv ▷ F.map h ≫
      (F.mapComp (f ≫ g) h).inv := by
  rw [← cancel_mono (F.map₂ (α_ f g h).hom), ← F.map₂_comp, Iso.inv_hom_id]
  simp

/-- The image of an inverse left unitor. -/
theorem map₂_leftUnitor_inv {p q : B} (f : p ⟶ q) :
    F.map₂ (λ_ f).inv =
      (λ_ (F.map f)).inv ≫ (F.mapId p).inv ▷ F.map f ≫ (F.mapComp (𝟙 p) f).inv := by
  rw [← cancel_mono (F.map₂ (λ_ f).hom), ← F.map₂_comp, Iso.inv_hom_id]
  simp

/-- The image of an inverse right unitor. -/
theorem map₂_rightUnitor_inv {p q : B} (f : p ⟶ q) :
    F.map₂ (ρ_ f).inv =
      (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId q).inv ≫ (F.mapComp f (𝟙 q)).inv := by
  rw [← cancel_mono (F.map₂ (ρ_ f).hom), ← F.map₂_comp, Iso.inv_hom_id]
  simp

/-- The 2-cell of the image of a square. -/
theorem mapPseudofunctor_hom {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) :
    (mapPseudofunctor F s).hom = (F.mapComp f v).inv ≫ F.map₂ s.hom ≫ (F.mapComp u g).hom :=
  rfl

/-- A pseudofunctor respects composition of squares. -/
theorem mapPseudofunctor_comp {u : a ⟶ b} {v : a' ⟶ b'} {w : a'' ⟶ b''} {f : a ⟶ a'}
    {f' : a' ⟶ a''} {g : b ⟶ b'} {g' : b' ⟶ b''} (s : BicatSquare u v f g)
    (t : BicatSquare v w f' g') :
    mapPseudofunctor F (comp s t) = changeSides (F.mapComp f f').symm (F.mapComp g g').symm
      (comp (mapPseudofunctor F s) (mapPseudofunctor F t)) := by
  ext
  rw [mapPseudofunctor_hom]
  simp [map₂_associator_inv]

/-- A pseudofunctor respects changes of the sides. -/
theorem mapPseudofunctor_changeSides {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'}
    {g g₁ : b ⟶ b'} (p : f ≅ f₁) (q : g ≅ g₁) (s : BicatSquare u v f g) :
    mapPseudofunctor F (changeSides p q s) =
      changeSides (F.map₂Iso p) (F.map₂Iso q) (mapPseudofunctor F s) := by
  ext
  rw [mapPseudofunctor_hom]
  simp

/-- The image of a square with identity sides. -/
theorem mapPseudofunctor_idSides (u : a ⟶ b) :
    mapPseudofunctor F (idSides u) =
      changeSides (F.mapId a).symm (F.mapId b).symm (idSides (F.map u)) := by
  ext
  rw [mapPseudofunctor_hom]
  simp [map₂_rightUnitor_inv]

/-- The image of an identity square is compatible with an identity square. -/
theorem isCompatible_mapPseudofunctor_id (f : a ⟶ a') :
    IsCompatible (mapPseudofunctor F (id f)) (id (F.map f)) (F.mapId a) (F.mapId a') := by
  simp only [IsCompatible, mapPseudofunctor_hom]
  simp [map₂_leftUnitor_inv]

/-- A pseudofunctor respects pasting up to its comparison 2-cells. -/
theorem isCompatible_mapPseudofunctor_paste {u : a ⟶ b} {v : a' ⟶ b'} {u' : b ⟶ c}
    {v' : b' ⟶ c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (s : BicatSquare u v f g)
    (t : BicatSquare u' v' g h) :
    IsCompatible (mapPseudofunctor F (BicatSquare.paste s t))
      (BicatSquare.paste (mapPseudofunctor F s) (mapPseudofunctor F t))
      (F.mapComp u u') (F.mapComp v v') := by
  simp only [IsCompatible, mapPseudofunctor_hom]
  simp [map₂_associator_inv]

/-- A pseudofunctor respects compatibility. -/
theorem IsCompatible.mapPseudofunctor {u u' : a ⟶ b} {v v' : a' ⟶ b'} {f : a ⟶ a'}
    {g : b ⟶ b'} {s : BicatSquare u v f g} {t : BicatSquare u' v' f g} {p : u ≅ u'}
    {p' : v ≅ v'} (h : IsCompatible s t p p') :
    IsCompatible (BicatSquare.mapPseudofunctor F s) (BicatSquare.mapPseudofunctor F t)
      (F.map₂Iso p) (F.map₂Iso p') := by
  simp only [IsCompatible, mapPseudofunctor_hom] at h ⊢
  have h' := congrArg F.map₂ h
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Category.assoc] at h'
  rw [← cancel_epi (F.mapComp f v).hom, ← cancel_mono (F.mapComp u' g).inv]
  simpa using h'

end

end Canon.BicatSquare
