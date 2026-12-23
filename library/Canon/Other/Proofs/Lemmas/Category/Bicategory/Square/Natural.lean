import Canon.Other.Proofs.Lemmas.Category.TensorSquare

/-!
# Naturality of squares in 2-cells between two parallel sides

Two squares on the same pair of sides `u`, `v` commute with 2-cells between their other sides when
the two pastings of the squares with the 2-cells agree. This is stable under composition of the
2-cells, pasting, composition and tensor products of squares and changes of `u` and `v` along
compatible invertible 2-cells. When whiskering with a side is faithful, a factor of a pasting can
be cancelled; this is so for a 1-morphism with an inverse up to invertible 2-cells.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] {a a' a'' b b' b'' c c' d d' : B}

/-- Whiskering on the left by a 1-morphism with a left inverse is injective on 2-cells. -/
theorem whiskerLeft_injective_of_iso {f : a ⟶ b} {g : b ⟶ a} (i : g ≫ f ≅ 𝟙 b) {h k : b ⟶ c}
    {x y : h ⟶ k} (e : f ◁ x = f ◁ y) : x = y := by
  have key : ∀ z : h ⟶ k, z = (λ_ h).inv ≫ i.inv ▷ h ≫ (α_ g f h).hom ≫ g ◁ f ◁ z ≫
      (α_ g f k).inv ≫ i.hom ▷ k ≫ (λ_ k).hom := fun z => by
    rw [← comp_whiskerLeft_assoc g f z, ← whisker_exchange_assoc]
    simp
  rw [key x, key y, e]

/-- Whiskering on the left by a 1-morphism with an inverse up to invertible 2-cells is surjective
on 2-cells. -/
theorem WeakInverse.exists_whiskerLeft_eq {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g)
    {h k : b ⟶ c} (y : f ≫ h ⟶ f ≫ k) : ∃ x : h ⟶ k, f ◁ x = y := by
  refine ⟨(λ_ h).inv ≫ i.counit.inv ▷ h ≫ (α_ g f h).hom ≫ g ◁ y ≫ (α_ g f k).inv ≫
    i.counit.hom ▷ k ≫ (λ_ k).hom, whiskerLeft_injective_of_iso i.unit.symm ?_⟩
  have key : ∀ z : h ⟶ k, g ◁ f ◁ z = (α_ g f h).inv ≫ i.counit.hom ▷ h ≫ (λ_ h).hom ≫ z ≫
      (λ_ k).inv ≫ i.counit.inv ▷ k ≫ (α_ g f k).hom := fun z => by
    rw [← cancel_epi (α_ g f h).hom, ← cancel_mono (α_ g f k).inv, Category.assoc,
      ← comp_whiskerLeft, ← id_whiskerLeft_assoc z, ← whisker_exchange_assoc]
    simp
  rw [key]
  simp

namespace BicatSquare

variable {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ f₂ : a ⟶ a'} {g g₁ g₂ : b ⟶ b'}

/-- Two squares on the sides `u` and `v` are natural along 2-cells `p` and `q` between their other
sides when the two pastings agree. -/
def IsNatural (s : BicatSquare u v f g) (t : BicatSquare u v f₁ g₁) (p : f ⟶ f₁) (q : g ⟶ g₁) :
    Prop :=
  p ▷ v ≫ t.hom = s.hom ≫ u ◁ q

/-- A square is natural along identities. -/
theorem isNatural_refl (s : BicatSquare u v f g) : IsNatural s s (𝟙 f) (𝟙 g) := by
  simp [IsNatural]

/-- Naturality composes. -/
theorem IsNatural.trans {s : BicatSquare u v f g} {t : BicatSquare u v f₁ g₁}
    {r : BicatSquare u v f₂ g₂} {p : f ⟶ f₁} {q : g ⟶ g₁} {p' : f₁ ⟶ f₂} {q' : g₁ ⟶ g₂}
    (h : IsNatural s t p q) (h' : IsNatural t r p' q') :
    IsNatural s r (p ≫ p') (q ≫ q') := by
  simp only [IsNatural] at h h' ⊢
  simp [h', reassoc_of% h]

/-- Naturality along invertible 2-cells gives naturality along their inverses. -/
theorem IsNatural.inv_cells {s : BicatSquare u v f g} {t : BicatSquare u v f₁ g₁} {p : f ≅ f₁}
    {q : g ≅ g₁} (h : IsNatural s t p.hom q.hom) : IsNatural t s p.inv q.inv := by
  simp only [IsNatural] at h ⊢
  rw [← cancel_epi (p.hom ▷ v), hom_inv_whiskerRight_assoc, reassoc_of% h, whiskerLeft_hom_inv,
    Category.comp_id]

/-- Compatibility is naturality of the transposed squares along invertible 2-cells. -/
theorem IsCompatible.isNatural_symm {u' : a ⟶ b} {v' : a' ⟶ b'} {s : BicatSquare u v f g}
    {t : BicatSquare u' v' f g} {p : u ≅ u'} {q : v ≅ v'} (h : IsCompatible s t p q) :
    IsNatural (u := f) (v := g) s.symm t.symm p.hom q.hom := by
  simp only [IsNatural, IsCompatible] at h ⊢
  simp only [Iso.symm_hom]
  rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- Naturality of transposed squares is compatibility. -/
theorem isNatural_symm_iff {u' : a ⟶ b} {v' : a' ⟶ b'} {s : BicatSquare u v f g}
    {t : BicatSquare u' v' f g} {p : u ⟶ u'} {q : v ⟶ v'} :
    IsNatural (u := f) (v := g) s.symm t.symm p q ↔ f ◁ q ≫ t.hom = s.hom ≫ p ▷ g := by
  simp only [IsNatural, Iso.symm_hom]
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, eq_comm]

/-- Naturality is carried along changes of the sides `u` and `v` compatible with both squares. -/
theorem IsNatural.congr {u' : a ⟶ b} {v' : a' ⟶ b'} {s : BicatSquare u v f g}
    {s' : BicatSquare u' v' f g} {t : BicatSquare u v f₁ g₁} {t' : BicatSquare u' v' f₁ g₁}
    {P : u ≅ u'} {Q : v ≅ v'} {p : f ⟶ f₁} {q : g ⟶ g₁} (hs : IsCompatible s s' P Q)
    (ht : IsCompatible t t' P Q) (h : IsNatural s t p q) : IsNatural s' t' p q := by
  simp only [IsNatural, IsCompatible] at hs ht h ⊢
  rw [← cancel_epi (f ◁ Q.hom), whisker_exchange_assoc, ht, reassoc_of% h, reassoc_of% hs,
    whisker_exchange]

/-- Naturality is carried along changes of the sides `f` and `g` commuting with the 2-cells. -/
theorem IsNatural.changeSides {f' f₁' : a ⟶ a'} {g' g₁' : b ⟶ b'} {s : BicatSquare u v f g}
    {t : BicatSquare u v f₁ g₁} {p : f ⟶ f₁} {q : g ⟶ g₁} {A : f ≅ f'} {A₁ : f₁ ≅ f₁'}
    {B : g ≅ g'} {B₁ : g₁ ≅ g₁'} {p' : f' ⟶ f₁'} {q' : g' ⟶ g₁'} (h : IsNatural s t p q)
    (hp : A.hom ≫ p' = p ≫ A₁.hom) (hq : B.hom ≫ q' = q ≫ B₁.hom) :
    IsNatural (BicatSquare.changeSides A B s) (BicatSquare.changeSides A₁ B₁ t) p' q' := by
  simp only [IsNatural] at h ⊢
  rw [show p' = A.inv ≫ p ≫ A₁.hom by rw [← hp, Iso.inv_hom_id_assoc]]
  simp [reassoc_of% h, ← whiskerLeft_comp, ← hq]

/-- A square is natural to the square with its sides changed. -/
theorem isNatural_changeSides (s : BicatSquare u v f g) (p : f ≅ f₁) (q : g ≅ g₁) :
    IsNatural s (BicatSquare.changeSides p q s) p.hom q.hom := by
  simp [IsNatural]

/-- The two bracketings of a composite of three squares are natural along the associators. -/
theorem isNatural_comp_assoc {w : a'' ⟶ b''} {z : c ⟶ d} {f' : a' ⟶ a''} {g' : b' ⟶ b''}
    {h : a'' ⟶ c} {k : b'' ⟶ d} (s : BicatSquare u v f g) (t : BicatSquare v w f' g')
    (r : BicatSquare w z h k) :
    IsNatural (BicatSquare.comp (BicatSquare.comp s t) r)
      (BicatSquare.comp s (BicatSquare.comp t r)) (α_ f f' h).hom (α_ g g' k).hom := by
  simp only [IsNatural]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- A square with identity sides in front of a composite is omitted. -/
theorem isNatural_idSides_comp (s : BicatSquare u v f g) :
    IsNatural (BicatSquare.comp (idSides u) s) s (λ_ f).hom (λ_ g).hom := by
  simp only [IsNatural]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- A square with identity sides at the end of a composite is omitted. -/
theorem isNatural_comp_idSides (s : BicatSquare u v f g) :
    IsNatural (BicatSquare.comp s (idSides v)) s (ρ_ f).hom (ρ_ g).hom := by
  simp only [IsNatural]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- Identity squares are natural. -/
theorem isNatural_id {f f₁ : a ⟶ a'} (p : f ⟶ f₁) : IsNatural (id f) (id f₁) p p := by
  simp [IsNatural]

/-- Pasting respects naturality. -/
theorem IsNatural.paste {u' : b ⟶ c} {v' : b' ⟶ c'} {h h₁ : c ⟶ c'}
    {s : BicatSquare u v f g} {s₁ : BicatSquare u v f₁ g₁} {t : BicatSquare u' v' g h}
    {t₁ : BicatSquare u' v' g₁ h₁} {p : f ⟶ f₁} {q : g ⟶ g₁} {r : h ⟶ h₁}
    (hs : IsNatural s s₁ p q) (ht : IsNatural t t₁ q r) :
    IsNatural (BicatSquare.paste s t) (BicatSquare.paste s₁ t₁) p r := by
  simp only [IsNatural] at hs ht ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (p ▷ v ≫ s₁.hom) ▷ v' ⊗≫ u ◁ t₁.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ s.hom ▷ v' ⊗≫ u ◁ (q ▷ v' ≫ t₁.hom) ⊗≫ 𝟙 _ := by rw [hs]; bicategory
    _ = _ := by rw [ht]; bicategory

/-- The first factor of a pasting cancels from naturality. -/
theorem IsNatural.of_paste_left {u' : b ⟶ c} {v' : b' ⟶ c'} {h h₁ : c ⟶ c'}
    {s : BicatSquare u v f g} {s₁ : BicatSquare u v f₁ g₁} {t : BicatSquare u' v' g h}
    {t₁ : BicatSquare u' v' g₁ h₁} {p : f ⟶ f₁} {q : g ⟶ g₁} {r : h ⟶ h₁} {u₀ : b ⟶ a}
    (i : u₀ ≫ u ≅ 𝟙 b) (hs : IsNatural s s₁ p q)
    (hp : IsNatural (BicatSquare.paste s t) (BicatSquare.paste s₁ t₁) p r) :
    IsNatural t t₁ q r := by
  simp only [IsNatural] at hs hp ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at hp
  refine whiskerLeft_injective_of_iso i ?_
  rw [← cancel_epi ((α_ f v v').inv ≫ s.hom ▷ v' ≫ (α_ u g v').hom),
    ← cancel_mono (α_ u u' h₁).inv]
  calc
    _ = 𝟙 _ ⊗≫ (s.hom ≫ u ◁ q) ▷ v' ⊗≫ u ◁ t₁.hom ⊗≫ 𝟙 _ := by bicategory
    _ = p ▷ (v ≫ v') ≫ (α_ f₁ v v').inv ≫ s₁.hom ▷ v' ≫ (α_ u g₁ v').hom ≫ u ◁ t₁.hom ≫
          (α_ u u' h₁).inv := by rw [← hs]; bicategory
    _ = _ := by rw [hp]; bicategory

/-- Composition respects naturality. -/
theorem IsNatural.comp {w : a'' ⟶ b''} {f' f₁' : a' ⟶ a''} {g' g₁' : b' ⟶ b''}
    {s : BicatSquare u v f g} {s₁ : BicatSquare u v f₁ g₁} {t : BicatSquare v w f' g'}
    {t₁ : BicatSquare v w f₁' g₁'} {p : f ⟶ f₁} {q : g ⟶ g₁} {p' : f' ⟶ f₁'} {q' : g' ⟶ g₁'}
    (hs : IsNatural s s₁ p q) (ht : IsNatural t t₁ p' q') :
    IsNatural (BicatSquare.comp s t) (BicatSquare.comp s₁ t₁) (p ▷ f' ≫ f₁ ◁ p')
      (q ▷ g' ≫ g₁ ◁ q') := by
  simp only [IsNatural] at hs ht ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ p ▷ (f' ≫ w) ⊗≫ f₁ ◁ (p' ▷ w ≫ t₁.hom) ⊗≫ s₁.hom ▷ g₁' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (p ▷ (f' ≫ w) ≫ f₁ ◁ t.hom) ⊗≫ ((f₁ ≫ v) ◁ q' ≫ s₁.hom ▷ g₁') ⊗≫ 𝟙 _ := by
      rw [ht]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ t.hom ⊗≫ (p ▷ v ≫ s₁.hom) ▷ g' ⊗≫ u ◁ g₁ ◁ q' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange (f := f₁ ≫ v)]; bicategory
    _ = _ := by rw [hs]; bicategory

/-- The first factor of a composition cancels from naturality along 2-cells whiskered by it. -/
theorem IsNatural.of_comp_left {w : a'' ⟶ b''} {f' f₁' : a' ⟶ a''} {g' g₁' : b' ⟶ b''}
    {s : BicatSquare u v f g} {t : BicatSquare v w f' g'} {t₁ : BicatSquare v w f₁' g₁'}
    {p' : f' ⟶ f₁'} {q' : g' ⟶ g₁'} {f₀ : a' ⟶ a} (i : f₀ ≫ f ≅ 𝟙 a')
    (h : IsNatural (BicatSquare.comp s t) (BicatSquare.comp s t₁) (f ◁ p') (g ◁ q')) :
    IsNatural t t₁ p' q' := by
  simp only [IsNatural] at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h
  refine whiskerLeft_injective_of_iso i ?_
  rw [← cancel_epi (α_ f f' w).hom,
    ← cancel_mono ((α_ f v g₁').inv ≫ s.hom ▷ g₁' ≫ (α_ u g g₁').hom)]
  calc
    _ = (f ◁ p') ▷ w ≫ (α_ f f₁' w).hom ≫ f ◁ t₁.hom ≫ (α_ f v g₁').inv ≫ s.hom ▷ g₁' ≫
          (α_ u g g₁').hom := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ t.hom ⊗≫ (s.hom ▷ g' ≫ (u ≫ g) ◁ q') ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

section

variable [SymmetricMonoidalBicategoryData B]

open SymmetricMonoidalBicategoryData

/-- The tensor product of squares transposed. -/
theorem tensor_symm {u' : c ⟶ d} {v' : c' ⟶ d'} {f' : c ⟶ c'} {g' : d ⟶ d'}
    (s : BicatSquare u v f g) (t : BicatSquare u' v' f' g') :
    (BicatSquare.tensor s t).symm =
      BicatSquare.tensor (u := f) (v := g) (f := u) (g := v) (u' := f') (v' := g') s.symm
        t.symm := by
  ext; simp

/-- The tensor product of squares respects naturality. -/
theorem IsNatural.tensor {u' : c ⟶ d} {v' : c' ⟶ d'} {f' f₁' : c ⟶ c'} {g' g₁' : d ⟶ d'}
    {s : BicatSquare u v f g} {s₁ : BicatSquare u v f₁ g₁} {t : BicatSquare u' v' f' g'}
    {t₁ : BicatSquare u' v' f₁' g₁'} {p : f ⟶ f₁} {q : g ⟶ g₁} {p' : f' ⟶ f₁'} {q' : g' ⟶ g₁'}
    (hs : IsNatural s s₁ p q) (ht : IsNatural t t₁ p' q') :
    IsNatural (BicatSquare.tensor s t) (BicatSquare.tensor s₁ t₁) (tensorHom₂ p p')
      (tensorHom₂ q q') := by
  simp only [IsNatural] at hs ht ⊢
  let T := SymmetricMonoidalBicategoryData.tensor (B := B)
  have hr := T.map₂_whisker_right (f := (f ×ₘ f' : (a, c) ⟶ (a', c'))) (g := f₁ ×ₘ f₁') (p, p')
    (v ×ₘ v' : (a', c') ⟶ (b', d'))
  have hl := T.map₂_whisker_left (u ×ₘ u' : (a, c) ⟶ (b, d))
    (g := (g ×ₘ g' : (b, d) ⟶ (b', d'))) (h := g₁ ×ₘ g₁') (q, q')
  have e := congrArg T.map₂
    (show ((p, p') : (f ×ₘ f' : (a, c) ⟶ (a', c')) ⟶ f₁ ×ₘ f₁') ▷
          (v ×ₘ v' : (a', c') ⟶ (b', d')) ≫ (Iso.prod s₁ t₁).hom =
        (Iso.prod s t).hom ≫
          (u ×ₘ u' : (a, c) ⟶ (b, d)) ◁ ((q, q') : (g ×ₘ g') ⟶ g₁ ×ₘ g₁') from Prod.ext hs ht)
  erw [T.map₂_comp, T.map₂_comp, hr, hl] at e
  change T.map₂ (p, p') ▷ T.map (v ×ₘ v') ≫ (T.mapComp (f₁ ×ₘ f₁') (v ×ₘ v')).inv ≫
      T.map₂ (Iso.prod s₁ t₁).hom ≫ (T.mapComp (u ×ₘ u') (g₁ ×ₘ g₁')).hom =
    ((T.mapComp (f ×ₘ f') (v ×ₘ v')).inv ≫ T.map₂ (Iso.prod s t).hom ≫
      (T.mapComp (u ×ₘ u') (g ×ₘ g')).hom) ≫ T.map (u ×ₘ u') ◁ T.map₂ (q, q')
  rw [← cancel_epi (T.mapComp (f ×ₘ f') (v ×ₘ v')).hom,
    ← cancel_mono (T.mapComp (u ×ₘ u') (g₁ ×ₘ g₁')).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at e ⊢
  exact e

end

end BicatSquare

end Canon
