import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport

/-!
# Turning cubes of squares

A cube of squares may be read along each of its three directions. So compatibility of two pastings
along two faces, or naturality of two composites along two faces, gives naturality of the
composites in another direction. A square with an inverse on one side turns into a square on the
inverses which cancels it.
-/

universe w v u

namespace Canon.BicatSquare

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A cube given by compatible pastings, read along another direction. -/
theorem IsCompatible.rotate {a a' b b' c c' d d' : B} {f : a ⟶ b} {f' : a' ⟶ b'} {v : b ⟶ c}
    {v' : b' ⟶ c'} {u : a ⟶ d} {u' : a' ⟶ d'} {g : d ⟶ c} {g' : d' ⟶ c'} {h₁ : a ⟶ a'}
    {h₂ : b ⟶ b'} {h₃ : c ⟶ c'} {h₄ : d ⟶ d'} {s : BicatSquare u v f g}
    {s' : BicatSquare u' v' f' g'} {pf : BicatSquare f f' h₁ h₂} {pv : BicatSquare v v' h₂ h₃}
    {pu : BicatSquare u u' h₁ h₄} {pg : BicatSquare g g' h₄ h₃}
    (h : IsCompatible (BicatSquare.paste pf pv) (BicatSquare.paste pu pg) s s') :
    IsNatural (BicatSquare.comp s pv) (BicatSquare.comp pu s') pf.inv pg.inv := by
  simp only [IsNatural, IsCompatible] at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ pf.inv ▷ v' ⊗≫ (h₁ ◁ s'.hom ≫ ((α_ h₁ u' g').inv ≫ pu.hom ▷ g' ≫ (α_ u h₄ g').hom ≫
          u ◁ pg.hom ≫ (α_ u g h₃).inv)) ⊗≫ u ◁ pg.inv ⊗≫ 𝟙 _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ pf.inv ▷ v' ⊗≫ h₁ ◁ s'.hom ⊗≫ pu.hom ▷ g' ⊗≫ u ◁ (pg.hom ≫ pg.inv) ⊗≫
              𝟙 _ := by bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (pf.inv ≫ pf.hom) ▷ v' ⊗≫ f ◁ pv.hom ⊗≫ s.hom ▷ h₃ ⊗≫ u ◁ pg.inv ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A cube given by natural composites, read along another direction. -/
theorem IsNatural.rotate {a a' a₁ a'' b b' b₁ b'' : B} {u : a ⟶ b} {v : a' ⟶ b'}
    {w : a'' ⟶ b''} {x : a₁ ⟶ b₁} {f : a ⟶ a'} {g : b ⟶ b'} {f' : a' ⟶ a''} {g' : b' ⟶ b''}
    {f₁ : a ⟶ a₁} {g₁ : b ⟶ b₁} {f₁' : a₁ ⟶ a''} {g₁' : b₁ ⟶ b''} {s : BicatSquare u v f g}
    {t : BicatSquare v w f' g'} {s₁ : BicatSquare u x f₁ g₁} {t₁ : BicatSquare x w f₁' g₁'}
    {p : BicatSquare f₁ f' f f₁'} {q : BicatSquare g₁ g' g g₁'}
    (h : IsNatural (BicatSquare.comp s t) (BicatSquare.comp s₁ t₁) p.hom q.hom) :
    IsNatural (BicatSquare.comp (u := f₁) (v := g₁) (f := u) (g := x) s₁.symm q)
      (BicatSquare.comp p (Iso.symm t : BicatSquare f' g' v w)) s.inv t₁.inv := by
  simp only [IsNatural] at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ s.inv ▷ g' ⊗≫ f ◁ t.inv ⊗≫ (p.hom ▷ w ≫ ((α_ f₁ f₁' w).hom ≫ f₁ ◁ t₁.hom ≫
          (α_ f₁ x g₁').inv ≫ s₁.hom ▷ g₁' ≫ (α_ u g₁ g₁').hom)) ⊗≫ s₁.inv ▷ g₁' ⊗≫
          f₁ ◁ t₁.inv ⊗≫ 𝟙 _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ s.inv ▷ g' ⊗≫ f ◁ t.inv ⊗≫ p.hom ▷ w ⊗≫ f₁ ◁ t₁.hom ⊗≫
              (s₁.hom ≫ s₁.inv) ▷ g₁' ⊗≫ f₁ ◁ t₁.inv ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ s.inv ▷ g' ⊗≫ f ◁ t.inv ⊗≫ p.hom ▷ w ⊗≫ f₁ ◁ (t₁.hom ≫ t₁.inv) ⊗≫
              𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ s.inv ▷ g' ⊗≫ f ◁ (t.inv ≫ t.hom) ⊗≫ s.hom ▷ g' ⊗≫ u ◁ q.hom ⊗≫
          s₁.inv ▷ g₁' ⊗≫ f₁ ◁ t₁.inv ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (s.inv ≫ s.hom) ▷ g' ⊗≫ u ◁ q.hom ⊗≫ s₁.inv ▷ g₁' ⊗≫
          f₁ ◁ t₁.inv ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}

/-- The square on inverses of the two sides `u` and `v` of a square. -/
def invertSides {u' : b ⟶ a} {v' : b' ⟶ a'} (s : BicatSquare u v f g) (i : WeakInverse u u')
    (j : WeakInverse v v') : BicatSquare u' v' g f :=
  i.whiskerLeftPreimage ((α_ u g v').symm ≪≫ whiskerRightIso s.symm v' ≪≫ α_ f v v' ≪≫
    whiskerLeftIso f j.unit.symm ≪≫ ρ_ f ≪≫ (λ_ f).symm ≪≫ whiskerRightIso i.unit f ≪≫
    α_ u u' f)

/-- A square pasted with the square on inverses is compatible with an identity square. -/
theorem isCompatible_paste_invertSides {u' : b ⟶ a} {v' : b' ⟶ a'} (s : BicatSquare u v f g)
    (i : WeakInverse u u') (j : WeakInverse v v') :
    IsCompatible (BicatSquare.paste s (invertSides s i j)) (id f) i.unit.symm j.unit.symm := by
  simp [IsCompatible, invertSides, WeakInverse.whiskerLeft_whiskerLeftPreimage]

end Canon.BicatSquare
