import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport

/-!
# Naturality of transported 2-cells

When two squares and a 2-cell between their sides are compatible with connecting squares, so is
every 2-cell along which the squares are natural: the connecting square on the invertible side
cancels.
-/

universe w v u

namespace Canon.BicatSquare

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Compatibility behind a square. -/
theorem IsCompatible.pasteLeft {a a' b b' c c' : B} {u : a ⟶ b} {v : a' ⟶ b'} {u' u₁' : b ⟶ c}
    {v' v₁' : b' ⟶ c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (s : BicatSquare u v f g)
    {t : BicatSquare u' v' g h} {t₁ : BicatSquare u₁' v₁' g h} {p : u' ≅ u₁'} {q : v' ≅ v₁'}
    (ht : IsCompatible t t₁ p q) :
    IsCompatible (BicatSquare.paste s t) (BicatSquare.paste s t₁) (whiskerLeftIso u p)
      (whiskerLeftIso v q) := by
  convert (isCompatible_refl s).paste ht using 1 <;> ext <;> simp

/-- Compatibility in front of a square. -/
theorem IsCompatible.pasteRight {a a' b b' c c' : B} {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'}
    {u' : b ⟶ c} {v' : b' ⟶ c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {s : BicatSquare u v f g} {s₁ : BicatSquare u₁ v₁ f g} {p : u ≅ u₁} {q : v ≅ v₁}
    (hs : IsCompatible s s₁ p q) (t : BicatSquare u' v' g h) :
    IsCompatible (BicatSquare.paste s t) (BicatSquare.paste s₁ t) (whiskerRightIso p u')
      (whiskerRightIso q v') := by
  convert hs.paste (isCompatible_refl t) using 1 <;> ext <;> simp

section Faces

variable {a a' a'' b b' b'' x x' x'' y y' y'' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'}
  {g : b ⟶ b'} {U : x ⟶ y} {V : x' ⟶ y'} {F : x ⟶ x'} {G : y ⟶ y'} {ha : a ⟶ x} {ha' : a' ⟶ x'}
  {hb : b ⟶ y} {hb' : b' ⟶ y'} {φ : BicatSquare f F ha ha'} {ν : BicatSquare v V ha' hb'}
  {μ : BicatSquare u U ha hb} {γ : BicatSquare g G hb hb'} {s : BicatSquare u v f g}
  {S : BicatSquare U V F G}

/-- Compatibility is carried along changes of two opposite faces. -/
theorem IsCompatible.changeFaces {f₁ : a ⟶ a'} {g₁ : b ⟶ b'} {F₁ : x ⟶ x'} {G₁ : y ⟶ y'}
    {φ₁ : BicatSquare f₁ F₁ ha ha'} {γ₁ : BicatSquare g₁ G₁ hb hb'} {p : f ≅ f₁} {P : F ≅ F₁}
    {q : g ≅ g₁} {Q : G ≅ G₁} (h : IsCompatible (BicatSquare.paste φ ν) (BicatSquare.paste μ γ) s S)
    (hp : IsCompatible φ φ₁ p P) (hq : IsCompatible γ γ₁ q Q) :
    IsCompatible (BicatSquare.paste φ₁ ν) (BicatSquare.paste μ γ₁)
      (BicatSquare.changeSides p q s) (BicatSquare.changeSides P Q S) :=
  ((hp.symm.pasteRight ν).trans (h.trans (hq.pasteLeft μ)) :)

/-- Two cubes with a common face compose. -/
theorem IsCompatible.compFaces {w : a'' ⟶ b''} {f' : a' ⟶ a''} {g' : b' ⟶ b''} {W : x'' ⟶ y''}
    {F' : x' ⟶ x''} {G' : y' ⟶ y''} {ha'' : a'' ⟶ x''} {hb'' : b'' ⟶ y''}
    {φ' : BicatSquare f' F' ha' ha''} {γ' : BicatSquare g' G' hb' hb''}
    {ω : BicatSquare w W ha'' hb''} {t : BicatSquare v w f' g'} {T : BicatSquare V W F' G'}
    (h : IsCompatible (BicatSquare.paste φ ν) (BicatSquare.paste μ γ) s S)
    (h' : IsCompatible (BicatSquare.paste φ' ω) (BicatSquare.paste ν γ') t T) :
    IsCompatible (BicatSquare.paste (BicatSquare.paste φ φ') ω)
      (BicatSquare.paste μ (BicatSquare.paste γ γ')) (BicatSquare.comp s t)
      (BicatSquare.comp S T) :=
  ((isCompatible_paste_assoc φ φ' ω).trans ((h'.pasteLeft φ).trans
    ((isCompatible_paste_assoc φ ν γ').symm.trans ((h.pasteRight γ').trans
      (isCompatible_paste_assoc μ γ γ')))) :)

/-- A cube gives one between the squares on inverses. -/
theorem IsCompatible.invertFaces {f' : a' ⟶ a} {g' : b' ⟶ b} {F' : x' ⟶ x} {G' : y' ⟶ y}
    {φ' : BicatSquare f' F' ha' ha} {γ' : BicatSquare g' G' hb' hb} {i : WeakInverse f f'}
    {I : WeakInverse F F'} {j : WeakInverse g g'} {J : WeakInverse G G'}
    (h : IsCompatible (BicatSquare.paste φ ν) (BicatSquare.paste μ γ) s S)
    (hi : IsCompatible (BicatSquare.paste φ' φ) (id ha') i.counit I.counit)
    (hj : IsCompatible (id hb) (BicatSquare.paste γ γ') j.unit J.unit) :
    IsCompatible (BicatSquare.paste φ' μ) (BicatSquare.paste ν γ') (invert s i j)
      (invert S I J) :=
  ((isCompatible_paste_id (BicatSquare.paste φ' μ)).symm.trans ((hj.pasteLeft _).trans
    ((isCompatible_paste_assoc (BicatSquare.paste φ' μ) γ γ').symm.trans
      (IsCompatible.pasteRight ((isCompatible_paste_assoc φ' μ γ).trans ((h.symm.pasteLeft φ').trans
        ((isCompatible_paste_assoc φ' φ ν).symm.trans ((hi.pasteRight ν).trans
          (isCompatible_id_paste ν))))) γ'))) :)

/-- Two cubes side by side paste. -/
theorem IsCompatible.pasteFaces {z z' X X' : B} {u' : b ⟶ z} {v' : b' ⟶ z'} {h : z ⟶ z'}
    {U' : y ⟶ X} {V' : y' ⟶ X'} {H : X ⟶ X'} {hz : z ⟶ X} {hz' : z' ⟶ X'}
    {t : BicatSquare u' v' g h} {T : BicatSquare U' V' G H} {ν' : BicatSquare v' V' hb' hz'}
    {μ' : BicatSquare u' U' hb hz} {η : BicatSquare h H hz hz'}
    (h₁ : IsCompatible (BicatSquare.paste φ ν) (BicatSquare.paste μ γ) s S)
    (h₂ : IsCompatible (BicatSquare.paste γ ν') (BicatSquare.paste μ' η) t T) :
    IsCompatible (BicatSquare.paste φ (BicatSquare.paste ν ν'))
      (BicatSquare.paste (BicatSquare.paste μ μ') η) (BicatSquare.paste s t)
      (BicatSquare.paste S T) :=
  ((isCompatible_paste_assoc φ ν ν').symm.trans ((h₁.pasteRight ν').trans
    ((isCompatible_paste_assoc μ γ ν').trans ((h₂.pasteLeft μ).trans
      (isCompatible_paste_assoc μ μ' η).symm))) :)

/-- A square commutes with identities. -/
theorem isCompatible_id_faces (φ : BicatSquare f F ha ha') :
    IsCompatible (BicatSquare.paste φ (id ha')) (BicatSquare.paste (id ha) φ) (id f) (id F) :=
  (isCompatible_paste_id φ).trans (isCompatible_id_paste φ).symm

end Faces

/-- A square on an invertible side cancels from compatibility along whiskered 2-cells. -/
theorem IsCompatible.of_paste_left {a b c x y z : B} {u : a ⟶ b} {U : x ⟶ y} {ha : a ⟶ x}
    {hb : b ⟶ y} {hc : c ⟶ z} {g g₁ : b ⟶ c} {G G₁ : y ⟶ z} {μ : BicatSquare u U ha hb}
    {γ : BicatSquare g G hb hc} {γ₁ : BicatSquare g₁ G₁ hb hc} {q : g ≅ g₁} {Q : G ≅ G₁}
    {u₀ : b ⟶ a} (i : u₀ ≫ u ≅ 𝟙 b)
    (h : IsCompatible (BicatSquare.paste μ γ) (BicatSquare.paste μ γ₁) (whiskerLeftIso u q)
      (whiskerLeftIso U Q)) :
    IsCompatible γ γ₁ q Q := by
  simp only [IsCompatible] at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h
  refine whiskerLeft_injective_of_iso i ?_
  rw [← cancel_mono (α_ u g₁ hc).inv,
    ← cancel_epi ((α_ ha U G).inv ≫ μ.hom ▷ G ≫ (α_ u hb G).hom)]
  calc
    _ = 𝟙 _ ⊗≫ (μ.hom ▷ G ≫ (u ≫ hb) ◁ Q.hom) ⊗≫ u ◁ γ₁.hom ⊗≫ 𝟙 _ := by bicategory
    _ = ha ◁ U ◁ Q.hom ≫ ((α_ ha U G₁).inv ≫ μ.hom ▷ G₁ ≫ (α_ u hb G₁).hom ≫ u ◁ γ₁.hom ≫
          (α_ u g₁ hc).inv) := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- Squares natural along a pair of 2-cells carry compatibility from the sides `f` to the sides
`g`. -/
theorem IsNatural.isCompatible {a a' b b' x x' y y' : B} {u : a ⟶ b} {v : a' ⟶ b'}
    {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {U : x ⟶ y} {V : x' ⟶ y'} {F F₁ : x ⟶ x'} {G G₁ : y ⟶ y'}
    {ha : a ⟶ x} {ha' : a' ⟶ x'} {hb : b ⟶ y} {hb' : b' ⟶ y'}
    {φ : BicatSquare f F ha ha'} {φ₁ : BicatSquare f₁ F₁ ha ha'}
    {γ : BicatSquare g G hb hb'} {γ₁ : BicatSquare g₁ G₁ hb hb'}
    {μ : BicatSquare u U ha hb} {ν : BicatSquare v V ha' hb'}
    {s : BicatSquare u v f g} {t : BicatSquare u v f₁ g₁} {S : BicatSquare U V F G}
    {T : BicatSquare U V F₁ G₁} {p : f ≅ f₁} {q : g ≅ g₁} {P : F ≅ F₁} {Q : G ≅ G₁}
    {u₀ : b ⟶ a} (i : u₀ ≫ u ≅ 𝟙 b) (hq : IsNatural s t p.hom q.hom)
    (hQ : IsNatural S T P.hom Q.hom)
    (hs : IsCompatible (BicatSquare.paste φ ν) (BicatSquare.paste μ γ) s S)
    (ht : IsCompatible (BicatSquare.paste φ₁ ν) (BicatSquare.paste μ γ₁) t T)
    (hp : IsCompatible φ φ₁ p P) : IsCompatible γ γ₁ q Q := by
  refine IsCompatible.of_paste_left (μ := μ) i ?_
  have h := hs.symm.trans ((hp.paste (isCompatible_refl ν)).trans ht)
  simp only [IsNatural] at hq hQ
  convert h using 1
  · ext
    simp [whiskerLeftIso, whiskerRightIso, hq]
  · ext
    simp [whiskerLeftIso, whiskerRightIso, hQ]

/-- Two composites natural along the 2-cells of a pair of squares are compatible with the pastings
of the squares, read along the other direction. -/
theorem IsNatural.isCompatible_paste {a a' b b' x x' y y' : B} {f : a ⟶ a'} {v : a' ⟶ b'}
    {u : a ⟶ b} {g : b ⟶ b'} {F : x ⟶ x'} {V : x' ⟶ y'} {U : x ⟶ y} {G : y ⟶ y'} {A : a ⟶ x}
    {A' : a' ⟶ x'} {C : b ⟶ y} {C' : b' ⟶ y'} {T : BicatSquare u v f g}
    {T' : BicatSquare U V F G} {Nf : BicatSquare A A' f F} {Nv : BicatSquare A' C' v V}
    {Nu : BicatSquare A C u U} {Ng : BicatSquare C C' g G}
    (h : IsNatural (BicatSquare.comp Nf Nv) (BicatSquare.comp Nu Ng) T.hom T'.hom) :
    IsCompatible (BicatSquare.paste T Ng) (BicatSquare.paste Nf T') Nu Nv := by
  simp only [IsNatural] at h
  simp only [IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  rw [← cancel_epi (α_ f v C').hom, ← cancel_mono (α_ A U G).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc] at h ⊢
  exact h.symm

end Canon.BicatSquare
