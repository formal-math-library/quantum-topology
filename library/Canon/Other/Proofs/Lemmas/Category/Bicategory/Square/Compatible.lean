import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural

/-!
# Compatibility of squares along inverse cells

Compatibility passes to the inverses of composite and whiskered cells one part at a time, and
squares with identity sides, changed alike, are compatible along any cell between their 1-morphisms.
-/

universe w v u

namespace Canon.BicatSquare

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' c c' : B}
  {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}

/-- Compatibility along an inverse composite, one step at a time. -/
theorem IsCompatible.symm_trans {u u' u'' : a ⟶ b} {v v' v'' : a' ⟶ b'}
    {s : BicatSquare u'' v'' f g} {s' : BicatSquare u' v' f g} {s'' : BicatSquare u v f g}
    {p : u ≅ u'} {q : v ≅ v'} {p' : u' ≅ u''} {q' : v' ≅ v''}
    (h₁ : IsCompatible s s' p'.symm q'.symm) (h₂ : IsCompatible s' s'' p.symm q.symm) :
    IsCompatible s s'' (p ≪≫ p').symm (q ≪≫ q').symm :=
  h₁.trans h₂

/-- Compatibility along an inverse cell whiskered in front. -/
theorem IsCompatible.symm_whiskerLeft {u : a ⟶ b} {v : a' ⟶ b'} {u' u₁' : b ⟶ c}
    {v' v₁' : b' ⟶ c'} {s : BicatSquare u v f g} {t : BicatSquare u' v' g h}
    {t₁ : BicatSquare u₁' v₁' g h} {p : u₁' ≅ u'} {q : v₁' ≅ v'}
    (ht : IsCompatible t t₁ p.symm q.symm) :
    IsCompatible (BicatSquare.paste s t) (BicatSquare.paste s t₁) (whiskerLeftIso u p).symm
      (whiskerLeftIso v q).symm :=
  ht.pasteLeft _

/-- Compatibility along an inverse cell whiskered behind. -/
theorem IsCompatible.symm_whiskerRight {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'} {u' : b ⟶ c}
    {v' : b' ⟶ c'} {s : BicatSquare u v f g} {s₁ : BicatSquare u₁ v₁ f g}
    {t : BicatSquare u' v' g h} {p : u₁ ≅ u} {q : v₁ ≅ v}
    (hs : IsCompatible s s₁ p.symm q.symm) :
    IsCompatible (BicatSquare.paste s t) (BicatSquare.paste s₁ t) (whiskerRightIso p u').symm
      (whiskerRightIso q v').symm :=
  hs.pasteRight _

/-- Compatibility along a cell inverted twice. -/
theorem IsCompatible.symm_symm {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'} {s : BicatSquare u v f g}
    {s₁ : BicatSquare u₁ v₁ f g} {p : u ≅ u₁} {q : v ≅ v₁} (hs : IsCompatible s s₁ p q) :
    IsCompatible s s₁ p.symm.symm q.symm.symm :=
  hs

/-- Squares with identity sides, changed alike, are compatible along any 2-cell. -/
theorem isCompatible_changeSides_idSides {i : a ⟶ a} {j : b ⟶ b} {u u₁ : a ⟶ b} {p : 𝟙 a ≅ i}
    {q : 𝟙 b ≅ j}
    (φ : u ≅ u₁) :
    IsCompatible (changeSides p q (idSides u)) (changeSides p q (idSides u₁)) φ φ :=
  (isCompatible_idSides φ).changeSides p q

/-- Compatibility with an identity square, with the unitors moved to the ends. -/
theorem IsCompatible.trans_id {k : a ⟶ a'} {u : a ⟶ a} {v : a' ⟶ a'}
    {s : BicatSquare u v k k} {p : u ≅ 𝟙 a} {q : v ≅ 𝟙 a'}
    (hs : IsCompatible s (BicatSquare.id k) p q) :
    s ≪≫ whiskerRightIso p k ≪≫ λ_ k = whiskerLeftIso k q ≪≫ ρ_ k := by
  ext
  simp only [IsCompatible] at hs
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, ← hs]
  simp

end Canon.BicatSquare
