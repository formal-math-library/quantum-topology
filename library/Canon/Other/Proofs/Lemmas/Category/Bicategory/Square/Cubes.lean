import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Rotate
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural

/-!
# Cubes of squares read along other faces

A cube of squares given by compatible pastings is compatible along the two faces it started with
as well. The edges of a cube may be changed along invertible 2-cells, and a face may be an
insertion of a cancelling pair.
-/

universe w v u

namespace Canon.BicatSquare

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

section Sides

variable {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}

/-- Squares natural along invertible 2-cells differ by the change of sides along them. -/
theorem IsNatural.changeSides_eq {s : BicatSquare u v f g} {t : BicatSquare u v f₁ g₁}
    {p : f ≅ f₁} {q : g ≅ g₁} (h : IsNatural s t p.hom q.hom) :
    BicatSquare.changeSides p q s = t := by
  simp only [IsNatural] at h
  ext
  simp [← h]

/-- Naturality along invertible 2-cells is compatibility of the transposed squares. -/
theorem IsNatural.isCompatible_symm {s : BicatSquare u v f g} {t : BicatSquare u v f₁ g₁}
    {p : f ≅ f₁} {q : g ≅ g₁} (h : IsNatural s t p.hom q.hom) :
    IsCompatible (u := f) (v := g) (f := u) (g := v) s.symm t.symm p q := by
  simp only [IsNatural] at h
  simp only [IsCompatible, Iso.symm_hom]
  rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- Composition turned over is pasting. -/
theorem comp_symm {a'' b'' : B} {w : a'' ⟶ b''} {f' : a' ⟶ a''} {g' : b' ⟶ b''}
    (s : BicatSquare u v f g) (t : BicatSquare v w f' g') :
    (comp s t).symm = paste (u := f) (v := g) (f := u) (g := v) (u' := f') (v' := g')
      s.symm t.symm := by
  ext; simp

end Sides

/-- A cube given by compatible pastings, read along its first two faces. -/
theorem IsCompatible.flip {a a' b b' c c' d d' : B} {f : a ⟶ b} {f' : a' ⟶ b'} {v : b ⟶ c}
    {v' : b' ⟶ c'} {u : a ⟶ d} {u' : a' ⟶ d'} {g : d ⟶ c} {g' : d' ⟶ c'} {h₁ : a ⟶ a'}
    {h₂ : b ⟶ b'} {h₃ : c ⟶ c'} {h₄ : d ⟶ d'} {s : BicatSquare u v f g}
    {s' : BicatSquare u' v' f' g'} {pf : BicatSquare f f' h₁ h₂} {pv : BicatSquare v v' h₂ h₃}
    {pu : BicatSquare u u' h₁ h₄} {pg : BicatSquare g g' h₄ h₃}
    (h : IsCompatible (BicatSquare.paste pf pv) (BicatSquare.paste pu pg) s s') :
    IsCompatible
      (BicatSquare.paste (u := h₁) (v := h₄) (f := u) (g := u') (u' := f') (v' := g')
        pu.symm s'.symm)
      (BicatSquare.paste (u := f) (v := g) (f := u) (g := v) (u' := h₂) (v' := h₃)
        s.symm pv.symm)
      pf pg := by
  have k := IsNatural.inv_cells (p := pf.symm) (q := pg.symm) h.rotate
  exact isNatural_symm_iff.1 (by simpa only [paste_symm, Iso.symm_symm_eq, Iso.symm_inv] using k)

section Edges

variable {a a' b b' x x' y y' : B} {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'} {f : a ⟶ a'}
  {g : b ⟶ b'} {U : x ⟶ y} {V : x' ⟶ y'} {F : x ⟶ x'} {G : y ⟶ y'} {ha : a ⟶ x} {ha' : a' ⟶ x'}
  {hb : b ⟶ y} {hb' : b' ⟶ y'} {φ : BicatSquare f F ha ha'} {ν : BicatSquare v V ha' hb'}
  {μ : BicatSquare u U ha hb} {γ : BicatSquare g G hb hb'} {s : BicatSquare u v f g}
  {s₁ : BicatSquare u₁ v₁ f g} {S : BicatSquare U V F G}

/-- A square with one of its edges changed along an invertible 2-cell. -/
abbrev changeEdge (μ : BicatSquare u U ha hb) (p : u ≅ u₁) : BicatSquare u₁ U ha hb :=
  μ ≪≫ whiskerRightIso p hb

/-- A cube whose first square is changed along compatible 2-cells. -/
theorem IsCompatible.changeEdge {p : u ≅ u₁} {q : v ≅ v₁}
    (h : IsCompatible (BicatSquare.paste φ ν) (BicatSquare.paste μ γ) s S)
    (hs : IsCompatible s s₁ p q) :
    IsCompatible (BicatSquare.paste φ (BicatSquare.changeEdge ν q))
      (BicatSquare.paste (BicatSquare.changeEdge μ p) γ) s₁ S := by
  have hν : IsCompatible ν (BicatSquare.changeEdge ν q) q (Iso.refl V) := by
    simp [IsCompatible, BicatSquare.changeEdge]
  have hμ : IsCompatible μ (BicatSquare.changeEdge μ p) p (Iso.refl U) := by
    simp [IsCompatible, BicatSquare.changeEdge]
  have hs' : f ◁ q.inv ≫ s.hom ≫ p.hom ▷ g = s₁.hom := by
    simp only [IsCompatible] at hs
    rw [← hs, whiskerLeft_inv_hom_assoc]
  convert (hν.pasteLeft φ).symm.trans (h.trans (hμ.pasteRight γ)) using 1
  all_goals
    ext
    simp [hs']

end Edges

/-- An inserted pair of inverses carries squares over when the faces of the pair cancel. -/
theorem IsCompatible.insertUnit {a a' c c' x x' z z' : B} {u : a ⟶ c} {u₀ : c ⟶ a} {f : a ⟶ a'}
    {v : a' ⟶ c'} {U : x ⟶ z} {U₀ : z ⟶ x} {F : x ⟶ x'} {V : x' ⟶ z'} {ha : a ⟶ x}
    {ha' : a' ⟶ x'} {hc : c ⟶ z} {hc' : c' ⟶ z'} {i : WeakInverse u u₀} {I : WeakInverse U U₀}
    {μ : BicatSquare u U ha hc} {μ' : BicatSquare u₀ U₀ hc ha}
    (φ : BicatSquare f F ha ha') (ν : BicatSquare v V ha' hc')
    (hj : IsCompatible (BicatSquare.id ha) (BicatSquare.paste μ μ') i.unit I.unit) :
    IsCompatible (BicatSquare.paste φ ν)
      (BicatSquare.paste μ (BicatSquare.paste μ' (BicatSquare.paste φ ν)))
      ((λ_ (f ≫ v)).symm ≪≫ whiskerRightIso i.unit _ ≪≫ α_ _ _ _)
      ((λ_ (F ≫ V)).symm ≪≫ whiskerRightIso I.unit _ ≪≫ α_ _ _ _) :=
  ((isCompatible_id_paste (BicatSquare.paste φ ν)).symm.trans
    ((hj.pasteRight (BicatSquare.paste φ ν)).trans (isCompatible_paste_assoc μ μ' _)) :)

end Canon.BicatSquare
