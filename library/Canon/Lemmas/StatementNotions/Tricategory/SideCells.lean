/-
Squares with one tight side in a bicategory with companions.
-/
import Canon.Lemmas.Bicategory.Companions.Squares
import Canon.Lemmas.StatementNotions.Tricategory.StackedSquares

/-!
# Squares with one tight side

In a bicategory with companions a square from `f` to `g` whose right side is an identity is an
isomorphism of `f` with the composite of the companion of its left side and `g`.

## Main definitions

* `CategoryTheory.Bicategory.Companions.sideIso`: the isomorphism.

## Main results

* `CategoryTheory.Bicategory.Companions.isSquare_sideIso`: it is the 2-morphism of the square.
* `CategoryTheory.Bicategory.Companions.commutes_sideIso`: the law of a modification for these
  isomorphisms, from an equation of cores.
-/

universe t s w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Companions

variable {B : Type u} [Bicategory.{w, v} B] (K : Companions.{t, s} B) {a a' b b' c : B}

/-- The isomorphism of a square whose right side is an identity. -/
def sideIso {f : a ⟶ b} {g : a' ⟶ b} {φ : K.Tight a a'} {p : K.Core f g}
    (h : K.IsOver φ (K.refl b) p) : f ≅ K.companion φ ≫ g :=
  (ρ_ f).symm ≪≫ whiskerLeftIso f (K.unitIso b) ≪≫ K.cell φ (K.refl b) p h

variable {K}

/-- The isomorphism is the 2-morphism of the square. -/
theorem isSquare_sideIso {f : a ⟶ b} {g : a' ⟶ b} {φ : K.Tight a a'} {p : K.Core f g}
    (h : K.IsOver φ (K.refl b) p) : K.IsSquare (ρ_ f ≪≫ K.sideIso h) p := by
  refine ⟨h, ?_⟩
  rw [iso_companion, iso_id]
  change ((ρ_ f).hom ≫ (ρ_ f).inv ≫ f ◁ (K.unitIso b).hom ≫ _) ≫ 𝟙 _ ▷ g = _
  rw [id_whiskerRight, Category.comp_id, Iso.hom_inv_id_assoc]
  rfl

/-- Commuting squares whose right sides are identities. -/
theorem sideIso_comm {f f' : a ⟶ b} {g g' : a' ⟶ b} {e : f ≅ f'} {e' : g ≅ g'}
    {φ : K.Tight a a'} {p : K.Core f g} {q : K.Core f' g'} {c : K.Core f f'} {c' : K.Core g g'}
    (hc : K.IsTwoCell e c) (hc' : K.IsTwoCell e' c') (hp : K.IsOver φ (K.refl b) p)
    (hq : K.IsOver φ (K.refl b) q) (h : K.transCore p c' = K.transCore c q) :
    (K.sideIso hp).hom ≫ K.companion φ ◁ e'.hom = e.hom ≫ (K.sideIso hq).hom := by
  have := IsTwoCell.comm hc hc' hp hq h
  simp only [sideIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc, this]
  rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- The isomorphism of an identity square. -/
theorem sideIso_idCore (f : a ⟶ b) :
    (K.sideIso (K.isOver_idCore f)).hom = (λ_ f).inv ≫ (K.unitIso a).hom ▷ f := by
  simp only [sideIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, K.cell_idCore, idNat,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- A square above a square whose right side is an identity. -/
theorem sideIso_glueCore {f : a ⟶ b} {f' : a' ⟶ b'} {g : b ⟶ c} {g' : b' ⟶ c}
    {φ : K.Tight a a'} {ψ : K.Tight b b'} {p : K.Core f f'} {q : K.Core g g'}
    (hp : K.IsOver φ ψ p) (hq : K.IsOver ψ (K.refl c) q) :
    (K.sideIso (K.isOver_glueCore hp hq)).hom = f ◁ (K.sideIso hq).hom ≫
      (α_ f (K.companion ψ) g').inv ≫ (K.cell φ ψ p hp).hom ▷ g' ≫
        (α_ (K.companion φ) f' g').hom := by
  simp only [sideIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, K.cell_glueCore hp hq]
  bicategory

/-- A square whose right side is an identity, above an identity. -/
theorem sideIso_glueCore_idCore {f : a ⟶ b} {f' : a' ⟶ b} {φ : K.Tight a a'} {p : K.Core f f'}
    (hp : K.IsOver φ (K.refl b) p) (g : b ⟶ c) :
    (K.sideIso (K.isOver_glueCore hp (K.isOver_idCore g))).hom =
      (K.sideIso hp).hom ▷ g ≫ (α_ (K.companion φ) f' g).hom := by
  rw [sideIso_glueCore hp (K.isOver_idCore g), sideIso_idCore]
  simp only [sideIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, triangle_assoc_comp_left_inv_assoc]

/-- **The law of a modification**, from an equation of cores: squares `p` and `p'` whose right sides
are identities commute with a square `m` beside the 2-isomorphism `e` and with the 2-isomorphism
`n`. -/
theorem commutes_sideIso {x x' y y' z z' : B} {f : x ⟶ y} {g : x' ⟶ y'} {h : z ⟶ z'} {k : x ⟶ z}
    {k' : y ⟶ z'} {l : x' ⟶ z} {l' : y' ⟶ z'} {φ : K.Tight x x'} {ψ : K.Tight y y'} {m : K.Core f g}
    {p : K.Core k l} {p' : K.Core k' l'} {e : g ≫ l' ≅ l ≫ h} {n : f ≫ k' ≅ k ≫ h}
    {c : K.Core (g ≫ l') (l ≫ h)} {d : K.Core (f ≫ k') (k ≫ h)} (hm : K.IsOver φ ψ m)
    (hp : K.IsOver φ (K.refl z) p) (hp' : K.IsOver ψ (K.refl z') p') (he : K.IsTwoCell e c)
    (hn : K.IsTwoCell n d)
    (w : K.transCore (K.glueCore m p') c = K.transCore d (K.glueCore p (K.idCore h))) :
    StatementNotions.Commutes n (AlgebraicTricategory.pasteNat (K.cell φ ψ m hm) e) (K.sideIso hp)
      (K.sideIso hp') := by
  have := sideIso_comm hn he (K.isOver_glueCore hm hp') (K.isOver_glueCore hp (K.isOver_idCore h)) w
  rw [sideIso_glueCore, sideIso_glueCore_idCore] at this
  simp only [Category.assoc] at this
  rw [StatementNotions.Commutes, ← cancel_mono (α_ (K.companion φ) l h).hom]
  simp only [AlgebraicTricategory.pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact this

end CategoryTheory.Bicategory.Companions
