/-
2-morphisms between legs from squares with trivialised ends.
-/
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Collapsing squares

A square whose ends are loops identified with identities gives an isomorphism of its legs.

## Main results

* `FarTopology.Fusion.collapse`: the isomorphism, natural in the legs.
* `FarTopology.Fusion.map₂_collapse`: pseudofunctors respect it.
* `FarTopology.Fusion.squareComm_mapSquare_pasteNat`: the image of a pasting.
-/

universe w₁ w v₁ v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {a a' : B} {u u₂ v v₂ : a ⟶ a'} {x : a ⟶ a}
  {x' : a' ⟶ a'}

/-- The isomorphism of the legs of a square with trivialised ends. -/
def collapse (n : u ≫ x' ≅ x ≫ v) (e : x ≅ 𝟙 a) (e' : x' ≅ 𝟙 a') : u ≅ v :=
  (ρ_ u).symm ≪≫ whiskerLeftIso u e'.symm ≪≫ n ≪≫ whiskerRightIso e v ≪≫ λ_ v

/-- Collapsing is natural in the legs. -/
theorem collapse_natural {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : LegsComm n m s t) (e : x ≅ 𝟙 a) (e' : x' ≅ 𝟙 a') :
    s ≫ (collapse m e e').hom = (collapse n e e').hom ≫ t := by
  unfold LegsComm at h
  simp only [collapse, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, reassoc_of% h,
    whisker_exchange_assoc, leftUnitor_naturality]

/-- A collapse is the identity exactly when the ends commute with the square. -/
theorem collapse_hom_eq_id_iff (n : u ≫ x' ≅ x ≫ u) (e : x ≅ 𝟙 a) (e' : x' ≅ 𝟙 a') :
    (collapse n e e').hom = 𝟙 u ↔
      n.hom ≫ e.hom ▷ u ≫ (λ_ u).hom = u ◁ e'.hom ≫ (ρ_ u).hom := by
  simp only [collapse, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [← cancel_epi (u ◁ e'.hom ≫ (ρ_ u).hom)]
  simp

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] (F : B ⥤ᵖ D)

/-- A pseudofunctor carries a collapse to the collapse of the image. -/
theorem map₂_collapse (n : u ≫ x' ≅ x ≫ v) (e : x ≅ 𝟙 a) (e' : x' ≅ 𝟙 a') :
    F.map₂ (collapse n e e').hom =
      (collapse (F.mapSquare n) (F.map₂Iso e ≪≫ F.mapId a) (F.map₂Iso e' ≪≫ F.mapId a')).hom := by
  have hρ : F.map₂ (ρ_ u).inv =
      (ρ_ (F.map u)).inv ≫ F.map u ◁ (F.mapId a').inv ≫ (F.mapComp u (𝟙 a')).inv := by
    rw [show F.map₂ (ρ_ u).inv = (F.map₂Iso (ρ_ u)).inv from rfl,
      show F.map₂Iso (ρ_ u) = F.mapComp u (𝟙 a') ≪≫ whiskerLeftIso (F.map u) (F.mapId a') ≪≫
        ρ_ (F.map u) from Iso.ext (F.map₂_right_unitor u)]
    simp
  simp [collapse, Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor, hρ]

omit u u₂ v v₂ x x' in
/-- The image of a pasting along a leg, against the pasting of the images. -/
theorem squareComm_mapSquare_pasteNat {c c' b b' : B} {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'}
    {y₁ : a ⟶ b} {z₁ : b ⟶ c} {y₂ : a' ⟶ b'} {z₂ : b' ⟶ c'} (n : p ≫ y₂ ≅ y₁ ≫ q)
    (m : q ≫ z₂ ≅ z₁ ≫ r) :
    SquareComm (pasteNat (F.mapSquare n) (F.mapSquare m)) (F.mapSquare (pasteNat n m))
      (F.mapComp y₁ z₁).inv (F.mapComp y₂ z₂).inv := by
  have h := SquareComm.of_legsComm (F.mapSquare_sqVPaste n.symm m.symm)
  simp only [← Pseudofunctor.mapSquare_symm, sqVPaste_symm] at h
  simpa [Pseudofunctor.mapSquare_symm, sqVPaste_symm] using h

end FarTopology.Fusion

end
