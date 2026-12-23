/-
The simplicial diagram of the strings of endomorphisms in a tricategory.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Strings
import Canon.CategoryTheory.Bicategory.Transformation
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# The simplicial diagram of the strings of endomorphisms in a tricategory

* `StatementNotions.SegalTricategory.CoherentString.restriction`: the restriction of strings to some
  of the vertices.
* `StatementNotions.SegalTricategory.CoherentString.arrow`: the arrow between two vertices.
* `StatementNotions.SegalTricategory.nerve`: the simplicial diagram of the bicategories of coherent
  strings of endomorphisms of an object.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory Opposite
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Simplicial

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

theorem associator_hom_eq (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom = 𝟙 _ ≫ 𝟙 _ ▷ h ≫ (α_ f g h).hom ≫ f ◁ 𝟙 _ ≫ 𝟙 _ := by
  simp

theorem leftUnitor_hom_eq (f : a ⟶ b) : (λ_ f).hom = 𝟙 _ ≫ 𝟙 _ ▷ f ≫ (λ_ f).hom := by
  simp

theorem rightUnitor_hom_eq (f : a ⟶ b) : (ρ_ f).hom = 𝟙 _ ≫ f ◁ 𝟙 _ ≫ (ρ_ f).hom := by
  simp

end CategoryTheory.Bicategory

namespace StatementNotions.SegalTricategory

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {m n : ℕ} {v : Fin (n + 1) → 𝒯.Obj}

namespace CoherentString

variable (θ : Fin (m + 1) →o Fin (n + 1))

/-- The restriction of a string to some of the vertices. -/
def comap (S : CoherentString v) : CoherentString (v ∘ θ) where
  toArrowString := S.toArrowString.comap θ
  coherent :=
    { pentagonator _ _ _ _ _ _ _ _ _ _ _ _ := S.coherent.pentagonator _ _ _ _ _ _ _ _
      middleUnit _ _ _ _ _ _ := S.coherent.middleUnit _ _ _ _
      leftUnit _ _ _ _ _ _ := S.coherent.leftUnit _ _ _ _ }

/-- The restriction of a 1-cell. -/
def comapHom {S S' : CoherentString v} (M : S ⟶ S') : comap θ S ⟶ comap θ S' :=
  ArrowString.Over.mk (fun ij => M.app (θ.monotone ij))
    (fun ij jk => M.χ (θ.monotone ij) (θ.monotone jk)) (fun i => M.ι (θ i))
    (fun ij jk kl => M.ω (θ.monotone ij) (θ.monotone jk) (θ.monotone kl))
    (fun ij => M.γ (θ.monotone ij)) (fun ij => M.δ (θ.monotone ij))

/-- The restriction of a 2-cell. -/
def comapHom₂ {S S' : CoherentString v} {M N : S ⟶ S'} (φ : M ⟶ N) : comapHom θ M ⟶ comapHom θ N :=
  ArrowString.Over.Cell.mk (fun ij => φ.app (θ.monotone ij))
    (fun ij jk => φ.χ (θ.monotone ij) (θ.monotone jk)) (fun i => φ.ι (θ i))

/-- The restriction of strings to some of the vertices. -/
def restriction : CoherentString v ⥤ᵖ CoherentString (v ∘ θ) where
  obj := comap θ
  map := comapHom θ
  map₂ := comapHom₂ θ
  mapId S := Iso.refl _
  mapComp M N := Iso.refl _
  map₂_whisker_left _ _ _ _ :=
    (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
  map₂_whisker_right _ _ := (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
  map₂_associator M N P := associator_hom_eq (comapHom θ M) (comapHom θ N) (comapHom θ P)
  map₂_left_unitor M := leftUnitor_hom_eq (comapHom θ M)
  map₂_right_unitor M := rightUnitor_hom_eq (comapHom θ M)

/-- The arrow of a string between two vertices. -/
def arrow {i j : Fin (n + 1)} (ij : i ≤ j) : CoherentString v ⥤ᵖ 𝒯.Hom (v i) (v j) where
  obj S := S.arr i j ij
  map M := M.app ij
  map₂ φ := φ.app ij
  mapId S := Iso.refl _
  mapComp M N := Iso.refl _
  map₂_whisker_left _ _ _ _ :=
    (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
  map₂_whisker_right _ _ := (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
  map₂_associator M N P := associator_hom_eq (M.app ij) (N.app ij) (P.app ij)
  map₂_left_unitor M := leftUnitor_hom_eq (M.app ij)
  map₂_right_unitor M := rightUnitor_hom_eq (M.app ij)

end CoherentString

/-- The simplicial diagram of the coherent strings of endomorphisms of an object in a
tricategory. -/
def nerve (a : 𝒯.Obj) : SimplexCategoryᵒᵖ ⥤ Bicat.{w, max v w, max u v w} where
  obj m := .of (CoherentString fun _ : Fin (m.unop.len + 1) => a)
  map f := CoherentString.restriction f.unop.toOrderHom
  map_id m := by
    apply Bicat.pseudofunctor_ext <;> rfl
  map_comp f g := Bicat.pseudofunctor_ext rfl .rfl .rfl
    (heq_of_eq (funext fun S => Iso.ext (Category.comp_id _).symm))
    (heq_of_eq (funext fun S => funext fun S' => funext fun S'' => funext fun M =>
      funext fun N => Iso.ext (Category.comp_id _).symm))

end StatementNotions.SegalTricategory
