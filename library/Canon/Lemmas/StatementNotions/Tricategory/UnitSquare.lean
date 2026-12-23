/-
Squares between identities in bicategories and tricategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.CategoryTheory.Tricategory.Algebraic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Squares between identities

* `StatementNotions.unitSquare e e' a`: the square of a 1-morphism `a` with two sides that are
  isomorphic to identities.
* `StatementNotions.whiskerLeft_unitSquare`: these squares are natural in `a`.
* `StatementNotions.pasteNat_unitSquare`, `StatementNotions.compNat_unitSquare`: they are closed under
  pasting and under the composition of a tricategory.
* `StatementNotions.naturality_eq_unitSquare`, and `assocNat_eq_unitSquare`, `lNat_eq_unitSquare`,
  `rNat_eq_unitSquare`: the naturality squares at identities are of this form.
-/

universe w v u w' v' u' u₀

open CategoryTheory AlgebraicTricategory
open CategoryTheory.Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] {x y z : B}

/-- The square of a 1-morphism `a` between two identities, up to isomorphism. -/
def unitSquare {p : x ⟶ x} {q : y ⟶ y} (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 y) (a : x ⟶ y) : p ≫ a ≅ a ≫ q :=
  whiskerRightIso e a ≪≫ λ_ a ≪≫ (ρ_ a).symm ≪≫ whiskerLeftIso a e'.symm

section Pasting

variable {p : x ⟶ x} {q : y ⟶ y} {r : z ⟶ z} (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 y) (e'' : r ≅ 𝟙 z)

theorem unitSquare_hom (a : x ⟶ y) : (unitSquare e e' a).hom =
    e.hom ▷ a ≫ (λ_ a).hom ≫ (ρ_ a).inv ≫ a ◁ e'.inv := rfl

theorem whiskerLeft_unitSquare {a b : x ⟶ y} (m : a ⟶ b) :
    p ◁ m ≫ (unitSquare e e' b).hom = (unitSquare e e' a).hom ≫ m ▷ q := by
  simp only [unitSquare_hom]
  calc _ = (p ◁ m ≫ e.hom ▷ b) ≫ (λ_ b).hom ≫ (ρ_ b).inv ≫ b ◁ e'.inv := by simp
    _ = 𝟙 _ ⊗≫ e.hom ▷ a ⊗≫ (m ▷ 𝟙 y ≫ b ◁ e'.inv) := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

theorem pasteNat_unitSquare (a : x ⟶ y) (b : y ⟶ z) :
    pasteNat (unitSquare e e' a) (unitSquare e' e'' b) = unitSquare e e'' (a ≫ b) := by
  ext
  simp only [pasteNat, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    unitSquare_hom]
  calc _ = 𝟙 _ ⊗≫ e.hom ▷ a ▷ b ⊗≫ a ◁ (e'.inv ≫ e'.hom) ▷ b ⊗≫ a ◁ b ◁ e''.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

theorem idNat_eq_unitSquare : idNat p = unitSquare e e (𝟙 x) := by
  ext
  simp only [idNat, Iso.trans_hom, Iso.symm_hom, unitSquare_hom]
  calc _ = 𝟙 _ ⊗≫ (e.hom ≫ e.inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = _ := by bicategory

section Pseudofunctor

variable {C : Type u'} [Bicategory.{w', v'} C]

theorem map_unitSquare (P : B ⥤ᵖ C) (a : x ⟶ y) :
    (P.mapComp p a).symm ≪≫ P.map₂Iso (unitSquare e e' a) ≪≫ P.mapComp a q =
      unitSquare (P.map₂Iso e ≪≫ P.mapId x) (P.map₂Iso e' ≪≫ P.mapId y) (P.map a) := by
  have h : P.map₂ (ρ_ a).inv ≫ (P.mapComp a (𝟙 y)).hom =
      (ρ_ (P.map a)).inv ≫ P.map a ◁ (P.mapId y).inv := by
    rw [P.mapComp_id_right_hom, ← P.map₂_comp_assoc, Iso.inv_hom_id, P.map₂_id, Category.id_comp]
  ext
  simp only [unitSquare_hom, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.trans_inv,
    PrelaxFunctor.map₂Iso_inv, P.map₂_comp]
  simp [reassoc_of% h]

theorem naturality_eq_unitSquare {F G : B ⥤ᵖ C} (η : Pseudofunctor.StrongTrans F G) :
    η.naturality p =
      unitSquare (F.map₂Iso e ≪≫ F.mapId x) (G.map₂Iso e ≪≫ G.mapId x) (η.app x) := by
  ext
  rw [← cancel_epi (F.map₂ e.inv ▷ η.app x), η.naturality_naturality e.inv,
    Pseudofunctor.StrongTrans.naturality_id_hom]
  simp only [unitSquare_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.trans_inv,
    PrelaxFunctor.map₂Iso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← F.map₂_comp, e.inv_hom_id, F.map₂_id, id_whiskerRight,
    Category.id_comp]

end Pseudofunctor

end Pasting

section Tricategory

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b c d : 𝒯.Obj}

theorem compNat_unitSquare {f g : 𝒯.Hom a b} {h k : 𝒯.Hom b c} {p : f ⟶ f} {q : g ⟶ g}
    {p' : h ⟶ h} {q' : k ⟶ k} (e₁ : p ≅ 𝟙 f) (e₂ : q ≅ 𝟙 g) (e₁' : p' ≅ 𝟙 h) (e₂' : q' ≅ 𝟙 k)
    (x : f ⟶ g) (y : h ⟶ k) :
    compNat 𝒯.comp (unitSquare e₁ e₂ x) (unitSquare e₁' e₂' y) =
      unitSquare (compHomIso 𝒯.comp e₁ e₁' ≪≫ compIdIso 𝒯.comp f h)
        (compHomIso 𝒯.comp e₂ e₂' ≪≫ compIdIso 𝒯.comp g k) (compHom 𝒯.comp x y) :=
  let e : (p ×ₘ p') ≅ 𝟙 (f, h) := Iso.prod e₁ e₁'
  let e' : (q ×ₘ q') ≅ 𝟙 (g, k) := Iso.prod e₂ e₂'
  map_unitSquare e e' (𝒯.comp a b c) (x ×ₘ y)

variable {f : 𝒯.Hom a b} {g : 𝒯.Hom b c} {h : 𝒯.Hom c d} {p : f ⟶ f} {q : g ⟶ g} {r : h ⟶ h}

theorem assocNat_eq_unitSquare (e₁ : p ≅ 𝟙 f) (e₂ : q ≅ 𝟙 g) (e₃ : r ≅ 𝟙 h) :
    assocNat 𝒯.associator p q r =
      unitSquare (compHomIso 𝒯.comp (compHomIso 𝒯.comp e₁ e₂ ≪≫ compIdIso 𝒯.comp f g) e₃ ≪≫
          compIdIso 𝒯.comp (compObj 𝒯.comp f g) h)
        (compHomIso 𝒯.comp e₁ (compHomIso 𝒯.comp e₂ e₃ ≪≫ compIdIso 𝒯.comp g h) ≪≫
          compIdIso 𝒯.comp f (compObj 𝒯.comp g h)) (assocApp 𝒯.associator f g h) := by
  let e : ((p ×ₘ q) ×ₘ r) ≅ 𝟙 ((f, g), h) := Iso.prod (Iso.prod e₁ e₂) e₃
  refine (naturality_eq_unitSquare e (𝒯.associator a b c d).hom).trans
    (congrArg₂ (fun s t => unitSquare s t _) (Iso.ext ?_) (Iso.ext ?_))
  · let s : (compHom 𝒯.comp p q ×ₘ r) ≅ (compHom 𝒯.comp (𝟙 f) (𝟙 g) ×ₘ 𝟙 h) :=
      Iso.prod (compHomIso 𝒯.comp e₁ e₂) e₃
    let t : (compHom 𝒯.comp (𝟙 f) (𝟙 g) ×ₘ 𝟙 h) ≅ 𝟙 (compObj 𝒯.comp f g, h) :=
      Iso.prod (compIdIso 𝒯.comp f g) (Iso.refl _)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (((𝒯.comp a c d).map₂_comp s.hom t.hom).symm.trans
        (congrArg (𝒯.comp a c d).map₂ (Prod.ext rfl (Category.comp_id _)))))
  · let s : (p ×ₘ compHom 𝒯.comp q r) ≅ (𝟙 f ×ₘ compHom 𝒯.comp (𝟙 g) (𝟙 h)) :=
      Iso.prod e₁ (compHomIso 𝒯.comp e₂ e₃)
    let t : (𝟙 f ×ₘ compHom 𝒯.comp (𝟙 g) (𝟙 h)) ≅ 𝟙 (f, compObj 𝒯.comp g h) :=
      Iso.prod (Iso.refl _) (compIdIso 𝒯.comp g h)
    exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (((prodMap (Pseudofunctor.id (𝒯.Hom a b))
      (𝒯.comp b c d)).comp (𝒯.comp a b d)).map₂_id _)).trans (Category.id_comp _))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (((𝒯.comp a b d).map₂_comp s.hom t.hom).symm.trans
          (congrArg (𝒯.comp a b d).map₂ (Prod.ext (Category.comp_id _) rfl)))))

theorem lNat_eq_unitSquare (e : p ≅ 𝟙 f) : lNat 𝒯.leftUnitor p =
    unitSquare (compHomIso 𝒯.comp ((𝒯.id a).mapId pt) e ≪≫ compIdIso 𝒯.comp (idObj 𝒯.id a) f) e
      (lApp 𝒯.leftUnitor f) := by
  refine (naturality_eq_unitSquare e (𝒯.leftUnitor a b).hom).trans
    (congrArg₂ (fun s t => unitSquare s t _) (Iso.ext ?_) (Iso.ext (Category.comp_id _)))
  let s : (idHom 𝒯.id a ×ₘ p) ≅ (idHom 𝒯.id a ×ₘ 𝟙 f) :=
    Iso.prod ((𝒯.id a).map₂Iso (Iso.refl _)) e
  let t : (idHom 𝒯.id a ×ₘ 𝟙 f) ≅ 𝟙 (idObj 𝒯.id a, f) :=
    Iso.prod ((𝒯.id a).mapId pt) (Iso.refl _)
  exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (((prodMap (𝒯.id a)
    (Pseudofunctor.id (𝒯.Hom a b))).comp (𝒯.comp a a b)).map₂_id _)).trans
      (Category.id_comp _))).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (((𝒯.comp a a b).map₂_comp s.hom t.hom).symm.trans
          (congrArg (𝒯.comp a a b).map₂ (Prod.ext ((congrArg (· ≫ _) ((𝒯.id a).map₂_id _)).trans
            (Category.id_comp _)) (Category.comp_id _))))))

theorem rNat_eq_unitSquare (e : p ≅ 𝟙 f) : rNat 𝒯.rightUnitor p =
    unitSquare (compHomIso 𝒯.comp e ((𝒯.id b).mapId pt) ≪≫ compIdIso 𝒯.comp f (idObj 𝒯.id b)) e
      (rApp 𝒯.rightUnitor f) := by
  refine (naturality_eq_unitSquare e (𝒯.rightUnitor a b).hom).trans
    (congrArg₂ (fun s t => unitSquare s t _) (Iso.ext ?_) (Iso.ext (Category.comp_id _)))
  let s : (p ×ₘ idHom 𝒯.id b) ≅ (𝟙 f ×ₘ idHom 𝒯.id b) :=
    Iso.prod e ((𝒯.id b).map₂Iso (Iso.refl _))
  let t : (𝟙 f ×ₘ idHom 𝒯.id b) ≅ 𝟙 (f, idObj 𝒯.id b) :=
    Iso.prod (Iso.refl _) ((𝒯.id b).mapId pt)
  exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (((prodMap (Pseudofunctor.id (𝒯.Hom a b))
    (𝒯.id b)).comp (𝒯.comp a b b)).map₂_id _)).trans (Category.id_comp _))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (((𝒯.comp a b b).map₂_comp s.hom t.hom).symm.trans
          (congrArg (𝒯.comp a b b).map₂ (Prod.ext (Category.comp_id _)
            ((congrArg (· ≫ _) ((𝒯.id b).map₂_id _)).trans (Category.id_comp _)))))))

end Tricategory

end StatementNotions
