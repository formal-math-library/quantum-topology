import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Laws
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The presented 2-category as a bicategory

A presentation gives a strict bicategory: its objects are those of the presentation, the category
of 1-arrows from `lam` to `mu` is `ShiftedPath S lam mu`, and horizontal composition is that of
`ShiftedPath.hcomp` and `ShiftedPath.hcompHom`. Mathlib composes 1-arrows in diagrammatic order,
so `f ≫ g` is `g.hcomp f`.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

namespace TwoPresentation

namespace ShiftedPath

variable {S : TwoPresentation.{w} k L X Γ} {x y z u v : X}

lemma one_mem_of_eq {M N : S.ShiftedPath x y} (e : M = N) :
    (1 : S.quiver.DiagramAlgebra k) ∈
      S.quiver.homogeneousDiagrams k x M.path N.path (M.shift - N.shift) := by
  subst e
  simpa using GradedTwoQuiver.one_mem_homogeneousDiagrams x M.path

/-- The 2-arrow `1` between equal 1-arrows. -/
def castHom {M N : S.ShiftedPath x y} (e : M = N) : M ⟶ N := homMk 1 (one_mem_of_eq e)

lemma castHom_eq {M N : S.ShiftedPath x y} (e : M = N) : castHom e = eqToHom e := by
  subst e
  rfl

/-- The isomorphism `1` between equal 1-arrows. -/
def castIso {M N : S.ShiftedPath x y} (e : M = N) : M ≅ N where
  hom := castHom e
  inv := castHom e.symm
  hom_inv_id := by rw [castHom_eq, castHom_eq, eqToHom_trans, eqToHom_refl]
  inv_hom_id := by rw [castHom_eq, castHom_eq, eqToHom_trans, eqToHom_refl]

lemma eq_castHom_comp_of_heq {A B A' B' : S.ShiftedPath x y} {p : A ⟶ B} {q : A' ⟶ B'}
    (e₁ : A = A') (e₂ : B' = B) (h : p ≍ q) : p = castHom e₁ ≫ q ≫ castHom e₂ := by
  rw [castHom_eq, castHom_eq]
  subst e₁ e₂
  simpa using h

lemma hcompHom_eqToHom_left {F F' : S.ShiftedPath y z} (e : F = F') (G : S.ShiftedPath x y) :
    ShiftedPath.hcompHom (eqToHom e) (𝟙 G) =
      eqToHom (congrArg (fun P => ShiftedPath.hcomp P G) e) := by
  subst e
  exact ShiftedPath.hcompHom_id F G

lemma hcompHom_eqToHom_right (F : S.ShiftedPath y z) {G G' : S.ShiftedPath x y} (e : G = G') :
    ShiftedPath.hcompHom (𝟙 F) (eqToHom e) = eqToHom (congrArg F.hcomp e) := by
  subst e
  exact ShiftedPath.hcompHom_id F G

lemma hcompHom_id_id_left {F F' : S.ShiftedPath z u} (G : S.ShiftedPath y z)
    (H : S.ShiftedPath x y) (η : F ⟶ F') :
    ShiftedPath.hcompHom η (𝟙 (G.hcomp H)) =
      castHom (ShiftedPath.hcomp_assoc F G H).symm ≫
        ShiftedPath.hcompHom (ShiftedPath.hcompHom η (𝟙 G)) (𝟙 H) ≫
          castHom (ShiftedPath.hcomp_assoc F' G H) :=
  eq_castHom_comp_of_heq _ (ShiftedPath.hcomp_assoc F' G H)
    ((heq_of_eq (congrArg (ShiftedPath.hcompHom η) (ShiftedPath.hcompHom_id G H).symm)).trans
      (ShiftedPath.hcompHom_assoc_heq η (𝟙 G) (𝟙 H)).symm)

lemma hcompHom_id_id_right (F : S.ShiftedPath z u) (G : S.ShiftedPath y z)
    {H H' : S.ShiftedPath x y} (η : H ⟶ H') :
    ShiftedPath.hcompHom (𝟙 (F.hcomp G)) η =
      castHom (ShiftedPath.hcomp_assoc F G H) ≫
        ShiftedPath.hcompHom (𝟙 F) (ShiftedPath.hcompHom (𝟙 G) η) ≫
          castHom (ShiftedPath.hcomp_assoc F G H').symm :=
  eq_castHom_comp_of_heq _ (ShiftedPath.hcomp_assoc F G H').symm
    ((heq_of_eq (congrArg (fun e => ShiftedPath.hcompHom e η)
      (ShiftedPath.hcompHom_id F G).symm)).trans
        (ShiftedPath.hcompHom_assoc_heq (𝟙 F) (𝟙 G) η))

lemma hcompHom_middle (F : S.ShiftedPath z u) {G G' : S.ShiftedPath y z}
    (H : S.ShiftedPath x y) (η : G ⟶ G') :
    ShiftedPath.hcompHom (𝟙 F) (ShiftedPath.hcompHom η (𝟙 H)) =
      castHom (ShiftedPath.hcomp_assoc F G H).symm ≫
        ShiftedPath.hcompHom (ShiftedPath.hcompHom (𝟙 F) η) (𝟙 H) ≫
          castHom (ShiftedPath.hcomp_assoc F G' H) :=
  eq_castHom_comp_of_heq _ (ShiftedPath.hcomp_assoc F G' H)
    (ShiftedPath.hcompHom_assoc_heq (𝟙 F) η (𝟙 H)).symm

lemma hcomp_pentagon (F : S.ShiftedPath u v) (G : S.ShiftedPath z u) (H : S.ShiftedPath y z)
    (K : S.ShiftedPath x y) :
    ShiftedPath.hcompHom (𝟙 F) (castHom (ShiftedPath.hcomp_assoc G H K).symm) ≫
        castHom (ShiftedPath.hcomp_assoc F (G.hcomp H) K).symm ≫
          ShiftedPath.hcompHom (castHom (ShiftedPath.hcomp_assoc F G H).symm) (𝟙 K) =
      castHom (ShiftedPath.hcomp_assoc F G (H.hcomp K)).symm ≫
        castHom (ShiftedPath.hcomp_assoc (F.hcomp G) H K).symm := by
  simp [castHom_eq, hcompHom_eqToHom_left, hcompHom_eqToHom_right]

lemma hcomp_triangle (F : S.ShiftedPath y z) (G : S.ShiftedPath x y) :
    castHom (ShiftedPath.hcomp_assoc F (ShiftedPath.identity S y) G).symm ≫
        ShiftedPath.hcompHom (castHom (ShiftedPath.hcomp_identity F)) (𝟙 G) =
      ShiftedPath.hcompHom (𝟙 F) (castHom (ShiftedPath.identity_hcomp G)) := by
  simp [castHom_eq, hcompHom_eqToHom_left, hcompHom_eqToHom_right]

end ShiftedPath

/-- The objects of a presented 2-category, which carry its bicategory structure.


-/
structure Objects (S : TwoPresentation.{w} k L X Γ) where
  /-- The underlying object. -/
  obj : X

namespace Objects

variable {S : TwoPresentation.{w} k L X Γ}

instance : CategoryStruct S.Objects where
  Hom a b := S.ShiftedPath a.obj b.obj
  id a := ShiftedPath.identity S a.obj
  comp f g := g.hcomp f

instance (a b : S.Objects) : Category (a ⟶ b) :=
  inferInstanceAs (Category (S.ShiftedPath a.obj b.obj))

instance (a b : S.Objects) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (S.ShiftedPath a.obj b.obj))

instance (a b : S.Objects) : Linear k (a ⟶ b) :=
  inferInstanceAs (Linear k (S.ShiftedPath a.obj b.obj))

/-- The bicategory of a presentation: 1-arrows compose by concatenation and 2-arrows
horizontally by juxtaposition.


-/
instance bicategory : Bicategory S.Objects where
  homCategory a b := inferInstanceAs (Category (S.ShiftedPath a.obj b.obj))
  whiskerLeft f _ _ η := ShiftedPath.hcompHom η (𝟙 f)
  whiskerRight η h := ShiftedPath.hcompHom (𝟙 h) η
  associator f g h := ShiftedPath.castIso (ShiftedPath.hcomp_assoc h g f).symm
  leftUnitor f := ShiftedPath.castIso (ShiftedPath.hcomp_identity f)
  rightUnitor f := ShiftedPath.castIso (ShiftedPath.identity_hcomp f)
  whiskerLeft_id f g := ShiftedPath.hcompHom_id g f
  whiskerLeft_comp f _ _ _ η θ :=
    (congrArg (ShiftedPath.hcompHom (η ≫ θ)) (Category.comp_id (𝟙 f)).symm).trans
      (ShiftedPath.hcompHom_comp η θ (𝟙 f) (𝟙 f))
  id_whiskerLeft {_ _ f g} η :=
    ShiftedPath.eq_castHom_comp_of_heq (S := S) (ShiftedPath.hcomp_identity f)
      (ShiftedPath.hcomp_identity g).symm
      (ShiftedPath.hcompHom_id_right_heq η)
  comp_whiskerLeft f g _ _ η := ShiftedPath.hcompHom_id_id_left g f η
  id_whiskerRight f g := ShiftedPath.hcompHom_id g f
  comp_whiskerRight η θ h :=
    (congrArg (fun e => ShiftedPath.hcompHom e (η ≫ θ)) (Category.comp_id (𝟙 h)).symm).trans
      (ShiftedPath.hcompHom_comp (𝟙 h) (𝟙 h) η θ)
  whiskerRight_id {_ _ f g} η :=
    ShiftedPath.eq_castHom_comp_of_heq (S := S) (ShiftedPath.identity_hcomp f)
      (ShiftedPath.identity_hcomp g).symm
      (ShiftedPath.hcompHom_id_left_heq η)
  whiskerRight_comp η g h := ShiftedPath.hcompHom_id_id_right h g η
  whisker_assoc f _ _ η h := ShiftedPath.hcompHom_middle h f η
  whisker_exchange {_ _ _ f g h i} η θ :=
    (ShiftedPath.hcompHom_comp θ (𝟙 i) (𝟙 f) η).symm.trans
      ((congrArg₂ ShiftedPath.hcompHom ((Category.comp_id θ).trans (Category.id_comp θ).symm)
        ((Category.id_comp η).trans (Category.comp_id η).symm)).trans
          (ShiftedPath.hcompHom_comp (𝟙 h) θ η (𝟙 g)))
  pentagon f g h i := ShiftedPath.hcomp_pentagon i h g f
  triangle f g := ShiftedPath.hcomp_triangle g f

instance : Bicategory.Strict S.Objects where
  id_comp f := ShiftedPath.hcomp_identity f
  comp_id f := ShiftedPath.identity_hcomp f
  assoc f g h := (ShiftedPath.hcomp_assoc h g f).symm
  leftUnitor_eqToIso f := Iso.ext (ShiftedPath.castHom_eq (ShiftedPath.hcomp_identity f))
  rightUnitor_eqToIso f := Iso.ext (ShiftedPath.castHom_eq (ShiftedPath.identity_hcomp f))
  associator_eqToIso f g h :=
    Iso.ext (ShiftedPath.castHom_eq (ShiftedPath.hcomp_assoc h g f).symm)

end Objects

end TwoPresentation

end Canon
