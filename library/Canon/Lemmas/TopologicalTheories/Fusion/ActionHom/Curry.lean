/-
A pseudofunctor of two variables as a pseudofunctor to pseudofunctors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Tensor
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Currying pseudofunctors of two variables

For bicategories `B`, `M`, `N` a pseudofunctor `P : B × M ⥤ᵖ N` gives a pseudofunctor from `B` to
pseudofunctors `M ⥤ᵖ N`: the sections `M ⥤ᵖ B × M`, followed by the image under `P`.

* `FarTopology.Fusion.postcompose`: taking images under a pseudofunctor.
* `FarTopology.Fusion.sections`: the sections of a product.
* `FarTopology.Fusion.curryPseudo`: currying.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FarTopology.Fusion

open Pseudofunctor.StrongTrans (isoMk)

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {X : Type u₂} [Bicategory.{w₂, v₂} X]
  {N : Type u₃} [Bicategory.{w₃, v₃} N]

variable (M) in
/-- Taking images under a pseudofunctor, as a pseudofunctor between bicategories of
pseudofunctors. -/
def postcompose (P : X ⥤ᵖ N) : (M ⥤ᵖ X) ⥤ᵖ (M ⥤ᵖ N) where
  obj F := F.comp P
  map σ := postHom σ P
  map₂ Γ := postHom₂ Γ P
  map₂_id _ := Pseudofunctor.StrongTrans.homCategory.ext fun _ => P.map₂_id _
  map₂_comp _ _ := Pseudofunctor.StrongTrans.homCategory.ext fun _ => P.map₂_comp _ _
  mapId F := postWhiskerId F P
  mapComp σ τ := postWhiskerComp σ τ P
  map₂_whisker_left _ _ _ _ := Pseudofunctor.StrongTrans.homCategory.ext fun _ =>
    P.map₂_whisker_left _ _
  map₂_whisker_right _ _ := Pseudofunctor.StrongTrans.homCategory.ext fun _ =>
    P.map₂_whisker_right _ _
  map₂_associator _ _ _ := Pseudofunctor.StrongTrans.homCategory.ext fun _ =>
    P.map₂_associator _ _ _
  map₂_left_unitor _ := Pseudofunctor.StrongTrans.homCategory.ext fun _ =>
    P.map₂_left_unitor _
  map₂_right_unitor _ := Pseudofunctor.StrongTrans.homCategory.ext fun _ =>
    P.map₂_right_unitor _

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- The section at `b`. -/
abbrev sect (b : B) : M ⥤ᵖ B × M := (Bicategory.Prod.sectR b M).toPseudofunctor

/-- The transformation of sections at `f`. -/
def sectHom {b b' : B} (f : b ⟶ b') : sect (M := M) b ⟶ sect b' where
  app m := f ×ₘ 𝟙 m
  naturality x := Iso.prod (λ_ f ≪≫ (ρ_ f).symm) (ρ_ x ≪≫ (λ_ x).symm)
  naturality_naturality {m m' x y} η := by
    refine Prod.ext ?_ ?_
    · change 𝟙 (𝟙 b) ▷ f ≫ (λ_ f ≪≫ (ρ_ f).symm).hom =
        (λ_ f ≪≫ (ρ_ f).symm).hom ≫ f ◁ 𝟙 (𝟙 b')
      simp
    · change η ▷ 𝟙 m' ≫ (ρ_ y ≪≫ (λ_ y).symm).hom =
        (ρ_ x ≪≫ (λ_ x).symm).hom ≫ 𝟙 m ◁ η
      simp
  naturality_id m := by
    refine Prod.ext ?_ ?_
    · change (λ_ f ≪≫ (ρ_ f).symm).hom ≫ f ◁ 𝟙 (𝟙 b') =
        𝟙 (𝟙 b) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv
      simp
    · change (ρ_ (𝟙 m) ≪≫ (λ_ (𝟙 m)).symm).hom ≫ 𝟙 m ◁ 𝟙 (𝟙 m) =
        𝟙 (𝟙 m) ▷ 𝟙 m ≫ (λ_ (𝟙 m)).hom ≫ (ρ_ (𝟙 m)).inv
      simp [unitors_equal, unitors_inv_equal]
  naturality_comp {m m' m''} x y := by
    refine Prod.ext ?_ ?_
    · change (λ_ f ≪≫ (ρ_ f).symm).hom ≫ f ◁ (ρ_ (𝟙 b')).inv =
        (ρ_ (𝟙 b)).inv ▷ f ≫ (α_ _ _ _).hom ≫ 𝟙 b ◁ (λ_ f ≪≫ (ρ_ f).symm).hom ≫
          (α_ _ _ _).inv ≫ (λ_ f ≪≫ (ρ_ f).symm).hom ▷ 𝟙 b' ≫ (α_ _ _ _).hom
      simp only [Iso.trans_hom, Iso.symm_hom]
      bicategory
    · change (ρ_ (x ≫ y) ≪≫ (λ_ (x ≫ y)).symm).hom ≫ 𝟙 m ◁ 𝟙 (x ≫ y) =
        𝟙 (x ≫ y) ▷ 𝟙 m'' ≫ (α_ _ _ _).hom ≫ x ◁ (ρ_ y ≪≫ (λ_ y).symm).hom ≫
          (α_ _ _ _).inv ≫ (ρ_ x ≪≫ (λ_ x).symm).hom ▷ y ≫ (α_ _ _ _).hom
      simp only [Iso.trans_hom, Iso.symm_hom]
      bicategory

/-- The modification of sections at `η`. -/
def sectHom₂ {b b' : B} {f g : b ⟶ b'} (η : f ⟶ g) : sectHom (M := M) f ⟶ sectHom g where
  as :=
    { app := fun m => η ×ₘ 𝟙 (𝟙 m)
      naturality := fun {m m'} x => by
        refine Prod.ext ?_ ?_
        · change 𝟙 b ◁ η ≫ (λ_ g ≪≫ (ρ_ g).symm).hom =
            (λ_ f ≪≫ (ρ_ f).symm).hom ≫ η ▷ 𝟙 b'
          simp
        · change x ◁ 𝟙 (𝟙 m') ≫ (ρ_ x ≪≫ (λ_ x).symm).hom =
            (ρ_ x ≪≫ (λ_ x).symm).hom ≫ 𝟙 (𝟙 m) ▷ x
          simp }

/-- The transformation at an identity is the identity. -/
def sectHomId (b : B) : sectHom (M := M) (𝟙 b) ≅ 𝟙 (sect b) :=
  isoMk (fun m => Iso.refl (𝟙 b ×ₘ 𝟙 m)) fun {m m'} x => by
    refine Prod.ext ?_ ?_
    · change 𝟙 b ◁ 𝟙 (𝟙 b) ≫ (ρ_ (𝟙 b)).hom ≫ (λ_ (𝟙 b)).inv =
        (λ_ (𝟙 b) ≪≫ (ρ_ (𝟙 b)).symm).hom ≫ 𝟙 (𝟙 b) ▷ 𝟙 b
      simp [unitors_equal, unitors_inv_equal]
    · change x ◁ 𝟙 (𝟙 m') ≫ (ρ_ x).hom ≫ (λ_ x).inv =
        (ρ_ x ≪≫ (λ_ x).symm).hom ≫ 𝟙 (𝟙 m) ▷ x
      simp

/-- The transformation at a composite is the composite. -/
def sectHomComp {b b' b'' : B} (f : b ⟶ b') (g : b' ⟶ b'') :
    sectHom (M := M) (f ≫ g) ≅ sectHom f ≫ sectHom g :=
  isoMk (fun m => Iso.prod (Iso.refl (f ≫ g)) (λ_ (𝟙 m)).symm) fun {m m'} x => by
    refine Prod.ext ?_ ?_
    · change 𝟙 b ◁ 𝟙 (f ≫ g) ≫ (α_ _ _ _).inv ≫ (λ_ f ≪≫ (ρ_ f).symm).hom ▷ g ≫
          (α_ _ _ _).hom ≫ f ◁ (λ_ g ≪≫ (ρ_ g).symm).hom ≫ (α_ _ _ _).inv =
        (λ_ (f ≫ g) ≪≫ (ρ_ (f ≫ g)).symm).hom ≫ 𝟙 (f ≫ g) ▷ 𝟙 b''
      simp only [Iso.trans_hom, Iso.symm_hom]
      bicategory
    · change x ◁ (λ_ (𝟙 m')).inv ≫ (α_ _ _ _).inv ≫ (ρ_ x ≪≫ (λ_ x).symm).hom ▷ 𝟙 m' ≫
          (α_ _ _ _).hom ≫ 𝟙 m ◁ (ρ_ x ≪≫ (λ_ x).symm).hom ≫ (α_ _ _ _).inv =
        (ρ_ x ≪≫ (λ_ x).symm).hom ≫ (λ_ (𝟙 m)).inv ▷ x
      simp only [Iso.trans_hom, Iso.symm_hom]
      bicategory

variable (M B) in
/-- The sections of a product, as a pseudofunctor. -/
def sections : B ⥤ᵖ (M ⥤ᵖ B × M) where
  obj b := sect b
  map f := sectHom f
  map₂ η := sectHom₂ η
  map₂_id f := Pseudofunctor.StrongTrans.homCategory.ext fun _ => rfl
  map₂_comp η θ := Pseudofunctor.StrongTrans.homCategory.ext fun m => by
    refine Prod.ext ?_ ?_
    · change η ≫ θ = η ≫ θ
      rfl
    · change 𝟙 (𝟙 m) = 𝟙 (𝟙 m) ≫ 𝟙 (𝟙 m)
      simp
  mapId b := sectHomId b
  mapComp f g := sectHomComp f g
  map₂_whisker_left f g g' η := Pseudofunctor.StrongTrans.homCategory.ext fun m => by
    refine Prod.ext ?_ ?_
    · change f ◁ η = 𝟙 (f ≫ g) ≫ f ◁ η ≫ 𝟙 (f ≫ g')
      simp
    · change 𝟙 (𝟙 m) = (λ_ (𝟙 m)).inv ≫ 𝟙 m ◁ 𝟙 (𝟙 m) ≫ (λ_ (𝟙 m)).hom
      simp
  map₂_whisker_right {_ _ _ g g'} η h := Pseudofunctor.StrongTrans.homCategory.ext fun m => by
    refine Prod.ext ?_ ?_
    · change η ▷ h = 𝟙 (g ≫ h) ≫ η ▷ h ≫ 𝟙 (g' ≫ h)
      simp
    · change 𝟙 (𝟙 m) = (λ_ (𝟙 m)).inv ≫ 𝟙 (𝟙 m) ▷ 𝟙 m ≫ (λ_ (𝟙 m)).hom
      simp
  map₂_associator f g h := Pseudofunctor.StrongTrans.homCategory.ext fun m => by
    refine Prod.ext ?_ ?_
    · change (α_ f g h).hom = 𝟙 ((f ≫ g) ≫ h) ≫ 𝟙 (f ≫ g) ▷ h ≫ (α_ f g h).hom ≫
        f ◁ 𝟙 (g ≫ h) ≫ 𝟙 (f ≫ g ≫ h)
      simp
    · change 𝟙 (𝟙 m) = (λ_ (𝟙 m)).inv ≫ (λ_ (𝟙 m)).inv ▷ 𝟙 m ≫ (α_ _ _ _).hom ≫
        𝟙 m ◁ (λ_ (𝟙 m)).hom ≫ (λ_ (𝟙 m)).hom
      bicategory
  map₂_left_unitor {a _} f := Pseudofunctor.StrongTrans.homCategory.ext fun m => by
    refine Prod.ext ?_ ?_
    · change (λ_ f).hom = 𝟙 (𝟙 a ≫ f) ≫ 𝟙 (𝟙 a) ▷ f ≫ (λ_ f).hom
      simp
    · change 𝟙 (𝟙 m) = (λ_ (𝟙 m)).inv ≫ 𝟙 (𝟙 m) ▷ 𝟙 m ≫ (λ_ (𝟙 m)).hom
      simp
  map₂_right_unitor {_ b} f := Pseudofunctor.StrongTrans.homCategory.ext fun m => by
    refine Prod.ext ?_ ?_
    · change (ρ_ f).hom = 𝟙 (f ≫ 𝟙 b) ≫ f ◁ 𝟙 (𝟙 b) ≫ (ρ_ f).hom
      simp
    · change 𝟙 (𝟙 m) = (λ_ (𝟙 m)).inv ≫ 𝟙 m ◁ 𝟙 (𝟙 m) ≫ (ρ_ (𝟙 m)).hom
      simp

/-- **Currying.** A pseudofunctor of two variables as a pseudofunctor to pseudofunctors. -/
def curryPseudo (P : B × M ⥤ᵖ N) : B ⥤ᵖ (M ⥤ᵖ N) :=
  (sections M B).comp (postcompose M P)

end FarTopology.Fusion

end
