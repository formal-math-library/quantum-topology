import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Mathlib.CategoryTheory.Functor.Trifunctor

/-!
# Trifunctors on three bases

Transformations of trifunctors which are right exact linear in each variable are determined by
their values on three bases, and a family of isomorphisms there which is natural in
each variable extends to an isomorphism of trifunctors.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.16.
-/

open CategoryTheory

namespace Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [CommRing k]

/-- A trifunctor is right exact linear in each variable. -/
structure IsRightExactTrilinear (k : Type w) [CommRing k] {X₁ X₂ X₃ L : Type u}
    [Category.{v} X₁] [Preadditive X₁] [Linear k X₁]
    [Category.{v} X₂] [Preadditive X₂] [Linear k X₂]
    [Category.{v} X₃] [Preadditive X₃] [Linear k X₃]
    [Category.{v} L] [Preadditive L] [Linear k L] (T : X₁ ⥤ X₂ ⥤ X₃ ⥤ L) : Prop where
  /-- In the first variable. -/
  first : ∀ B C, IsRightExactLinear k ((T.flip.obj B).flip.obj C)
  /-- In the second variable. -/
  second : ∀ A C, IsRightExactLinear k ((T.obj A).flip.obj C)
  /-- In the third variable. -/
  third : ∀ A B, IsRightExactLinear k ((T.obj A).obj B)

namespace IsTransformationBase

variable {E₁ : Type u₁} [Category.{v₁} E₁] {E₂ : Type u₂} [Category.{v₂} E₂]
  {E₃ : Type u₃} [Category.{v₃} E₃] {X₁ X₂ X₃ L : Type u}
  [Category.{v} X₁] [Abelian X₁] [Linear k X₁] [Category.{v} X₂] [Abelian X₂] [Linear k X₂]
  [Category.{v} X₃] [Abelian X₃] [Linear k X₃] [Category.{v} L] [Abelian L] [Linear k L]
  {b₁ : E₁ ⥤ X₁} {b₂ : E₂ ⥤ X₂} {b₃ : E₃ ⥤ X₃}
  (h₁ : IsTransformationBase k b₁) (h₂ : IsTransformationBase k b₂)
  (h₃ : IsTransformationBase k b₃)
  {T T' : X₁ ⥤ X₂ ⥤ X₃ ⥤ L} (hT : IsRightExactTrilinear k T) (hT' : IsRightExactTrilinear k T')
include h₁ h₂ h₃ hT hT'

/-- Transformations of trifunctors that agree on three bases are equal. -/
theorem trifunctor_ext {η θ : T ⟶ T'}
    (h : ∀ x y z, ((η.app (b₁.obj x)).app (b₂.obj y)).app (b₃.obj z) =
      ((θ.app (b₁.obj x)).app (b₂.obj y)).app (b₃.obj z)) : η = θ := by
  refine NatTrans.ext
      (funext fun A ↦ NatTrans.ext (funext fun B ↦ NatTrans.ext (funext fun C ↦ ?_)))
  refine h₁.app_eq (hT.first B C) (hT'.first B C) (fun A ↦ ((η.app A).app B).app C)
    (fun A ↦ ((θ.app A).app B).app C)
    (fun f ↦ congr_app (congr_app (η.naturality f) B) C)
    (fun f ↦ congr_app (congr_app (θ.naturality f) B) C) (fun x ↦ ?_) A
  refine h₂.app_eq (hT.second (b₁.obj x) C) (hT'.second (b₁.obj x) C)
    (fun B ↦ ((η.app (b₁.obj x)).app B).app C) (fun B ↦ ((θ.app (b₁.obj x)).app B).app C)
    (fun g ↦ congr_app ((η.app _).naturality g) C)
    (fun g ↦ congr_app ((θ.app _).naturality g) C) (fun y ↦ ?_) B
  exact h₃.app_eq (hT.third _ _) (hT'.third _ _)
    (fun C ↦ ((η.app (b₁.obj x)).app (b₂.obj y)).app C)
    (fun C ↦ ((θ.app (b₁.obj x)).app (b₂.obj y)).app C)
    (fun e ↦ ((η.app _).app _).naturality e) (fun e ↦ ((θ.app _).app _).naturality e)
    (fun z ↦ h x y z) C

/-- Isomorphisms on three bases, natural in each variable, extend to an isomorphism of
trifunctors. -/
theorem exists_trifunctorIso
    (φ : ∀ x y z, ((T.obj (b₁.obj x)).obj (b₂.obj y)).obj (b₃.obj z) ≅
      ((T'.obj (b₁.obj x)).obj (b₂.obj y)).obj (b₃.obj z))
    (n₁ : ∀ {x x'} (f : x ⟶ x') y z, ((T.map (b₁.map f)).app _).app _ ≫ (φ x' y z).hom =
      (φ x y z).hom ≫ ((T'.map (b₁.map f)).app _).app _)
    (n₂ : ∀ x {y y'} (g : y ⟶ y') z, ((T.obj _).map (b₂.map g)).app _ ≫ (φ x y' z).hom =
      (φ x y z).hom ≫ ((T'.obj _).map (b₂.map g)).app _)
    (n₃ : ∀ x y {z z'} (e : z ⟶ z'), ((T.obj _).obj _).map (b₃.map e) ≫ (φ x y z').hom =
      (φ x y z).hom ≫ ((T'.obj _).obj _).map (b₃.map e)) :
    ∃ η : T ≅ T', ∀ x y z, ((η.hom.app (b₁.obj x)).app (b₂.obj y)).app (b₃.obj z) =
      (φ x y z).hom := by
  -- the third variable
  choose i₁ hi₁ using fun x y ↦ h₃.exists_natIso (hT.third (b₁.obj x) (b₂.obj y))
    (hT'.third (b₁.obj x) (b₂.obj y)) (NatIso.ofComponents (φ x y) fun e ↦ n₃ x y e)
  have a₁ : ∀ {x x'} (f : x ⟶ x') y C, ((T.map (b₁.map f)).app _).app C ≫ (i₁ x' y).hom.app C =
      (i₁ x y).hom.app C ≫ ((T'.map (b₁.map f)).app _).app C := fun {x x'} f y C ↦
    congr_app (h₃.natTrans_ext (hT.third _ _) (hT'.third _ _)
      (η := (T.map (b₁.map f)).app _ ≫ (i₁ x' y).hom)
      (θ := (i₁ x y).hom ≫ (T'.map (b₁.map f)).app _) fun z ↦ by
        rw [NatTrans.comp_app, NatTrans.comp_app, hi₁, hi₁]
        exact n₁ f y z) C
  have a₂ : ∀ x {y y'} (g : y ⟶ y') C, ((T.obj _).map (b₂.map g)).app C ≫ (i₁ x y').hom.app C =
      (i₁ x y).hom.app C ≫ ((T'.obj _).map (b₂.map g)).app C := fun x {y y'} g C ↦
    congr_app (h₃.natTrans_ext (hT.third _ _) (hT'.third _ _)
      (η := (T.obj _).map (b₂.map g) ≫ (i₁ x y').hom)
      (θ := (i₁ x y).hom ≫ (T'.obj _).map (b₂.map g)) fun z ↦ by
        rw [NatTrans.comp_app, NatTrans.comp_app, hi₁, hi₁]
        exact n₂ x g z) C
  -- the second variable
  choose i₂ hi₂ using fun x C ↦ h₂.exists_natIso (hT.second (b₁.obj x) C)
    (hT'.second (b₁.obj x) C) (NatIso.ofComponents (fun y ↦ (i₁ x y).app C) fun g ↦ a₂ x g C)
  have b₁' : ∀ {x x'} (f : x ⟶ x') B C, ((T.map (b₁.map f)).app B).app C ≫ (i₂ x' C).hom.app B =
      (i₂ x C).hom.app B ≫ ((T'.map (b₁.map f)).app B).app C := fun {x x'} f B C ↦
    congr_app (h₂.natTrans_ext (hT.second _ _) (hT'.second _ _)
      (η := ((flipFunctor _ _ _).map (T.map (b₁.map f))).app C ≫ (i₂ x' C).hom)
      (θ := (i₂ x C).hom ≫ ((flipFunctor _ _ _).map (T'.map (b₁.map f))).app C) fun y ↦ by
        rw [NatTrans.comp_app, NatTrans.comp_app, hi₂, hi₂]
        exact a₁ f y C) B
  have b₃' : ∀ x B {C C'} (e : C ⟶ C'), ((T.obj _).obj B).map e ≫ (i₂ x C').hom.app B =
      (i₂ x C).hom.app B ≫ ((T'.obj _).obj B).map e := fun x B {C C'} e ↦
    congr_app (h₂.natTrans_ext (hT.second _ _) (hT'.second _ _)
      (η := (T.obj (b₁.obj x)).flip.map e ≫ (i₂ x C').hom)
      (θ := (i₂ x C).hom ≫ (T'.obj (b₁.obj x)).flip.map e) fun y ↦ by
        rw [NatTrans.comp_app, NatTrans.comp_app, hi₂, hi₂]
        exact (i₁ x y).hom.naturality e) B
  -- the first variable
  choose i₃ hi₃ using fun B C ↦ h₁.exists_natIso (hT.first B C) (hT'.first B C)
    (NatIso.ofComponents (fun x ↦ (i₂ x C).app B) fun f ↦ b₁' f B C)
  refine ⟨NatIso.ofComponents (fun A ↦ NatIso.ofComponents (fun B ↦ NatIso.ofComponents
      (fun C ↦ (i₃ B C).app A) fun {C C'} e ↦ ?_) fun {B B'} g ↦ NatTrans.ext (funext fun C ↦ ?_))
      fun {A A'} f ↦ NatTrans.ext (funext fun B ↦ NatTrans.ext (funext fun C ↦
        (i₃ B C).hom.naturality f)), fun x y z ↦ ?_⟩
  · exact congr_app (h₁.natTrans_ext (hT.first _ _) (hT'.first _ _)
      (η := (T.flip.obj B).flip.map e ≫ (i₃ B C').hom)
      (θ := (i₃ B C).hom ≫ (T'.flip.obj B).flip.map e) fun x ↦ by
        rw [NatTrans.comp_app, NatTrans.comp_app, hi₃, hi₃]
        exact b₃' x B e) A
  · exact congr_app (h₁.natTrans_ext (hT.first _ _) (hT'.first _ _)
      (η := ((flipFunctor _ _ _).map (T.flip.map g)).app C ≫ (i₃ B' C).hom)
      (θ := (i₃ B C).hom ≫ ((flipFunctor _ _ _).map (T'.flip.map g)).app C) fun x ↦ by
        rw [NatTrans.comp_app, NatTrans.comp_app, hi₃, hi₃]
        exact (i₂ x C).hom.naturality g) A
  · change (i₃ (b₂.obj y) (b₃.obj z)).hom.app (b₁.obj x) = _
    rw [hi₃]
    change (i₂ x (b₃.obj z)).hom.app (b₂.obj y) = _
    rw [hi₂]
    change (i₁ x y).hom.app (b₃.obj z) = _
    rw [hi₁]
    rfl

end IsTransformationBase

section Composites

variable {A B C D X : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [Category.{v} B] [Preadditive B] [Linear k B] [Category.{v} C] [Preadditive C] [Linear k C]
  [Category.{v} D] [Preadditive D] [Linear k D] [Category.{v} X] [Preadditive X] [Linear k X]

/-- The left bracketing of two bifunctors is right exact linear in each variable. -/
theorem isRightExactTrilinear_comp₁₂ {F : A ⥤ B ⥤ X} {G : X ⥤ C ⥤ D}
    (hF : ∀ a, IsRightExactLinear k (F.obj a)) (hF' : ∀ b, IsRightExactLinear k (F.flip.obj b))
    (hG : ∀ x, IsRightExactLinear k (G.obj x)) (hG' : ∀ c, IsRightExactLinear k (G.flip.obj c)) :
    IsRightExactTrilinear k (bifunctorComp₁₂ F G) where
  first b c := (hF' b).comp (hG' c)
  second a c := (hF a).comp (hG' c)
  third a b := hG ((F.obj a).obj b)

/-- The right bracketing of two bifunctors is right exact linear in each variable. -/
theorem isRightExactTrilinear_comp₂₃ {F : A ⥤ X ⥤ D} {G : B ⥤ C ⥤ X}
    (hF : ∀ a, IsRightExactLinear k (F.obj a)) (hF' : ∀ x, IsRightExactLinear k (F.flip.obj x))
    (hG : ∀ b, IsRightExactLinear k (G.obj b)) (hG' : ∀ c, IsRightExactLinear k (G.flip.obj c)) :
    IsRightExactTrilinear k (bifunctorComp₂₃ F G) where
  first b c := hF' ((G.obj b).obj c)
  second a c := (hG' c).comp (hF a)
  third a b := (hG b).comp (hF a)

end Composites

end Canon
