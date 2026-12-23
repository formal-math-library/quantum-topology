/-
The free modules over the algebra of a de-equivariantization.
-/
import Canon.Lemmas.TensorCat.Gauging.CrossedBraiding
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Free modules and their relative tensor products

For an algebra `A` the free module on `X` is `A ⊗ X`, left adjoint to forgetting the action.  Over
the algebra of a central functor given by a braiding, the relative tensor product of any module
`M` with the free module on `Y` is `M ⊗ Y`, so the free module functor is monoidal.

## Main definitions

* `TensorCat.Gauging.freeMod`, `TensorCat.Gauging.freeAdj`: the functor and its adjunction.
* `TensorCat.Gauging.tensorFreeIso`: `M ⊗_A (A ⊗ Y) ≅ M ⊗ Y` in `D`.
* `TensorCat.Gauging.freeModMonoidal`: the monoidal structure of the functor.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj

universe v₁ u₁ u

namespace TensorCat.Gauging

section Free

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The action of `A` on `A ⊗ X` by multiplication. -/
@[implicit_reducible]
def freeModObj (X : C) : ModObj A (A ⊗ X) where
  smul := (α_ A A X).inv ≫ μ[A] ▷ X
  one_smul := by
    change η[A] ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X = (λ_ (A ⊗ X)).hom
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal
  mul_smul := by
    change μ[A] ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X =
      (α_ A A (A ⊗ X)).hom ≫ A ◁ ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc]
    monoidal

/-- The free module `A ⊗ X` as a functor of `X`. -/
def freeMod : C ⥤ Mod C A where
  obj X :=
    letI := freeModObj A X
    ⟨A ⊗ X⟩
  map {X Y} f :=
    letI := freeModObj A X
    letI := freeModObj A Y
    Mod.Hom.mk' (A ◁ f) (by
      change ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ A ◁ f = A ◁ A ◁ f ≫ (α_ A A Y).inv ≫ μ[A] ▷ Y
      rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc])
  map_id X := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_id A X)
  map_comp f g := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_comp A f g)

/-- The unit `X ⟶ A ⊗ X` of the free module. -/
def freeUnit (X : C) : X ⟶ ((freeMod A).obj X).X :=
  (λ_ X).inv ≫ η[A] ▷ X

/-- The unit of the free module is natural. -/
@[reassoc]
theorem freeUnit_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ freeUnit A Y = freeUnit A X ≫ ((freeMod A).map f).hom := by
  change f ≫ (λ_ Y).inv ≫ η[A] ▷ Y = ((λ_ X).inv ≫ η[A] ▷ X) ≫ A ◁ f
  rw [leftUnitor_inv_naturality_assoc, Category.assoc, whisker_exchange]

/-- Acting on the unit of the free module gives back the element. -/
theorem whiskerLeft_freeUnit_smul (X : C) :
    A ◁ freeUnit A X ≫ ModObj.smul (M := A) (X := ((freeMod A).obj X).X) =
      𝟙 ((freeMod A).obj X).X := by
  change A ◁ ((λ_ X).inv ≫ η[A] ▷ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X = 𝟙 (A ⊗ X)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
  monoidal

/-- Morphisms out of a free module are morphisms out of its generating object. -/
def freeHomEquiv (X : C) (M : Mod C A) : ((freeMod A).obj X ⟶ M) ≃ (X ⟶ M.X) where
  toFun φ := freeUnit A X ≫ φ.hom
  invFun f := Mod.Hom.mk' (A ◁ f ≫ ModObj.smul (M := A) (X := M.X)) (by
    change ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ A ◁ f ≫ ModObj.smul (M := A) (X := M.X) =
      A ◁ (A ◁ f ≫ ModObj.smul (M := A) (X := M.X)) ≫ ModObj.smul (M := A) (X := M.X)
    rw [Category.assoc, ← whisker_exchange_assoc, ModObj.mul_smul_self,
      ← associator_inv_naturality_right_assoc, Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc])
  left_inv φ := Mod.hom_ext _ _ (by
    have hφ : ModObj.smul (M := A) (X := ((freeMod A).obj X).X) ≫ φ.hom =
        A ◁ φ.hom ≫ ModObj.smul (M := A) (X := M.X) :=
      IsModHom.smul_hom (A := A) (f := φ.hom)
    change A ◁ (freeUnit A X ≫ φ.hom) ≫ ModObj.smul (M := A) (X := M.X) = φ.hom
    rw [MonoidalCategory.whiskerLeft_comp_assoc, ← hφ, ← Category.assoc]
    exact (congrArg (· ≫ φ.hom) (whiskerLeft_freeUnit_smul A X)).trans (Category.id_comp _))
  right_inv f := by
    change freeUnit A X ≫ A ◁ f ≫ ModObj.smul (M := A) (X := M.X) = f
    change ((λ_ X).inv ≫ η[A] ▷ X) ≫ A ◁ f ≫ ModObj.smul (M := A) (X := M.X) = f
    rw [Category.assoc, ← whisker_exchange_assoc, ModObj.one_smul_self,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The morphism of modules that extends `f` is acting on its values. -/
theorem freeHomEquiv_symm_hom {X : C} {M : Mod C A} (f : X ⟶ M.X) :
    ((freeHomEquiv A X M).symm f).hom = A ◁ f ≫ ModObj.smul (M := A) (X := M.X) :=
  rfl

/-- Morphisms of modules out of a free module are equal when they agree on the generating
object. -/
theorem free_hom_ext {X : C} {M : Mod C A} {φ ψ : (freeMod A).obj X ⟶ M}
    (h : freeUnit A X ≫ φ.hom = freeUnit A X ≫ ψ.hom) : φ = ψ :=
  (freeHomEquiv A X M).injective h

/-- The free module is left adjoint to forgetting the action. -/
def freeAdj : freeMod A ⊣ Mod.forget (D := C) A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv A
      homEquiv_naturality_left_symm := fun f g => Mod.hom_ext _ _ (by
        exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp A f g)).trans
          (Category.assoc _ _ _))
      homEquiv_naturality_right := fun f g => by
        change _ ≫ f.hom ≫ g.hom = (_ ≫ f.hom) ≫ g.hom
        exact (Category.assoc _ _ _).symm }

end Free

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  {T : CentralFunctor (Rep.FinDim k G) D}

variable (T) in
/-- The free modules over the algebra of `T`. -/
noncomputable abbrev freeModule : D ⥤ Mod D T.regularAlgebra.X :=
  freeMod T.regularAlgebra.X

variable (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)
  [IsCommMonObj T.regularAlgebra.X]
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  (h : T.IsRelativeTensor inferInstance inferInstance)

variable (T) in
/-- Acting on the left factor by the coefficient in the right one, `M ⊗ (A ⊗ Y) ⟶ M ⊗ Y`. -/
noncomputable def nu (M : Mod D T.regularAlgebra.X) (Y : D) :
    M.X ⊗ ((freeModule T).obj Y).X ⟶ M.X ⊗ Y :=
  (α_ M.X T.regularAlgebra.X Y).inv ≫ T.regularRightAction M ▷ Y

omit [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal] in
include hβ in
/-- The unit of the coefficient acts trivially. -/
theorem whiskerLeft_freeUnit_nu (M : Mod D T.regularAlgebra.X) (Y : D) :
    M.X ◁ freeUnit T.regularAlgebra.X Y ≫ nu T M Y = 𝟙 (M.X ⊗ Y) := by
  have h1 := (isRightAction_regularRightAction hβ M).act_one
  change M.X ◁ ((λ_ Y).inv ≫ η[T.regularAlgebra.X] ▷ Y) ≫
    (α_ M.X T.regularAlgebra.X Y).inv ≫ T.regularRightAction M ▷ Y = _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, h1]
  monoidal

omit [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal] in
include hβ in
/-- Acting by the coefficient is balanced. -/
theorem isBalanced_nu (M : Mod D T.regularAlgebra.X) (Y : D) :
    IsBalanced (T.regularRightAction M) (T.regularRightAction ((freeModule T).obj Y))
      (nu T M Y) := by
  have ha := (isRightAction_regularRightAction hβ M).act_mul
  unfold IsBalanced nu
  rw [← smul_eq hβ]
  change T.regularRightAction M ▷ (T.regularAlgebra.X ⊗ Y) ≫
      (α_ M.X T.regularAlgebra.X Y).inv ≫ T.regularRightAction M ▷ Y =
    (α_ M.X T.regularAlgebra.X (T.regularAlgebra.X ⊗ Y)).hom ≫
      M.X ◁ ((α_ T.regularAlgebra.X T.regularAlgebra.X Y).inv ≫ μ[T.regularAlgebra.X] ▷ Y) ≫
        (α_ M.X T.regularAlgebra.X Y).inv ≫ T.regularRightAction M ▷ Y
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, ha]
  monoidal

omit [IsCommMonObj T.regularAlgebra.X] in
include hβ h in
/-- The unit of the free factor identifies `M ⊗ Y` with the relative tensor product of `M` and
the free module on `Y`. -/
theorem nu_freeUnit_proj (M : Mod D T.regularAlgebra.X) (Y : D) :
    nu T M Y ≫ M.X ◁ freeUnit T.regularAlgebra.X Y ≫ proj T M ((freeModule T).obj Y) =
      proj T M ((freeModule T).obj Y) := by
  have hb := isBalanced_proj hβ h M ((freeModule T).obj Y)
  unfold IsBalanced at hb
  rw [← smul_eq hβ] at hb
  have h1 : (α_ M.X T.regularAlgebra.X Y).inv ≫ T.regularRightAction M ▷ Y ≫
      M.X ◁ freeUnit T.regularAlgebra.X Y ≫ proj T M ((freeModule T).obj Y) =
        M.X ◁ (T.regularAlgebra.X ◁ freeUnit T.regularAlgebra.X Y ≫
          ModObj.smul (M := T.regularAlgebra.X) (X := ((freeModule T).obj Y).X)) ≫
            proj T M ((freeModule T).obj Y) := by
    rw [← whisker_exchange_assoc, hb, associator_naturality_right_assoc, Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_comp]
    exact (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).trans (h1.trans ?_)
  erw [whiskerLeft_freeUnit_smul, MonoidalCategory.whiskerLeft_id]
  exact Category.id_comp _

/-- The relative tensor product of a module with a free module, in `D`. -/
noncomputable def tensorFreeIso (M : Mod D T.regularAlgebra.X) (Y : D) :
    M.X ⊗ Y ≅ (M ⊗ (freeModule T).obj Y).X where
  hom := M.X ◁ freeUnit T.regularAlgebra.X Y ≫ proj T M ((freeModule T).obj Y)
  inv := (exists_proj_desc hβ h M _ (isBalanced_nu hβ M Y)).choose
  hom_inv_id := by
    rw [Category.assoc, (exists_proj_desc hβ h M _ (isBalanced_nu hβ M Y)).choose_spec,
      whiskerLeft_freeUnit_nu hβ]
  inv_hom_id := proj_hom_ext h M _ (by
    rw [reassoc_of% (exists_proj_desc hβ h M _ (isBalanced_nu hβ M Y)).choose_spec,
      nu_freeUnit_proj hβ h, Category.comp_id])

variable (T) in
/-- The comparison `A ⊗ (X ⊗ Y) ⟶ (A ⊗ X) ⊗_A (A ⊗ Y)`. -/
noncomputable def freeDelta (X Y : D) :
    (freeModule T).obj (X ⊗ Y) ⟶ (freeModule T).obj X ⊗ (freeModule T).obj Y :=
  (freeHomEquiv _ _ _).symm
    ((freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) ≫
      proj T ((freeModule T).obj X) ((freeModule T).obj Y))

include h in
omit [BraidedCategory D] [IsCommMonObj T.regularAlgebra.X] in
/-- The comparison is the inclusion of `(A ⊗ X) ⊗ Y`. -/
theorem freeDelta_hom (X Y : D) :
    (freeDelta T X Y).hom =
      (α_ T.regularAlgebra.X X Y).inv ≫
        ((freeModule T).obj X).X ◁ freeUnit T.regularAlgebra.X Y ≫
          proj T ((freeModule T).obj X) ((freeModule T).obj Y) := by
  have hs : T.regularAlgebra.X ◁ proj T ((freeModule T).obj X) ((freeModule T).obj Y) ≫
      ModObj.smul (M := T.regularAlgebra.X)
        (X := ((freeModule T).obj X ⊗ (freeModule T).obj Y).X) =
      (α_ T.regularAlgebra.X ((freeModule T).obj X).X ((freeModule T).obj Y).X).inv ≫
        ModObj.smul (M := T.regularAlgebra.X) (X := ((freeModule T).obj X).X) ▷
          ((freeModule T).obj Y).X ≫ proj T ((freeModule T).obj X) ((freeModule T).obj Y) :=
    h.2.1 _ _
  change T.regularAlgebra.X ◁ ((freeUnit T.regularAlgebra.X X ⊗ₘ
    freeUnit T.regularAlgebra.X Y) ≫
      proj T ((freeModule T).obj X) ((freeModule T).obj Y)) ≫ _ = _
  rw [MonoidalCategory.whiskerLeft_comp_assoc, hs]
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_freeUnit_smul]
  erw [id_whiskerRight, Category.id_comp]
  rfl

/-- A morphism of modules is invertible when its underlying morphism is. -/
theorem isIso_of_isIso_hom {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A : C}
    [MonObj A] {M N : Mod C A} (f : M ⟶ N) [IsIso f.hom] : IsIso f :=
  haveI : IsModHom A (asIso f.hom).hom := inferInstanceAs (IsModHom A f.hom)
  ⟨⟨(asIso f.hom).inv⟩, Mod.hom_ext _ _ (IsIso.hom_inv_id _),
    Mod.hom_ext _ _ (IsIso.inv_hom_id _)⟩

include hβ h in
/-- The comparison is an isomorphism. -/
theorem isIso_freeDelta (X Y : D) : IsIso (freeDelta T X Y) := by
  have : IsIso (freeDelta T X Y).hom := by
    rw [freeDelta_hom h]
    exact ((α_ T.regularAlgebra.X X Y).symm ≪≫
      tensorFreeIso hβ h ((freeModule T).obj X) Y).isIso_hom
  exact isIso_of_isIso_hom _

variable (T) in
/-- The free module functor is oplax monoidal, as a left adjoint of a lax monoidal functor. -/
@[instance_reducible]
noncomputable def freeModOplaxMonoidal : (freeModule T).OplaxMonoidal :=
  (freeAdj T.regularAlgebra.X).leftAdjointOplaxMonoidal

open Functor.OplaxMonoidal in
omit [BraidedCategory D] [IsCommMonObj T.regularAlgebra.X] in
/-- The oplax comparison is the one on the generating objects. -/
theorem freeModOplax_delta (X Y : D) :
    letI := freeModOplaxMonoidal T
    δ (freeModule T) X Y = freeDelta T X Y := by
  refine Mod.hom_ext _ _ ?_
  change T.regularAlgebra.X ◁ (((freeUnit T.regularAlgebra.X X ≫ 𝟙 _) ⊗ₘ
      (freeUnit T.regularAlgebra.X Y ≫ 𝟙 _)) ≫
        proj T ((freeModule T).obj X) ((freeModule T).obj Y)) ≫
      T.regularAlgebra.X ◁ 𝟙 _ ≫ ModObj.smul (M := T.regularAlgebra.X)
        (X := ((freeModule T).obj X ⊗ (freeModule T).obj Y).X) =
    T.regularAlgebra.X ◁ ((freeUnit T.regularAlgebra.X X ⊗ₘ
      freeUnit T.regularAlgebra.X Y) ≫
        proj T ((freeModule T).obj X) ((freeModule T).obj Y)) ≫ _
  rw [Category.comp_id, Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

include h in
omit [BraidedCategory D] [IsCommMonObj T.regularAlgebra.X] in
/-- The oplax unit comparison is an isomorphism. -/
theorem isIso_freeModOplax_eta :
    letI := freeModOplaxMonoidal T
    IsIso (Functor.OplaxMonoidal.η (freeModule T)) := by
  let _ := freeModOplaxMonoidal T
  obtain ⟨u, hu⟩ := h.1
  have e : (Functor.OplaxMonoidal.η (freeModule T)).hom =
      (ρ_ T.regularAlgebra.X).hom ≫ u.hom.hom := by
    have hs : μ[T.regularAlgebra.X] ≫ u.hom.hom =
        T.regularAlgebra.X ◁ u.hom.hom ≫ ModObj.smul (M := T.regularAlgebra.X)
          (X := (𝟙_ (Mod D T.regularAlgebra.X)).X) :=
      IsModHom.smul_hom (A := T.regularAlgebra.X) (f := u.hom.hom)
    change T.regularAlgebra.X ◁ Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) ≫
      T.regularAlgebra.X ◁ 𝟙 _ ≫ _ = _
    erw [hu, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      MonoidalCategory.whiskerLeft_comp_assoc, ← hs, MonObj.mul_one_assoc]
  have : IsIso u.hom.hom := inferInstanceAs (IsIso ((Mod.forget (D := D) _).map u.hom))
  have : IsIso (Functor.OplaxMonoidal.η (freeModule T)).hom := by
    rw [e]; exact IsIso.comp_isIso' (ρ_ T.regularAlgebra.X).isIso_hom ‹_›
  exact isIso_of_isIso_hom _

/-- The free module functor is monoidal: `(A ⊗ X) ⊗_A (A ⊗ Y) ≅ A ⊗ (X ⊗ Y)`. -/
@[instance_reducible]
noncomputable def freeModMonoidal : (freeModule T).Monoidal :=
  letI := freeModOplaxMonoidal T
  haveI := isIso_freeModOplax_eta h
  haveI : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ (freeModule T) X Y) := fun X Y => by
    rw [freeModOplax_delta]; exact isIso_freeDelta hβ h X Y
  (Functor.CoreMonoidal.ofOplaxMonoidal (freeModule T)).toMonoidal

end TensorCat.Gauging
