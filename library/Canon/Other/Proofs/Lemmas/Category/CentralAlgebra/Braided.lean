import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Basic

/-!
# Free modules over a commutative algebra in a braided category

A commutative algebra `A` in a braided category `Q` is central when `Q` braids past it by the
inverse braiding. Then the braiding of `Q` is natural in its second argument for all module maps,
and in its first argument as soon as it is followed by a map absorbing the double braiding with
`A`: these are the maps between local modules.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Canon

universe v u

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q]

namespace CentralAlgebra

/-- The inverse braiding, as a half-braiding. -/
def inverseBraidingHalf (X : Q) : HalfBraiding X where
  β U := (β_ U X).symm
  monoidal U U' := by simp
  naturality {U U'} f := by
    rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi (β_ U X).hom,
      ← BraidedCategory.braiding_naturality_left_assoc]
    simp

/-- An object of a braided category, central by the inverse braiding. -/
abbrev centralOf (X : Q) : Center Q :=
  ⟨X, inverseBraidingHalf X⟩

/-- The crossing of `inverseBraidingHalf` is the inverse braiding. -/
@[simp]
theorem inverseBraidingHalf_β (X U : Q) : (inverseBraidingHalf X).β U = (β_ U X).symm :=
  rfl

variable (A : Q) [MonObj A]

instance : MonObj (centralOf A) where
  one := ⟨η, fun U => by
    have h : η ▷ U ≫ (β_ U A).inv = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ η := by
      rw [← cancel_mono (β_ U A).hom]
      simp [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    rw [Center.tensorUnit_β]
    exact h.trans (Category.assoc _ _ _).symm⟩
  mul := ⟨μ, fun U => by
    have h : μ ▷ U ≫ (β_ U A).inv = (α_ A A U).hom ≫ A ◁ (β_ U A).inv ≫ (α_ A U A).inv ≫
        (β_ U A).inv ▷ A ≫ (α_ U A A).hom ≫ U ◁ μ := by
      rw [← cancel_mono (β_ U A).hom]
      simp [BraidedCategory.braiding_naturality_right]
    rw [Center.tensor_β]
    exact h.trans (by simp)⟩
  one_mul := Center.ext _ _ (MonObj.one_mul A)
  mul_one := Center.ext _ _ (MonObj.mul_one A)
  mul_assoc := Center.ext _ _ (MonObj.mul_assoc A)

instance [IsCommMonObj A] : IsCommMonObj (centralOf A) where
  mul_comm := Center.ext _ _ (IsCommMonObj.mul_comm' A)

end CentralAlgebra

namespace FreeModule

open CentralAlgebra

variable {A : Q} [MonObj A] [IsCommMonObj A]

/-- The braiding of the generators, as an isomorphism of free modules. -/
def braid (X Y : FreeModule (centralOf A)) : X ⊗ Y ≅ Y ⊗ X :=
  (free (centralOf A)).mapIso (β_ X.of Y.of)

omit [IsCommMonObj A] in
/-- The braiding of the generators, in `Q`. -/
@[simp]
theorem braid_hom_map (X Y : FreeModule (centralOf A)) :
    (braid X Y).hom.map = (β_ X.of Y.of).hom ▷ A :=
  rfl

omit [IsCommMonObj A] in
/-- The braiding of free modules is natural in its second argument. -/
@[reassoc]
theorem braid_naturality_right (X : FreeModule (centralOf A)) {Y Z : FreeModule (centralOf A)}
    (f : Y ⟶ Z) : X ◁ f ≫ (braid X Z).hom = (braid X Y).hom ≫ f ▷ X := by
  refine hom_ext ?_
  simp only [comp_map, whiskerLeft_map, whiskerRight_map, braid_hom_map, tensor_of, swap,
    Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
    Iso.symm_inv]
  have h := BraidedCategory.braiding_naturality_right X.of f.map
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom] at h
  rw [← cancel_mono ((α_ Z.of X.of A).hom ≫ Z.of ◁ (β_ X.of A).hom ≫ (α_ Z.of A X.of).inv),
    ← cancel_epi (α_ X.of Y.of A).inv]
  simpa using h

/-- A module map absorbs the double braiding with `A` when precomposing with that of its source
does not change it, as for the maps out of a local module. -/
def AbsorbsMonodromy {X Y : FreeModule (centralOf A)} (f : X ⟶ Y) : Prop :=
  ((β_ X.of A).hom ≫ (β_ A X.of).hom) ≫ f.map = f.map

omit [IsCommMonObj A] in
/-- Absorbing maps stay so after composition. -/
theorem AbsorbsMonodromy.comp {X Y Z : FreeModule (centralOf A)} {f : X ⟶ Y}
    (hf : AbsorbsMonodromy f) (g : Y ⟶ Z) : AbsorbsMonodromy (f ≫ g) := by
  simp only [AbsorbsMonodromy, comp_map] at hf ⊢
  rw [← Category.assoc, hf]

omit [IsCommMonObj A] in
/-- The braiding of free modules is natural in its first argument before a map that absorbs the
double braiding with `A`. -/
theorem braid_naturality_left {X X' Z Z' : FreeModule (centralOf A)} (f : X ⟶ X') {p : Z ⟶ Z'}
    (hp : AbsorbsMonodromy p) :
    f ▷ Z ≫ (braid X' Z).hom ≫ p ▷ X' = (braid X Z).hom ≫ Z ◁ f ≫ p ▷ X' := by
  obtain ⟨f₀, rfl⟩ := (homEquiv X X').symm.surjective f
  set w := (α_ X'.of A Z.of).hom
  have e₁ : (homEquiv X X').symm f₀ ▷ Z ≫ (braid X' Z).hom =
      extend (f₀ ▷ Z.of ≫ w ≫ X'.of ◁ (β_ Z.of A).inv ≫ (α_ X'.of Z.of A).inv ≫
        (β_ X'.of Z.of).hom ▷ A) := by
    change whiskerRightHom (extend f₀) Z.of ≫ (braid X' Z).hom = _
    rw [whiskerRightHom_extend, extend_comp]
    refine hom_ext ?_
    simp [w, swap]
  have e₂ : (braid X Z).hom ≫ Z ◁ (homEquiv X X').symm f₀ =
      extend (f₀ ▷ Z.of ≫ w ≫ X'.of ◁ (β_ A Z.of).hom ≫ (α_ X'.of Z.of A).inv ≫
        (β_ X'.of Z.of).hom ▷ A) := by
    have hb : (braid X Z).hom = extend (X := X ⊗ Z) (Y := Z ⊗ X)
        ((β_ X.of Z.of).hom ≫ (ρ_ (Z.of ⊗ X.of)).inv ≫ (Z.of ⊗ X.of) ◁ η[A]) := by
      apply (homEquiv _ _).injective
      rw [homEquiv_apply, homEquiv_apply, restrict_extend]
      simp only [restrict, braid_hom_map, tensor_of]
      change (ρ_ _).inv ≫ (X.of ⊗ Z.of) ◁ η[A] ≫ (β_ X.of Z.of).hom ▷ A = _
      rw [whisker_exchange]
      simp
    change (braid X Z).hom ≫ whiskerLeftHom Z.of (extend f₀) = _
    rw [whiskerLeftHom_extend, hb, extend_comp]
    congr 1
    simp only [extend_map]
    change ((β_ X.of Z.of).hom ≫ (ρ_ (Z.of ⊗ X.of)).inv ≫ (Z.of ⊗ X.of) ◁ η[A]) ≫
      (Z.of ◁ f₀ ≫ (α_ Z.of X'.of A).inv) ▷ A ≫ (α_ (Z.of ⊗ X'.of) A A).hom ≫
        (Z.of ⊗ X'.of) ◁ μ[A] = _
    rw [Category.assoc, Category.assoc, whisker_exchange_assoc]
    calc _ = (β_ X.of Z.of).hom ≫ Z.of ◁ f₀ ⊗≫ (Z.of ⊗ X'.of) ◁ (A ◁ η[A] ≫ μ[A]) ⊗≫ 𝟙 _ := by
          monoidal
      _ = ((β_ X.of Z.of).hom ≫ Z.of ◁ f₀) ⊗≫ 𝟙 ((Z.of ⊗ X'.of) ⊗ A) := by
          rw [MonObj.mul_one]; monoidal
      _ = _ := by
          rw [← BraidedCategory.braiding_naturality_left,
            BraidedCategory.braiding_tensor_left_hom]
          simp [w]; monoidal
  rw [reassoc_of% e₁, reassoc_of% e₂, extend_comp, extend_comp]
  congr 1
  simp only [whiskerRight_map, swap, inverseBraidingHalf_β, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq]
  have hk : (β_ A Z.of).hom ≫ p.map = (β_ Z.of A).inv ≫ p.map := by
    conv_rhs => rw [← hp]
    simp
  have hn (g : A ⊗ Z.of ⟶ Z.of ⊗ A) : X'.of ◁ g ≫ (α_ X'.of Z.of A).inv ≫
      (β_ X'.of Z.of).hom ▷ A ≫ (α_ Z.of X'.of A).hom ≫ Z.of ◁ (β_ X'.of A).hom ≫
        (α_ Z.of A X'.of).inv ≫ p.map ▷ X'.of =
      X'.of ◁ (g ≫ p.map) ≫ (β_ X'.of (Z'.of ⊗ A)).hom := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp
  simp only [Category.assoc]
  rw [reassoc_of% hn, reassoc_of% hn, hk]

end FreeModule

end Canon
