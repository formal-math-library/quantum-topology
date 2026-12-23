/-
Modules over the algebra of a central functor given by a braiding, as right modules.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.Lemmas.TensorCat.Gauging.CrossedDescent

/-!
# Right actions of the modules of a de-equivariantization

Let `T` be a central functor from the representations of a finite group to a braided category
`D` whose half-braidings at the regular algebra `A` are braidings of `D`, as for the central
functor of a braided functor.  A left `A`-module is a right one by the inverse braiding; the
translations precompose the right action; the action on a relative tensor product is through the
second factor; and the projections are balanced.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open CategoryTheory.Limits

universe v₁ u₁ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  {T : CentralFunctor (Rep.FinDim k G) D}
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)

include hβ in
/-- The right action of a module is the inverse braiding followed by its action. -/
theorem regularRightAction_eq (M : Mod D T.regularAlgebra.X) :
    T.regularRightAction M =
      (β_ T.regularAlgebra.X M.X).inv ≫ ModObj.smul (M := T.regularAlgebra.X) (X := M.X) := by
  rw [CentralFunctor.regularRightAction, hβ]

include hβ in
/-- The action of a module is the braiding followed by its right action. -/
theorem smul_eq (M : Mod D T.regularAlgebra.X) :
    ModObj.smul (M := T.regularAlgebra.X) (X := M.X) =
      (β_ T.regularAlgebra.X M.X).hom ≫ T.regularRightAction M := by
  rw [regularRightAction_eq hβ, Iso.hom_inv_id_assoc]

omit [Finite G] in
/-- A left action of a commutative algebra becomes a right one by the inverse braiding. -/
theorem isRightAction_braiding_inv {A M : D} [MonObj A] [IsCommMonObj A] (l : A ⊗ M ⟶ M)
    (h1 : η[A] ▷ M ≫ l = (λ_ M).hom)
    (h2 : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) : IsRightAction ((β_ A M).inv ≫ l) := by
  have h3 : μ[A] = (β_ A A).inv ≫ μ[A] := by
    rw [Iso.eq_inv_comp, IsCommMonObj.mul_comm]
  constructor
  · rw [← Category.assoc, braiding_inv_naturality_right, Category.assoc, h1,
      braiding_inv_tensorUnit_left]
    simp
  · conv_lhs => rw [h3]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← Category.assoc (M ◁ μ[A]), braiding_inv_naturality_right, Category.assoc, h2,
      ← Category.assoc (l ▷ A), braiding_inv_naturality_left, Category.assoc,
      ← Category.assoc ((β_ A M).inv ▷ A), braiding_inv_naturality_left]
    simp [braiding_tensor_left_inv, braiding_tensor_right_inv]

include hβ in
/-- The right action of a module over a commutative algebra is unital and associative. -/
theorem isRightAction_regularRightAction [IsCommMonObj T.regularAlgebra.X]
    (M : Mod D T.regularAlgebra.X) : IsRightAction (T.regularRightAction M) := by
  rw [regularRightAction_eq hβ]
  exact isRightAction_braiding_inv _ (ModObj.one_smul (M := T.regularAlgebra.X) M.X)
    (ModObj.mul_smul (M := T.regularAlgebra.X) M.X)

/-- The right action after a translation precomposes the translation of the algebra. -/
theorem regularRightAction_translationFunctor
    (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X) (g : G)
    (M : Mod D T.regularAlgebra.X) :
    T.regularRightAction ((T.translationFunctor g).obj M) =
      M.X ◁ (T.regularTranslation g⁻¹).hom ≫ T.regularRightAction M := by
  rw [regularRightAction_eq hβ, regularRightAction_eq hβ, ← Category.assoc (_ ◁ _),
    braiding_inv_naturality_right, Category.assoc]
  rfl

include hβ in
/-- A morphism of modules commutes with the right actions. -/
theorem regularRightAction_naturality {M N : Mod D T.regularAlgebra.X} (f : M ⟶ N) :
    T.regularRightAction M ≫ f.hom =
      f.hom ▷ T.regularAlgebra.X ≫ T.regularRightAction N := by
  have h : ModObj.smul (M := T.regularAlgebra.X) (X := M.X) ≫ f.hom =
      T.regularAlgebra.X ◁ f.hom ≫ ModObj.smul (M := T.regularAlgebra.X) (X := N.X) :=
    IsModHom.smul_hom (A := T.regularAlgebra.X) (f := f.hom)
  rw [regularRightAction_eq hβ, regularRightAction_eq hβ, Category.assoc, h,
    ← Category.assoc (f.hom ▷ _), braiding_inv_naturality_left, Category.assoc]

include hβ in
/-- A morphism of underlying objects that commutes with the right actions is a morphism of
modules. -/
theorem smul_comp_of_regularRightAction {M N : Mod D T.regularAlgebra.X} (f : M.X ⟶ N.X)
    (h : T.regularRightAction M ≫ f = f ▷ T.regularAlgebra.X ≫ T.regularRightAction N) :
    ModObj.smul (M := T.regularAlgebra.X) (X := M.X) ≫ f =
      T.regularAlgebra.X ◁ f ≫ ModObj.smul (M := T.regularAlgebra.X) (X := N.X) := by
  rw [smul_eq hβ, smul_eq hβ, Category.assoc, h, braiding_naturality_right_assoc]

include hβ in
/-- The twist of a module by `σ` says that its action after the double braiding is its action
after `σ`. -/
theorem isTwisted_regularRightAction_iff (σ : T.regularAlgebra.X ⟶ T.regularAlgebra.X)
    (M : Mod D T.regularAlgebra.X) :
    IsTwisted σ (T.regularRightAction M) ↔
      (β_ T.regularAlgebra.X M.X).hom ≫ (β_ M.X T.regularAlgebra.X).hom ≫
          ModObj.smul (M := T.regularAlgebra.X) (X := M.X) =
        σ ▷ M.X ≫ ModObj.smul (M := T.regularAlgebra.X) (X := M.X) := by
  have hl : monodromyAct (T.regularRightAction M) =
      (β_ M.X T.regularAlgebra.X).hom ≫ ModObj.smul (M := T.regularAlgebra.X) (X := M.X) := by
    rw [smul_eq hβ, monodromyAct, Pivotal.monodromy, Category.assoc]
  rw [IsTwisted, hl, ← cancel_epi (β_ T.regularAlgebra.X M.X).hom,
    ← braiding_naturality_left_assoc, ← smul_eq hβ]

section Projection

variable [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]

variable (T) in
/-- The projection `M ⊗ N ⟶ M ⊗_A N`, between the underlying objects. -/
def proj (M N : Mod D T.regularAlgebra.X) : M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X) M N

omit [BraidedCategory D] in
/-- The projections are natural in morphisms of modules. -/
theorem proj_naturality {M M' N N' : Mod D T.regularAlgebra.X} (f : M ⟶ M') (f' : N ⟶ N') :
    (f.hom ⊗ₘ f'.hom) ≫ proj T M' N' = proj T M N ≫ (f ⊗ₘ f').hom :=
  Functor.LaxMonoidal.μ_natural (Mod.forget (D := D) T.regularAlgebra.X) f f'

omit [BraidedCategory D] in
/-- The projections are compatible with the associators. -/
theorem proj_associativity (M N P : Mod D T.regularAlgebra.X) :
    proj T M N ▷ P.X ≫ proj T (M ⊗ N) P ≫ (α_ M N P).hom.hom =
      (α_ M.X N.X P.X).hom ≫ M.X ◁ proj T N P ≫ proj T M (N ⊗ P) :=
  Functor.LaxMonoidal.associativity (Mod.forget (D := D) T.regularAlgebra.X) M N P

variable (h : T.IsRelativeTensor inferInstance inferInstance) (M N : Mod D T.regularAlgebra.X)

include hβ h in
/-- The projection to a relative tensor product is balanced. -/
theorem isBalanced_proj :
    IsBalanced (T.regularRightAction M) (T.regularRightAction N) (proj T M N) := by
  obtain ⟨w, -⟩ := h.2.2 M N
  unfold IsBalanced
  rw [← smul_eq hβ]
  exact w.trans (Category.assoc _ _ _)

omit [BraidedCategory D] in
include h in
/-- Two morphisms out of a relative tensor product that agree after the projection are equal. -/
theorem proj_hom_ext {X : D} {f f' : (M ⊗ N).X ⟶ X}
    (e : proj T M N ≫ f = proj T M N ≫ f') : f = f' := by
  obtain ⟨w, ⟨hc⟩⟩ := h.2.2 M N
  exact Cofork.IsColimit.hom_ext hc e

include hβ h in
/-- A balanced morphism factors through the projection. -/
theorem exists_proj_desc {X : D} {f : M.X ⊗ N.X ⟶ X}
    (hf : IsBalanced (T.regularRightAction M) (T.regularRightAction N) f) :
    ∃ f' : (M ⊗ N).X ⟶ X, proj T M N ≫ f' = f := by
  obtain ⟨w, ⟨hc⟩⟩ := h.2.2 M N
  unfold IsBalanced at hf
  rw [← smul_eq hβ] at hf
  exact ⟨Cofork.IsColimit.desc hc f (hf.trans (Category.assoc _ _ _).symm),
    Cofork.IsColimit.π_desc' hc _ _⟩

include hβ h in
/-- The right action on a relative tensor product is that of the second factor. -/
theorem proj_regularRightAction :
    proj T M N ▷ T.regularAlgebra.X ≫ T.regularRightAction (M ⊗ N) =
      (α_ M.X N.X T.regularAlgebra.X).hom ≫ M.X ◁ T.regularRightAction N ≫ proj T M N := by
  have hb : T.regularRightAction M ▷ N.X ≫ proj T M N =
      (α_ M.X T.regularAlgebra.X N.X).hom ≫
        M.X ◁ ((β_ T.regularAlgebra.X N.X).hom ≫ T.regularRightAction N) ≫ proj T M N :=
    isBalanced_proj hβ h M N
  have hs : T.regularAlgebra.X ◁ proj T M N ≫
      ModObj.smul (M := T.regularAlgebra.X) (X := (M ⊗ N).X) =
        (α_ T.regularAlgebra.X M.X N.X).inv ≫
          ModObj.smul (M := T.regularAlgebra.X) (X := M.X) ▷ N.X ≫ proj T M N :=
    h.2.1 M N
  rw [regularRightAction_eq hβ, ← Category.assoc, braiding_inv_naturality_left, Category.assoc, hs,
    smul_eq hβ M, comp_whiskerRight, Category.assoc, hb, braiding_tensor_right_inv]
  simp

end Projection

end TensorCat.Gauging
