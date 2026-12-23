import Canon.Lemmas.Links3.Proofs.TensorCat.BimoduleAdjunctions
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleTransport
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAdjointBimoduleFunctor

/-!
# Right adjoints and quasi-inverses of bimodule functors

The proofs make a right adjoint of a bimodule functor, with invertible comparisons, into a bimodule
functor, and likewise the quasi-inverse of an equivalence.  In the official bicategory of finite
bimodule categories these 1-morphisms are a right adjoint and an inverse.

## Main definition

* `Published3.Links.RightAdjoints.adjunction`: the adjunction of bimodule functors.

## Main results

* `Published3.Links.RightAdjoints.exists_adjunction`: the right adjoint.
* `Published3.Links.RightAdjoints.exists_equivalence`: the quasi-inverse.
-/

universe w v u

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

namespace Published3.Links.RightAdjoints

section General

open Canon

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [MonoidalRightAction D N] [BimoduleCategory k C D N]
  (S : BimoduleFunctor k C D M N) {R : N ⥤ M} (adj : S.toFunctor ⊣ R)
  (hR : IsRightExactLinear k R) (hl : ∀ (c : C) (n : N), IsIso (rightAdjointμ adj c n))
  (hr : ∀ n d, IsIso (BimoduleFunctor.rightAdjointμᵣ S adj n d))

/-- The unit of the adjunction is compatible with the left actions. -/
theorem unit_left (c : C) (m : M) {u : m ⟶ R.obj (S.toFunctor.obj m)} (hu : u = adj.unit.app m)
    {u' : c ⊙ₗ m ⟶ R.obj (S.toFunctor.obj (c ⊙ₗ m))} (hu' : u' = adj.unit.app (c ⊙ₗ m)) :
    c ⊴ₗ u ≫ rightAdjointμ adj c (S.toFunctor.obj m) ≫ R.map (μₗ S.toFunctor c m) = u' := by
  have h : S.toFunctor.map u ≫ adj.counit.app (S.toFunctor.obj m) = 𝟙 _ :=
    hu ▸ adj.left_triangle_components m
  have h' : S.toFunctor.map u' ≫ adj.counit.app _ = 𝟙 _ :=
    hu' ▸ adj.left_triangle_components (c ⊙ₗ m)
  refine (adj.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.counit_naturality, map_rightAdjointμ_assoc]
  rw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc, h, h']
  simp

/-- The unit of the adjunction is compatible with the right actions. -/
theorem unit_right (m : M) (d : D) {u : m ⟶ R.obj (S.toFunctor.obj m)} (hu : u = adj.unit.app m)
    {u' : m ⊙ᵣ d ⟶ R.obj (S.toFunctor.obj (m ⊙ᵣ d))} (hu' : u' = adj.unit.app (m ⊙ᵣ d)) :
    u ⊵ᵣ d ≫ BimoduleFunctor.rightAdjointμᵣ S adj (S.toFunctor.obj m) d ≫
      R.map (μᵣ S.toFunctor m d) = u' := by
  have h : S.toFunctor.map u ≫ adj.counit.app (S.toFunctor.obj m) = 𝟙 _ :=
    hu ▸ adj.left_triangle_components m
  have h' : S.toFunctor.map u' ≫ adj.counit.app _ = 𝟙 _ :=
    hu' ▸ adj.left_triangle_components (m ⊙ᵣ d)
  refine (adj.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.counit_naturality, BimoduleFunctor.map_rightAdjointμᵣ_assoc]
  rw [δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc, h, h']
  simp

/-- The counit of the adjunction is compatible with the left actions. -/
theorem counit_left (c : C) (n : N) :
    μₗ S.toFunctor c (R.obj n) ≫ S.toFunctor.map (rightAdjointμ adj c n) ≫
      adj.counit.app (c ⊙ₗ n) = c ⊴ₗ adj.counit.app n := by
  rw [map_rightAdjointμ]
  simp

/-- The counit of the adjunction is compatible with the right actions. -/
theorem counit_right (n : N) (d : D) :
    μᵣ S.toFunctor (R.obj n) d ≫ S.toFunctor.map (BimoduleFunctor.rightAdjointμᵣ S adj n d) ≫
      adj.counit.app (n ⊙ᵣ d) = adj.counit.app n ⊵ᵣ d := by
  rw [BimoduleFunctor.map_rightAdjointμᵣ]
  simp

/-- The right adjoint of a bimodule functor is right adjoint to it as a bimodule functor. -/
noncomputable def adjunction : BimoduleFunctorAdjunction S (S.rightAdjoint adj hR hl hr) where
  adj := adj
  unit :=
    { toNatTrans := adj.unit
      left_comm c m := (Category.id_comp _).trans (unit_left S adj c m rfl rfl).symm
      right_comm m d := (Category.id_comp _).trans (unit_right S adj m d rfl rfl).symm }
  counit :=
    { toNatTrans := adj.counit
      left_comm c n := (Category.assoc _ _ _).trans
        ((counit_left S adj c n).trans (Category.comp_id _).symm)
      right_comm n d := (Category.assoc _ _ _).trans
        ((counit_right S adj n d).trans (Category.comp_id _).symm) }
  unit_toNatTrans := rfl
  counit_toNatTrans := rfl

end General

open TensorCat BimoduleFunctors BimoduleAdjunctions

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}
  (F : M ⟶ N)

/-- **The right adjoint** of a bimodule functor is a right adjoint in the bicategory of finite
bimodule categories, with the given unit and counit. -/
theorem exists_adjunction {R : N.carrier ⥤ M.carrier} (adj : (functorEquiv F).toFunctor ⊣ R)
    (hR : Canon.IsRightExactLinear k R)
    (hl : ∀ (c : C.carrier) (n : N.carrier), IsIso (Canon.rightAdjointμ adj c n))
    (hr : ∀ n d, IsIso ((functorEquiv F).rightAdjointμᵣ adj n d)) :
    ∃ a : Bicategory.Adjunction F
        (functorEquiv.symm ((functorEquiv F).rightAdjoint adj hR hl hr)),
      a.unit.1 = adj.unit ∧ a.counit.1 = adj.counit :=
  ⟨(adjunctionEquiv _ _).symm (adjunction (functorEquiv F) adj hR hl hr), rfl, rfl⟩

/-- **The quasi-inverse** of an equivalence of bimodule categories is an inverse in the bicategory
of finite bimodule categories. -/
theorem exists_equivalence [(functorEquiv F).toFunctor.IsEquivalence]
    (hR : Canon.IsRightExactLinear k (functorEquiv F).toFunctor.inv) :
    ∃ e : Bicategory.Equivalence M N,
      e.hom = F ∧ e.inv = functorEquiv.symm ((functorEquiv F).quasiInverse hR) := by
  let A := (functorEquiv F).toFunctor.asEquivalence
  let a := adjunction (functorEquiv F) A.toAdjunction hR (functorEquiv F).isIso_rightAdjointμ.1
    (functorEquiv F).isIso_rightAdjointμ.2
  obtain ⟨η⟩ := (FinBimodCat.nonempty_iso_toOtherFunctor_iff (f := 𝟙 M)
    (g := F ≫ functorEquiv.symm ((functorEquiv F).quasiInverse hR))).1
      ⟨Canon.BimoduleFunctor.isoOfNatIso A.unitIso a.unit.left_comm a.unit.right_comm⟩
  obtain ⟨ε⟩ := (FinBimodCat.nonempty_iso_toOtherFunctor_iff
    (f := functorEquiv.symm ((functorEquiv F).quasiInverse hR) ≫ F) (g := 𝟙 N)).1
      ⟨Canon.BimoduleFunctor.isoOfNatIso A.counitIso a.counit.left_comm a.counit.right_comm⟩
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl, rfl⟩

end Published3.Links.RightAdjoints
