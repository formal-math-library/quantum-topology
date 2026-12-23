import Canon.Lemmas.LambdaLattice.Associated.Basic
import Canon.Lemmas.Links5.Proofs.LambdaLattice.FirstFactor
import Canon.Other.Proofs.Subfactor.FusionTriple
import Canon.TensorCat.ModuleCategory

/-!
# Standard solutions for a unitary action
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [DaggerCategory M]

/-- The adjoints of a unitary structure on `C` and `M` are the daggers of the two categories. -/
structure HasDaggers (U : Canon.UnitaryModuleStructure C M) : Prop where
  dagger_eq {c c' : C} (f : c ⟶ c') : U.dagger f = dagger f
  moduleDagger_eq {m m' : M} (f : m ⟶ m') : U.moduleDagger f = dagger f

namespace HasDaggers

variable {U : Canon.UnitaryModuleStructure C M} (hU : HasDaggers U)

include hU

theorem dagger_actionHomLeft {c c' : C} (f : c ⟶ c') (m : M) :
    dagger (f ⊵ₗ m) = dagger f ⊵ₗ m := by
  rw [← actionHom_id, ← hU.moduleDagger_eq, U.moduleDagger_actionHom, hU.dagger_eq,
    hU.moduleDagger_eq, dagger_id, actionHom_id]

theorem dagger_actionHomRight (c : C) {m m' : M} (f : m ⟶ m') :
    dagger (c ⊴ₗ f) = c ⊴ₗ dagger f := by
  rw [← id_actionHom, ← hU.moduleDagger_eq, U.moduleDagger_actionHom, hU.dagger_eq,
    hU.moduleDagger_eq, dagger_id, id_actionHom]

theorem dagger_actionAssocIso_hom (c c' : C) (m : M) :
    dagger (αₗ c c' m).hom = (αₗ c c' m).inv := by
  rw [← hU.moduleDagger_eq, U.moduleDagger_actionAssocIso]

theorem dagger_actionAssocIso_inv (c c' : C) (m : M) :
    dagger (αₗ c c' m).inv = (αₗ c c' m).hom :=
  dagger_inv_of_dagger_hom _ (hU.dagger_actionAssocIso_hom c c' m)

theorem dagger_actionUnitIso_hom (m : M) : dagger (λₗ[C] m).hom = (λₗ[C] m).inv := by
  rw [← hU.moduleDagger_eq, U.moduleDagger_actionUnitIso]

theorem dagger_whiskerRight {c c' : C} (f : c ⟶ c') (b : C) : dagger (f ▷ b) = dagger f ▷ b := by
  rw [← tensorHom_id, ← hU.dagger_eq, U.dagger_tensorHom, hU.dagger_eq, hU.dagger_eq, dagger_id,
    tensorHom_id]

theorem dagger_whiskerLeft (b : C) {c c' : C} (f : c ⟶ c') : dagger (b ◁ f) = b ◁ dagger f := by
  rw [← id_tensorHom, ← hU.dagger_eq, U.dagger_tensorHom, hU.dagger_eq, hU.dagger_eq, dagger_id,
    id_tensorHom]

theorem dagger_associator_hom (a b c : C) : dagger (α_ a b c).hom = (α_ a b c).inv := by
  rw [← hU.dagger_eq, U.dagger_associator]

theorem dagger_leftUnitor_hom (c : C) : dagger (λ_ c).hom = (λ_ c).inv := by
  rw [← hU.dagger_eq, U.dagger_leftUnitor]

theorem dagger_rightUnitor_hom (c : C) : dagger (ρ_ c).hom = (ρ_ c).inv := by
  rw [← hU.dagger_eq, U.dagger_rightUnitor]

end HasDaggers

variable {X : M} {conj : M ⥤ C} [conj.LeftLinear C] {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj}
  {r : 𝟭 M ⟶ conj ⋙ actionRight C X} {d : ℝ}

/-- The second scalar of a standard solution: `R† ∘ R` is the dimension too. -/
theorem app_comp_dagger_app (h : IsStandardSolution C X conj rbar r d) (h1 : 𝟙 (𝟙_ C) ≠ 0) (m : M) :
    r.app m ≫ dagger (r.app m) = (d : ℂ) • 𝟙 m := by
  obtain ⟨t, ht, ht'⟩ := h.2.2.2.2.2.2.2 (𝟙 X)
  have h1' : rbar.app (𝟙_ C) ≫ dagger (rbar.app (𝟙_ C)) = t • 𝟙 (𝟙_ C) := by
    have h0 := ht (𝟙_ C)
    rw [actionHomRight_id] at h0
    erw [conj.map_id, Category.id_comp] at h0
    exact h0
  rw [h.2.2.2.2.2.2.1] at h1'
  have h2 : ((d : ℂ) - t) • 𝟙 (𝟙_ C) = 0 := by
    rw [sub_smul, h1', sub_self]
  have h3 : (d : ℂ) = t := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h1)
  have h4 := ht' m
  rw [actionHomRight_id] at h4
  erw [Category.id_comp] at h4
  rw [← h3] at h4
  exact h4

variable (X conj) in
/-- The laws of a solution of the conjugate equations of dimension `d`, for its components. -/
structure IsSolution (rbar : ∀ c : C, c ⟶ conj.obj (c ⊙ₗ X)) (r : ∀ m : M, m ⟶ conj.obj m ⊙ₗ X)
    (d : ℝ) : Prop where
  map_dagger {m m' : M} (f : m ⟶ m') : conj.map (dagger f) = dagger (conj.map f)
  dagger_conjMul (c : C) (m : M) : dagger (conjMul conj c m).hom = (conjMul conj c m).inv
  naturality_rbar {c c' : C} (f : c ⟶ c') : f ≫ rbar c' = rbar c ≫ conj.map (f ⊵ₗ X)
  naturality_r {m m' : M} (f : m ⟶ m') : f ≫ r m' = r m ≫ conj.map f ⊵ₗ X
  rbar_tensor (c c' : C) : rbar (c ⊗ c') =
    c ◁ rbar c' ≫ (conjMul conj c (c' ⊙ₗ X)).hom ≫ conj.map (αₗ c c' X).inv
  r_action (c : C) (m : M) : r (c ⊙ₗ m) =
    c ⊴ₗ r m ≫ (αₗ c (conj.obj m) X).inv ≫ (conjMul conj c m).hom ⊵ₗ X
  r_comp (c : C) : r (c ⊙ₗ X) ≫ dagger (rbar c) ⊵ₗ X = 𝟙 (c ⊙ₗ X)
  rbar_comp (m : M) : rbar (conj.obj m) ≫ conj.map (dagger (r m)) = 𝟙 (conj.obj m)
  rbar_comp_dagger (c : C) : rbar c ≫ dagger (rbar c) = (d : ℂ) • 𝟙 c
  r_comp_dagger (m : M) : r m ≫ dagger (r m) = (d : ℂ) • 𝟙 m

/-- A standard solution, in components. -/
theorem isSolution (h : IsStandardSolution C X conj rbar r d) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    IsSolution X conj (fun c => rbar.app c) (fun m => r.app m) d where
  map_dagger f := h.1 _ _ f
  dagger_conjMul := h.2.1
  naturality_rbar f := rbar.naturality f
  naturality_r f := r.naturality f
  rbar_tensor := h.2.2.1
  r_action := h.2.2.2.1
  r_comp := h.2.2.2.2.1
  rbar_comp := h.2.2.2.2.2.1
  rbar_comp_dagger := h.2.2.2.2.2.2.1
  r_comp_dagger := app_comp_dagger_app h h1

namespace IsSolution

variable {rbar : ∀ c : C, c ⟶ conj.obj (c ⊙ₗ X)} {r : ∀ m : M, m ⟶ conj.obj m ⊙ₗ X}
  (h : IsSolution X conj rbar r d) {U : Canon.UnitaryModuleStructure C M} (hU : HasDaggers U)

include h hU

/-- The adjoints of the components of `r` are natural. -/
theorem naturality_dagger_r {m m' : M} (f : m ⟶ m') :
    conj.map f ⊵ₗ X ≫ dagger (r m') = dagger (r m) ≫ f := by
  have h2 := congrArg dagger (h.naturality_r (dagger f))
  rw [dagger_comp, dagger_comp, dagger_dagger, hU.dagger_actionHomLeft, h.map_dagger,
    dagger_dagger] at h2
  exact h2.symm

/-- The adjoints of the components of `r` are compatible with the action of `C`. -/
theorem dagger_r_action (c : C) (m : M) : dagger (r (c ⊙ₗ m)) =
    (conjMul conj c m).inv ⊵ₗ X ≫ (αₗ c (conj.obj m) X).hom ≫ c ⊴ₗ dagger (r m) := by
  rw [h.r_action, dagger_comp, dagger_comp, hU.dagger_actionHomLeft, hU.dagger_actionHomRight,
    hU.dagger_actionAssocIso_inv, h.dagger_conjMul, Category.assoc]

/-- The components of `r`, divided by the dimension, and their adjoints are families of morphisms
of module functors, the second undoing the first. -/
theorem isSplitPair [ActionLinear ℂ C M] (hd : d ≠ 0) :
    IsSplitPair X conj (fun m => (d : ℂ)⁻¹ • r m) (fun m => dagger (r m)) where
  comp m := by
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
    rw [Linear.smul_comp, h.r_comp_dagger, smul_smul, inv_mul_cancel₀ hd', one_smul]
  naturality_left f := by rw [Linear.comp_smul, h.naturality_r, Linear.smul_comp]
  naturality_right f := h.naturality_dagger_r hU f
  linear_left c m := by
    rw [h.r_action, ActionLinear.actionHomRight_smul, Linear.smul_comp]
    rfl
  linear_right c m := h.dagger_r_action hU c m

end IsSolution

end Links5
