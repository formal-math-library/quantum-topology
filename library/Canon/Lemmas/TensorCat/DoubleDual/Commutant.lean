/-
A functor that commutes with every module endofunctor is the action of an object.
-/
import Canon.Lemmas.TensorCat.DoubleCentralizer.Basic
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Functors that commute with the dual category

In the setting of `Canon.Lemmas.TensorCat.DoubleCentralizer.Basic` let `F : M ⥤ M` be a functor
with isomorphisms `γ H n : H (F n) ≅ F (H n)`, natural in `n` and in the module endofunctor `H`
and multiplicative in `H`. Nothing else is assumed of `F`: it is an endofunctor of `M` as a
module category over the dual category. When idempotents split in `C`, the functor is
`Z ⊙ₗ -` for an object `Z` of `C`, by an isomorphism that carries `γ H n` to the module
structure of `H` at `Z` (`TensorCat.DoubleDual.exists_action_iso`): `γ` at `Hom(m, -) ⊙ₗ n`
identifies `F (Hom(m, m) ⊙ₗ n)` with `Hom(m, F m) ⊙ₗ n`, of which `F n` is a retract.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat.DoubleDual

open DoubleCentralizer (genEnd genMap genCompIso hom_ext exists_eq_actionHomLeft)

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsLocallyFinite k M]
  [IsSemisimple M] {m : M} (ih : ∀ p : M, InternalHom C m p) {u' : (ih m).obj ⟶ 𝟙_ C}
  (hu : (ih m).unit ≫ u' = 𝟙 _)
  (F : M ⥤ M)
  (γ : ∀ (H : ModuleEnd k C M) (n : M),
    H.toFunctor.obj (F.obj n) ≅ F.obj (H.toFunctor.obj n))
  (hγn : ∀ (H : ModuleEnd k C M) {n n' : M} (g : n ⟶ n'),
    H.toFunctor.map (F.map g) ≫ (γ H n').hom = (γ H n).hom ≫ F.map (H.toFunctor.map g))
  (hnat : ∀ {H H' : ModuleEnd k C M} (f : H ⟶ H') (n : M),
    (ModuleEnd.natTrans f).app (F.obj n) ≫ (γ H' n).hom =
      (γ H n).hom ≫ F.map ((ModuleEnd.natTrans f).app n))
  (hmul : ∀ (H H' : ModuleEnd k C M) (n : M), (γ (H ⊗ H') n).hom =
    H.toFunctor.map (γ H' n).hom ≫ (γ H (H'.toFunctor.obj n)).hom)

/-- The isomorphism `Hom(m, F m) ⊙ₗ n ≅ F (Hom(m, m) ⊙ₗ n)` by which `F` commutes with
`Hom(m, -) ⊙ₗ n`. -/
def theta (n : M) : (ih (F.obj m)).obj ⊙ₗ n ≅ F.obj ((ih m).obj ⊙ₗ n) :=
  γ (genEnd k ih n) m

/-- The morphism `Hom(m, F m) ⊙ₗ n ⟶ F n`. -/
def proj (u' : (ih m).obj ⟶ 𝟙_ C) (n : M) : (ih (F.obj m)).obj ⊙ₗ n ⟶ F.obj n :=
  (theta ih F γ n).hom ≫ F.map (u' ⊵ₗ n ≫ (λₗ n).hom)

/-- The morphism `F n ⟶ Hom(m, F m) ⊙ₗ n`. -/
def incl (n : M) : F.obj n ⟶ (ih (F.obj m)).obj ⊙ₗ n :=
  F.map ((λₗ n).inv ≫ (ih m).unit ⊵ₗ n) ≫ (theta ih F γ n).inv

include hnat in
/-- The isomorphism `theta` is natural. -/
@[reassoc]
theorem theta_naturality {n n' : M} (g : n ⟶ n') :
    (ih (F.obj m)).obj ⊴ₗ g ≫ (theta ih F γ n').hom =
      (theta ih F γ n).hom ≫ F.map ((ih m).obj ⊴ₗ g) :=
  hnat (genMap (k := k) ih g) m

include hnat hmul in
/-- The isomorphism `theta` commutes with every module endofunctor. -/
@[reassoc]
theorem theta_commutes (H : ModuleEnd k C M) (n : M) :
    δₗ H.toFunctor (ih (F.obj m)).obj n ≫ (theta ih F γ (H.toFunctor.obj n)).hom =
      H.toFunctor.map (theta ih F γ n).hom ≫ (γ H ((ih m).obj ⊙ₗ n)).hom ≫
        F.map (δₗ H.toFunctor (ih m).obj n) := by
  have h' := hnat (genCompIso k ih H n).hom m
  rw [hmul] at h'
  exact h'.trans (Category.assoc _ _ _)

include hu in
/-- `F n` is a retract of `Hom(m, F m) ⊙ₗ n`. -/
@[reassoc]
theorem incl_proj (n : M) : incl ih F γ n ≫ proj ih F γ u' n = 𝟙 _ := by
  rw [incl, proj, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Category.assoc,
    ← comp_actionHomLeft_assoc, hu, id_actionHomLeft, Category.id_comp, Iso.inv_hom_id,
    F.map_id]

include hnat in
/-- The projection is natural. -/
@[reassoc]
theorem proj_naturality (u' : (ih m).obj ⟶ 𝟙_ C) {n n' : M} (g : n ⟶ n') :
    (ih (F.obj m)).obj ⊴ₗ g ≫ proj ih F γ u' n' = proj ih F γ u' n ≫ F.map g := by
  rw [proj, proj, theta_naturality_assoc ih F γ hnat, Category.assoc, ← F.map_comp,
    ← F.map_comp, action_exchange_assoc, Category.assoc, actionUnitIso_hom_naturality]

include hnat in
/-- The inclusion is natural. -/
@[reassoc]
theorem incl_naturality {n n' : M} (g : n ⟶ n') :
    F.map g ≫ incl ih F γ n' = incl ih F γ n ≫ (ih (F.obj m)).obj ⊴ₗ g := by
  rw [incl, incl, ← cancel_mono (theta ih F γ n').hom, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, theta_naturality ih F γ hnat, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc, ← F.map_comp, ← F.map_comp]
  simp [← action_exchange]

include hγn hnat hmul in
/-- The projection commutes with every module endofunctor. -/
@[reassoc]
theorem proj_commutes (u' : (ih m).obj ⟶ 𝟙_ C) (H : ModuleEnd k C M) (n : M) :
    δₗ H.toFunctor (ih (F.obj m)).obj n ≫ proj ih F γ u' (H.toFunctor.obj n) =
      H.toFunctor.map (proj ih F γ u' n) ≫ (γ H n).hom := by
  rw [proj, proj, theta_commutes_assoc ih F γ hnat hmul, H.toFunctor.map_comp, Category.assoc,
    hγn, ← F.map_comp, ← δₗ_naturality_left_assoc, δₗ_unitality_hom, ← H.toFunctor.map_comp]

include hγn hnat hmul in
/-- The inclusion commutes with every module endofunctor. -/
@[reassoc]
theorem incl_commutes (H : ModuleEnd k C M) (n : M) :
    H.toFunctor.map (incl ih F γ n) ≫ δₗ H.toFunctor (ih (F.obj m)).obj n =
      (γ H n).hom ≫ incl ih F γ (H.toFunctor.obj n) := by
  rw [← cancel_mono (theta ih F γ (H.toFunctor.obj n)).hom, Category.assoc,
    theta_commutes ih F γ hnat hmul, incl, incl, ← H.toFunctor.map_comp_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, reassoc_of% hγn, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← F.map_comp, H.toFunctor.map_comp,
    Category.assoc, δₗ_naturality_left, ← δₗ_unitality_inv_assoc]

include hu hγn hnat hmul in
/-- **A functor that commutes with the dual category is the action of an object.** -/
theorem exists_action_iso [IsIdempotentComplete C] :
    ∃ (Z : C) (ψ : ∀ n : M, Z ⊙ₗ n ≅ F.obj n),
      (∀ {n n' : M} (g : n ⟶ n'), Z ⊴ₗ g ≫ (ψ n').hom = (ψ n).hom ≫ F.map g) ∧
      ∀ (H : ModuleEnd k C M) (n : M),
        H.toFunctor.map (ψ n).hom ≫ (γ H n).hom =
          δₗ H.toFunctor Z n ≫ (ψ (H.toFunctor.obj n)).hom := by
  obtain ⟨e, he⟩ := exists_eq_actionHomLeft (k := k) ih hu
    (fun n => proj ih F γ u' n ≫ incl ih F γ n)
    (fun g => by
      rw [proj_naturality_assoc ih F γ hnat, incl_naturality ih F γ hnat, Category.assoc])
    (fun H n => by
      rw [H.toFunctor.map_comp, Category.assoc, incl_commutes ih F γ hγn hnat hmul,
        proj_commutes_assoc ih F γ hγn hnat hmul])
  have hee : e ≫ e = e := hom_ext ih hu fun n => by
    rw [comp_actionHomLeft, he, Category.assoc, incl_proj_assoc ih hu]
  obtain ⟨Z, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split _ e hee
  refine ⟨Z, fun n =>
    { hom := i ⊵ₗ n ≫ proj ih F γ u' n
      inv := incl ih F γ n ≫ q ⊵ₗ n
      hom_inv_id := ?_
      inv_hom_id := ?_ }, fun {n n'} g => ?_, fun H n => ?_⟩
  · simp only [Category.assoc]
    rw [← reassoc_of% he n, ← comp_actionHomLeft, ← comp_actionHomLeft, ← hqi, Category.assoc,
      reassoc_of% hiq, hiq, id_actionHomLeft]
  · simp only [Category.assoc]
    rw [← comp_actionHomLeft_assoc, hqi, he, Category.assoc, incl_proj_assoc ih hu,
      incl_proj ih hu]
  · dsimp only
    rw [action_exchange_assoc, proj_naturality ih F γ hnat, Category.assoc]
  · dsimp only
    rw [← δₗ_naturality_left_assoc, proj_commutes ih F γ hγn hnat hmul, H.toFunctor.map_comp,
      Category.assoc]

end TensorCat.DoubleDual
