/-
The dual category of a semisimple module category with a retraction generator is a fusion
category.
-/
import Canon.Lemmas.TensorCat.DoubleCentralizer.Basic
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.Basic
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.ModuleEndSum
import Canon.Lemmas.TensorCat.ModuleEndRigid
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.Ostrik.Representable

/-!
# The dual category is a fusion category

* `TensorCat.IsFiniteAbelian.op_of_isSemisimple`,
  `TensorCat.ModuleEnd.nonempty_rigidCategory`: the dual category of a finite semisimple module
  category over a rigid category is rigid, with the scalars in any universe.
* `TensorCat.RetractGenerator.exists_generators_moduleEnd`: with a retraction generator finitely
  many module endofunctors map non-trivially to every non-zero one.
* `TensorCat.RetractGenerator.isFusion_moduleEnd_mop`: if the endomorphisms of the identity
  module functor are the scalars, the dual category with the reversed tensor product is a fusion
  category.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat

section Rigid

variable (k : Type w) [Field k] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [IsFiniteAbelian k M] [IsSemisimple M]

attribute [local instance] opLinear

/-- The opposite of a finite semisimple category is finite, with the scalars in any universe:
every monomorphism splits, so every object is injective. -/
theorem IsFiniteAbelian.op_of_isSemisimple : IsFiniteAbelian k Mᵒᵖ := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  have hinj : EnoughInjectives M := ⟨fun J => ⟨{
    J := J
    injective := ⟨fun {X Y} g f hf => by
      obtain ⟨r, hr⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
      have h : f ≫ r = 𝟙 X := by rw [← cancel_mono f, Category.assoc, hr, Category.id_comp]
      exact ⟨r ≫ g, by rw [← Category.assoc, h, Category.id_comp]⟩⟩
    f := 𝟙 J }⟩⟩
  obtain ⟨n, S, hS, hall⟩ := IsFiniteAbelian.finite_simples (k := k) (C := M)
  exact
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun X Y =>
        have := IsLocallyFinite.finite_hom (k := k) (Opposite.unop Y) (Opposite.unop X)
        Module.Finite.equiv (Equiv.linearEquiv k (opEquiv X Y)).symm
      hasFiniteLength := fun X =>
        (IsLocallyFinite.hasFiniteLength (k := k) (Opposite.unop X)).op
      enoughProjectives := inferInstance
      finite_simples := ⟨n, fun i => Opposite.op (S i), fun i =>
        have := hS i
        simple_op_of_simple (S i),
        fun X hX => by
          have := simple_unop_of_simple X
          obtain ⟨i, ⟨e⟩⟩ := hall (Opposite.unop X) this
          exact ⟨i, ⟨e.op.symm⟩⟩⟩ }

variable {M} in
/-- A linear endofunctor of a finite semisimple category has a left adjoint. -/
theorem exists_adjunction_left (F : M ⥤ M) [F.Additive] [F.Linear k] :
    ∃ L : M ⥤ M, Nonempty (L ⊣ F) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  have := IsFiniteAbelian.op_of_isSemisimple k M
  have := op_linear k F
  have : PreservesFiniteLimits F := preservesFiniteLimits_of_isSemisimple k F
  have := preservesFiniteColimits_op F
  have hM : ∀ X Y : Mᵒᵖ, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have : F.op.IsLeftAdjoint := IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits F.op hM
  exact ⟨_, ⟨(Adjunction.ofIsLeftAdjoint F.op).unop⟩⟩

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalLeftAction C M]

/-- The dual category of a finite semisimple module category over a rigid category is rigid:
the duals of a module endofunctor are its adjoints. -/
theorem ModuleEnd.nonempty_rigidCategory : Nonempty (RigidCategory (ModuleEnd k C M)) := by
  have hl : ∀ F : ModuleEnd k C M, Nonempty (HasLeftDual F) := fun F => by
    obtain ⟨G, ⟨adj⟩, -, -, hG⟩ := IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple (k := k)
      (F := F.toFunctor) ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
    exact ⟨{ leftDual := F.rightAdjoint adj, exact := F.exactPairingRightAdjoint adj }⟩
  have hr : ∀ F : ModuleEnd k C M, Nonempty (HasRightDual F) := fun F => by
    obtain ⟨L, ⟨adj⟩⟩ := exists_adjunction_left k F.toFunctor
    exact ⟨{ rightDual := F.leftAdjoint adj, exact := F.exactPairingLeftAdjoint adj }⟩
  exact ⟨{ rightDual := fun F => (hr F).some, leftDual := fun F => (hl F).some }⟩

end Rigid

namespace RetractGenerator

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

section GenHom

variable [IsLocallyFinite k M] [IsSemisimple M] [RigidCategory C] {m : M} (ih : ∀ q : M, InternalHom C m q) {n : M}
  {X : ModuleEnd k C M} (a : n ⟶ X.toFunctor.obj m)

/-- The components of the morphism `Hom(m, -) ⊙ₗ n ⟶ X` given by `a : n ⟶ X m`. -/
def genHomApp (q : M) : (ih q).obj ⊙ₗ n ⟶ X.toFunctor.obj q :=
  (ih q).obj ⊴ₗ a ≫ μₗ X.toFunctor (ih q).obj m ≫ X.toFunctor.map (ih q).ev

omit [IsLocallyFinite k M] [IsSemisimple M] [RigidCategory C] [ActionLinear k C M]
  [Preadditive C] [Linear k C] in
/-- The components are natural. -/
theorem genHomApp_naturality {q q' : M} (g : q ⟶ q') :
    Ostrik.ihomMap ih g ⊵ₗ n ≫ genHomApp ih a q' = genHomApp ih a q ≫ X.toFunctor.map g := by
  simp only [genHomApp, Category.assoc]
  rw [← action_exchange_assoc, μₗ_naturality_left_assoc, ← X.toFunctor.map_comp,
    ← X.toFunctor.map_comp, Ostrik.ihomMap_ev]

omit [IsLocallyFinite k M] [IsSemisimple M] [ActionLinear k C M] [Preadditive C] [Linear k C] in
/-- The components commute with the module structures. -/
theorem genHomApp_action (c : C) (q : M) :
    (DoubleCentralizer.genIso ih n c q).inv ≫ c ⊴ₗ genHomApp ih a q =
      genHomApp ih a (c ⊙ₗ q) ≫ δₗ X.toFunctor c q := by
  rw [Iso.inv_comp_eq, DoubleCentralizer.genIso_hom]
  simp only [genHomApp, Category.assoc]
  rw [← action_exchange_assoc, μₗ_naturality_left_assoc, ← X.toFunctor.map_comp_assoc,
    Ostrik.tau_ev, X.toFunctor.map_comp_assoc, μₗ_associativity_assoc, tensor_actionHomRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← μₗ_naturality_right_assoc, μₗ_comp_δₗ, Category.comp_id]
  simp only [actionHomRight_comp]

/-- The morphism of module endofunctors `Hom(m, -) ⊙ₗ n ⟶ X` given by `a : n ⟶ X m`. -/
def genHom : DoubleCentralizer.genEnd k ih n ⟶ X :=
  ⟨⟨genHomApp ih a, fun _ _ g => genHomApp_naturality ih a g⟩, genHomApp_action ih a⟩

/-- The morphism `genHom` gives back `a`. -/
theorem genHom_apply :
    (λₗ[C] n).inv ≫ (ih m).unit ⊵ₗ n ≫ (ModuleEnd.natTrans (genHom ih a)).app m = a := by
  change (λₗ[C] n).inv ≫ (ih m).unit ⊵ₗ n ≫
    (ih m).obj ⊴ₗ a ≫ μₗ X.toFunctor (ih m).obj m ≫ X.toFunctor.map (ih m).ev = a
  rw [← action_exchange_assoc, μₗ_naturality_left_assoc, ← X.toFunctor.map_comp,
    InternalHom.unit_ev, ← μₗ_unitality, ← actionUnitIso_hom_naturality, Iso.inv_hom_id_assoc]

end GenHom

variable (R : RetractGenerator k C M) [IsAlgClosed k] [IsMultifusion k C] [IsFiniteAbelian k M]
  [IsSemisimple M]

include R in
/-- Finitely many module endofunctors map non-trivially to every non-zero module
endofunctor. -/
theorem exists_generators_moduleEnd :
    ∃ (N : ℕ) (G : Fin N → ModuleEnd k C M),
      ∀ A : ModuleEnd k C M, 𝟙 A ≠ 0 → ∃ (j : Fin N) (f : G j ⟶ A), f ≠ 0 := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have ih : ∀ q : M, InternalHom C R.p q := fun q => (nonempty_internalHom k R.p q).some
  obtain ⟨N, S, -, hall⟩ := IsFiniteAbelian.finite_simples (k := k) (C := M)
  refine ⟨N, fun j => DoubleCentralizer.genEnd k ih (S j), fun A hA => ?_⟩
  obtain ⟨n, T, ι, π, hT, hsum⟩ := SemisimpleAbelian.exists_cover_of_forall_bicone
    (fun Z : M => Simple Z) (exists_bicone_simple k) (A.toFunctor.obj R.p)
  by_contra! hcon
  apply hA
  refine R.hom_ext_moduleEnd ?_
  change 𝟙 (A.toFunctor.obj R.p) = 0
  rw [← hsum]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨j, ⟨e⟩⟩ := hall (T a) (hT a)
  have h := genHom_apply ih (e.inv ≫ ι a)
  rw [hcon j (genHom ih (e.inv ≫ ι a)), ModuleEnd.natTrans_zero] at h
  have h2 : e.inv ≫ ι a = 0 := by
    rw [← h]
    simp
    exact comp_zero
  rw [← Category.id_comp (ι a), ← e.hom_inv_id, Category.assoc, h2, comp_zero, comp_zero]

include R in
/-- **The dual category is a multifusion category.** -/
theorem isMultifusion_moduleEnd : IsMultifusion k (ModuleEnd k C M) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hbip : HasFiniteBiproducts (ModuleEnd k C M) := ModuleEnd.hasFiniteBiproducts
  have hidem : IsIdempotentComplete (ModuleEnd k C M) := ModuleEnd.isIdempotentComplete
  obtain ⟨N, G, hG⟩ := R.exists_generators_moduleEnd
  exact SemisimpleAbelian.isMultifusion_of_regular k
    (fun ν => R.exists_regular_moduleEnd
      (fun f => SemisimpleAbelian.exists_regular_of_isSemisimple k f) ν)
    (fun X Y => R.finite_hom_moduleEnd X Y IsLocallyFinite.finite_hom) G hG
    (ModuleEnd.nonempty_rigidCategory k M C) inferInstance inferInstance

include R in
/-- **The dual category is a fusion category**, with the reversed tensor product, when the
endomorphisms of the identity module functor are the scalars. -/
theorem isFusion_moduleEnd_mop
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ (ModuleEnd k C M))))) :
    IsFusion k (ModuleEnd k C M)ᴹᵒᵖ := by
  have : IsMultifusion k (ModuleEnd k C M) := R.isMultifusion_moduleEnd
  have : (unmopFunctor (ModuleEnd k C M)).Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : (unmopFunctor (ModuleEnd k C M)).Linear k := ⟨fun {_ _} _ _ => rfl⟩
  have hcomp : ∀ a : k,
      Quiver.Hom.unmop (X := 𝟙_ (ModuleEnd k C M)ᴹᵒᵖ) (Y := 𝟙_ (ModuleEnd k C M)ᴹᵒᵖ)
        (algebraMap k (End (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ)) a) =
      algebraMap k (End (𝟙_ (ModuleEnd k C M))) a := fun a => rfl
  exact
    { toIsMultifusion := IsMultifusion.mop k
      unit_end := by
        constructor
        · intro a b hab
          apply hunit.1
          exact (hcomp a).symm.trans ((congrArg Quiver.Hom.unmop hab).trans (hcomp b))
        · intro f
          obtain ⟨a, ha⟩ := hunit.2 (Quiver.Hom.unmop f)
          exact ⟨a, Quiver.Hom.unmop_inj ((hcomp a).trans ha)⟩ }

end RetractGenerator

end TensorCat
