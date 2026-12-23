/-
The dual category of a finite exact module category is rigid.
-/
import Canon.Lemmas.TensorCat.Dual.ProjectiveActionExact
import Canon.Lemmas.TensorCat.ExactModuleInjective
import Canon.Lemmas.TensorCat.ExactModuleProjectives
import Canon.Lemmas.TensorCat.ModuleEndDuals

/-!
# The dual category of an exact module category is rigid

Let `M` be a finite exact module category over a multitensor category `C` with enough
projectives and let `F` be a right exact module endofunctor of `M`.

* `F` is exact: for a projective cover `P ⟶ 𝟙` of the unit, acting by `P` splits monomorphisms,
  `F` keeps them split, and acting by `P` is faithful.
* `F` preserves projective objects: a projective `R` is a retract of `P ⊙ₗ R`, and `F` takes
  this to `P ⊙ₗ F R`, which is projective.

So `F` has a left adjoint and an exact right adjoint, and with the module structures that the
adjunctions give them they are its duals: `TensorCat.ModuleEnd.nonempty_rigidCategory_of_isExact`.
-/

namespace TensorCat.ModuleEnd

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe v u₁ u

variable (k : Type v) [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [EnoughProjectives C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsExactModuleCategory k C M]

/-- A module endofunctor of an exact module category preserves monomorphisms. -/
theorem preservesMonomorphisms_toFunctor (F : ModuleEnd k C M) :
    F.toFunctor.PreservesMonomorphisms := by
  refine ⟨fun {a b} i _ => ?_⟩
  let P := Projective.over (𝟙_ C)
  obtain ⟨r, hr⟩ := exists_retraction_actionHomRight k P inferInstance i
  have h1 : Mono (F.toFunctor.map (P ⊴ₗ i)) := ((SplitMono.mk r hr).map F.toFunctor).mono
  have h2 : Mono (P ⊴ₗ F.toFunctor.map i) := by
    have h3 : Mono (δₗ F.toFunctor P a ≫ P ⊴ₗ F.toFunctor.map i) := by
      rw [← δₗ_naturality_right]
      infer_instance
    exact (mono_comp_iff_of_isIso _ _).1 h3
  refine Preadditive.mono_of_cancel_zero _ fun {W} g hg => ?_
  have hadd : (actionLeft M P).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) P f g⟩
  have hg' : P ⊴ₗ g = 0 := by
    rw [← cancel_mono (P ⊴ₗ F.toFunctor.map i), ← actionHomRight_comp, hg, zero_comp]
    exact (actionLeft M P).map_zero _ _
  have hcol := IsModuleCategory.preservesFiniteColimits_actionRight (k := k) (C := C) W
  have hepi : Epi ((actionRight C W).map (Projective.π (𝟙_ C))) := inferInstance
  have hepi' : Epi (Projective.π (𝟙_ C) ⊵ₗ W) := hepi
  have h0 : (𝟙_ C) ⊴ₗ g = 0 := by
    rw [← cancel_epi (Projective.π (𝟙_ C) ⊵ₗ W), ← action_exchange, hg', zero_comp, comp_zero]
  rw [← cancel_epi (λₗ[C] W).hom, comp_zero, actionUnitIso_hom_naturality, h0, zero_comp]

/-- A module endofunctor of an exact module category preserves finite limits. -/
theorem preservesFiniteLimits_toFunctor (F : ModuleEnd k C M) :
    PreservesFiniteLimits F.toFunctor := by
  have := preservesMonomorphisms_toFunctor k F
  exact preservesFiniteLimits_of_preservesMonomorphisms (IsLocallyFinite.abelian (k := k))
    (IsLocallyFinite.abelian (k := k)) _

omit [IsMultitensor k C] in
/-- A module endofunctor of an exact module category preserves projective objects. -/
theorem projective_obj_toFunctor (F : ModuleEnd k C M) (R : M) (hR : Projective R) :
    Projective (F.toFunctor.obj R) := by
  let P := Projective.over (𝟙_ C)
  have hcol := IsModuleCategory.preservesFiniteColimits_actionRight (k := k) (C := C) R
  have hepi : Epi ((actionRight C R).map (Projective.π (𝟙_ C))) := inferInstance
  have hepi' : Epi (Projective.π (𝟙_ C) ⊵ₗ R) := hepi
  let p : P ⊙ₗ R ⟶ R := Projective.π (𝟙_ C) ⊵ₗ R ≫ (λₗ R).hom
  have : Epi p := epi_comp _ _
  let s : R ⟶ P ⊙ₗ R := Projective.factorThru (𝟙 R) p
  have hs : s ≫ p = 𝟙 R := Projective.factorThru_comp _ _
  have : Projective (P ⊙ₗ F.toFunctor.obj R) :=
    IsExactModuleCategory.projective_actionObj (k := k) _ _ inferInstance
  have := Projective.of_iso (μₗIso F.toFunctor P R) this
  exact Retract.projective ⟨F.toFunctor.map s, F.toFunctor.map p, by
    rw [← F.toFunctor.map_comp, hs, F.toFunctor.map_id]⟩

variable [IsFiniteAbelian k M]

omit [IsMultitensor k C] in
/-- A module endofunctor of a finite exact module category has a right exact right adjoint. -/
theorem exists_rightAdjoint (F : ModuleEnd k C M) :
    ∃ G : M ⥤ M, Nonempty (F.toFunctor ⊣ G) ∧ PreservesFiniteColimits G := by
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst haM
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := M)
  have := IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits (k := k) F.toFunctor
    fun X Y => IsLocallyFinite.finite_hom (k := k) X Y
  let adj := Adjunction.ofIsLeftAdjoint F.toFunctor
  let H : M ⥤ M := F.toFunctor.rightAdjoint
  have : H.Additive := adj.right_adjoint_additive
  have : H.PreservesEpimorphisms := ⟨fun {X Y} f _ => by
    have := projective_obj_toFunctor k F (Projective.over (H.obj Y)) inferInstance
    let l : F.toFunctor.obj (Projective.over (H.obj Y)) ⟶ X :=
      Projective.factorThru ((adj.homEquiv _ _).symm (Projective.π _)) f
    have hl : adj.homEquiv _ _ l ≫ H.map f = Projective.π _ := by
      rw [← adj.homEquiv_naturality_right, Projective.factorThru_comp, Equiv.apply_symm_apply]
    exact epi_of_epi_fac hl⟩
  have hlim : PreservesFiniteLimits H := by
    have : PreservesLimitsOfSize.{0, 0} H := adj.rightAdjoint_preservesLimits
    exact ⟨fun _ _ _ => inferInstance⟩
  exact ⟨H, ⟨adj⟩, (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi H).2 fun S hS =>
    ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono H).1 hlim S hS).1, by
      have := hS.epi_g
      infer_instance⟩⟩

/-- **The dual category of a finite exact module category is rigid**: the duals of a module
endofunctor are its adjoints. -/
theorem nonempty_rigidCategory_of_isExact : Nonempty (RigidCategory (ModuleEnd k C M)) := by
  obtain ⟨rig⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hl : ∀ F : ModuleEnd k C M, Nonempty (HasLeftDual F) := fun F => by
    obtain ⟨G, ⟨adj⟩, hG⟩ := exists_rightAdjoint k F
    exact ⟨{ leftDual := F.rightAdjoint adj, exact := F.exactPairingRightAdjoint adj }⟩
  have hr : ∀ F : ModuleEnd k C M, Nonempty (HasRightDual F) := fun F => by
    have := preservesFiniteLimits_toFunctor k F
    obtain ⟨L, ⟨adj⟩, -⟩ := IsFiniteAbelian.exists_leftAdjoint_of_preservesFiniteLimits (k := k)
      (F := F.toFunctor) ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
    exact ⟨{ rightDual := F.leftAdjoint adj, exact := F.exactPairingLeftAdjoint adj }⟩
  exact ⟨{ rightDual := fun F => (hr F).some, leftDual := fun F => (hl F).some }⟩

end TensorCat.ModuleEnd
