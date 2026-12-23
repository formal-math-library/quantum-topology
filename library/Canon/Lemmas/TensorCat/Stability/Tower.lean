import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.Lemmas.TensorCat.CStar.FPTrace
import Canon.Lemmas.TensorCat.FusionTower.AmpTensor
import Canon.Lemmas.TensorCat.FusionTower.FrameExists
import Canon.Lemmas.TensorCat.FusionTower.Support
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.Stability.Core
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.Unitary
import Canon.TensorCat.UnitaryModule

/-!
# The stability estimate in the tower of an object of a C*-fusion category

Let `A` be an object of a C*-fusion category `C` of which the unit object is a retract, and let
`W_n` be the tower of `A` (`W₀ = 𝟙`, `W_{n+1} = A ⊗ W_n`). For two objects `c`, `d` there are a
constant `K` and a number of levels `m₀` such that every morphism `x : W_n ⊗ c ⟶ W_n ⊗ d` that
commutes with the endomorphisms of `W_n` is near a morphism `𝟙_{W_n} ⊗ g`, `g : c ⟶ d`: its
distance from it, in the norm of the Frobenius–Perron trace, is at most `K` times the distance of
the amplification of `x` by `m₀` levels from any morphism of level `n + m₀` that commutes with the
endomorphisms of `W_{n+m₀}`. Neither `K` nor `m₀` depends on the level `n`.

## Main results

* `TensorCat.isUnitaryModuleCategory_regular`: a unitary fusion category is a unitary module
  category over itself.
* `TensorCat.fpTrace_conj_comp_dagger`: the norm of the Frobenius–Perron trace does not change
  under composition with unitary isomorphisms on the two sides.
* `TensorCat.exists_tower_stability`: the estimate.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Regular

variable [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A unitary fusion category is a unitary module category over itself, for the action by the
tensor product on the left. -/
theorem isUnitaryModuleCategory_regular : IsUnitaryModuleCategory C C :=
  { toIsModuleCategory := isModuleCategory_self ℂ C
    finite_semisimple := ⟨inferInstance, inferInstance⟩
    eq_zero_of_dagger_comp_self := fun f hf => IsUnitaryFusion.eq_zero_of_dagger_comp_self f hf
    cstarPositive := fun _ _ f => IsUnitaryFusion.exists_comp_dagger_eq f
    dagger_actionHom := fun f g => IsUnitaryFusion.dagger_tensorHom f g
    dagger_actionAssocIso := fun X Y Z => IsUnitaryFusion.dagger_associator X Y Z
    dagger_actionUnitIso := fun X => IsUnitaryFusion.dagger_leftUnitor X }

end Regular

variable [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {A : C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsCStarFusion C] in
/-- The norm of the Frobenius–Perron trace is invariant under unitary isomorphisms: for
isomorphisms `u`, `w` whose daggers are their inverses, `u⁻¹ ≫ f ≫ w` has the same norm
as `f`. -/
theorem fpTrace_conj_comp_dagger {X X' Y Y' : C} (u : X ≅ X') (w : Y ≅ Y')
    (hu : dagger u.hom = u.inv) (hw : dagger w.hom = w.inv) (f : X ⟶ Y) :
    fpTrace X' ((u.inv ≫ f ≫ w.hom) ≫ dagger (u.inv ≫ f ≫ w.hom)) =
      fpTrace X (f ≫ dagger f) := by
  have h1 : (u.inv ≫ f ≫ w.hom) ≫ dagger (u.inv ≫ f ≫ w.hom) =
      u.inv ≫ (f ≫ dagger f) ≫ u.hom := by
    rw [dagger_comp, dagger_comp, hw, dagger_inv_of_dagger_hom u hu]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h1, fpTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The stability estimate in the tower of `A`.** Let the unit object be a retract of `A`. For
objects `c`, `d` there are `K ≥ 0` and `m₀` such that for every level `n`, every
`x : W_n ⊗ c ⟶ W_n ⊗ d` commuting with the endomorphisms of `W_n` and every `z` of level `n + m₀`
commuting with the endomorphisms of `W_{n+m₀}`, some `g : c ⟶ d` has
`‖x - 𝟙 ⊗ g‖² ≤ K ‖x' - z‖²`, where `x'` is the amplification of `x` to the level `n + m₀` and
the norms are those of the Frobenius–Perron trace. -/
theorem exists_tower_stability (r : Retract (𝟙_ C) A) (c d : C) :
    ∃ (K : ℝ) (m₀ : ℕ), 0 ≤ K ∧ ∀ (n : ℕ) (x : TowerHom A n c d),
      (∀ y : towerObj A n ⟶ towerObj A n, y ▷ c ≫ x = x ≫ y ▷ d) →
      ∀ z : TowerHom A (n + m₀) c d,
        (∀ y : towerObj A (n + m₀) ⟶ towerObj A (n + m₀), y ▷ c ≫ z = z ≫ y ▷ d) →
      ∃ g : c ⟶ d,
        (fpTrace _ ((x - towerObj A n ◁ g) ≫ dagger (x - towerObj A n ◁ g))).re ≤
          K * (fpTrace _ ((towerAmpLE A c d (Nat.le_add_right n m₀) x - z) ≫
            dagger (towerAmpLE A c d (Nat.le_add_right n m₀) x - z))).re := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_forall_unit_hom_towerObj_tensor_ne_zero r
  have : IsUnitaryModuleCategory C C := isUnitaryModuleCategory_regular
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  obtain ⟨K, hK, hstab⟩ := exists_stability_const (C := C) (M := C)
    (fun m => (fpTrace m : (m ⟶ m) →ₗ[ℂ] ℂ))
    (fun f g => fpTrace_comp_comm f g) (fun f => fpTrace_comp_dagger_nonneg f)
    (fun f h => (fpTrace_comp_dagger_eq_zero_iff f).1 h)
    (fun i : {i : SimpleClass C // fusionClosure ℂ (ObjectProperty.singleton A) i.out} =>
      i.1.out)
    (towerObj A m₀) (fun i => hm₀ i.1.out inferInstance i.2) c d
  refine ⟨K, m₀, hK, fun n x hx z hz => ?_⟩
  obtain ⟨dec⟩ := nonempty_isometricDecomposition (towerObj A n)
  obtain ⟨θ, hθ, hamp⟩ := exists_unitary_towerAmpLE_eq A n m₀
  have hst : (fusionClosure ℂ (ObjectProperty.singleton A)).IsStableUnderRetracts := by
    rw [fusionClosure_eq_thickClosure]
    exact isStableUnderRetracts_thickClosure _
  have hcls : ∀ a : dec.J, fusionClosure ℂ (ObjectProperty.singleton A) (dec.cls a).out :=
    fun a => (fusionClosure ℂ (ObjectProperty.singleton A)).prop_of_retract
      ⟨dec.v a, dagger (dec.v a), dec.comp_dagger_self a⟩ (fusionClosure_towerObj A n)
  have hζ : ∀ y : towerObj A m₀ ⊗ towerObj A n ⟶ towerObj A m₀ ⊗ towerObj A n,
      y ▷ c ≫ θ.inv ▷ c ≫ z ≫ θ.hom ▷ d = (θ.inv ▷ c ≫ z ≫ θ.hom ▷ d) ≫ y ▷ d := by
    intro y
    have h1 := hz (θ.hom ≫ y ≫ θ.inv)
    have e1 : y ▷ c ≫ θ.inv ▷ c = θ.inv ▷ c ≫ (θ.hom ≫ y ≫ θ.inv) ▷ c := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id_assoc]
    have e2 : (θ.hom ≫ y ≫ θ.inv) ▷ d ≫ θ.hom ▷ d = θ.hom ▷ d ≫ y ▷ d := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    calc y ▷ c ≫ θ.inv ▷ c ≫ z ≫ θ.hom ▷ d
        = (y ▷ c ≫ θ.inv ▷ c) ≫ z ≫ θ.hom ▷ d := by rw [Category.assoc]
      _ = θ.inv ▷ c ≫ ((θ.hom ≫ y ≫ θ.inv) ▷ c ≫ z) ≫ θ.hom ▷ d := by
          rw [e1, Category.assoc, Category.assoc]
      _ = θ.inv ▷ c ≫ z ≫ ((θ.hom ≫ y ≫ θ.inv) ▷ d ≫ θ.hom ▷ d) := by
          rw [h1, Category.assoc]
      _ = (θ.inv ▷ c ≫ z ≫ θ.hom ▷ d) ≫ y ▷ d := by
          rw [e2]
          simp only [Category.assoc]
  obtain ⟨φ, hφ⟩ := hstab (towerObj A n) (fun a => ⟨dec.cls a, hcls a⟩) dec.v
    dec.comp_dagger_self dec.comp_dagger_of_ne dec.sum_dagger_comp x hx
    (θ.inv ▷ c ≫ z ≫ θ.hom ▷ d) hζ
  refine ⟨φ, ?_⟩
  have hΔ : (α_ (towerObj A m₀) (towerObj A n) c).hom ≫ towerObj A m₀ ◁ x ≫
        (α_ (towerObj A m₀) (towerObj A n) d).inv - θ.inv ▷ c ≫ z ≫ θ.hom ▷ d =
      (whiskerRightIso θ c).inv ≫ (towerAmpLE A c d (Nat.le_add_right n m₀) x - z) ≫
        (whiskerRightIso θ d).hom := by
    rw [hamp c d x]
    simp only [whiskerRightIso_hom, whiskerRightIso_inv, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.assoc, inv_hom_whiskerRight, Category.comp_id,
      inv_hom_whiskerRight_assoc]
  have hnorm := fpTrace_conj_comp_dagger (whiskerRightIso θ c) (whiskerRightIso θ d)
    (by rw [whiskerRightIso_hom, whiskerRightIso_inv, IsUnitaryFusion.dagger_whiskerRight, hθ])
    (by rw [whiskerRightIso_hom, whiskerRightIso_inv, IsUnitaryFusion.dagger_whiskerRight, hθ])
    (towerAmpLE A c d (Nat.le_add_right n m₀) x - z)
  rw [← hnorm, ← hΔ]
  exact hφ

end TensorCat
