/-
Every object of an indecomposable C*-module category has a standard solution of the conjugate
equations.
-/
import Canon.LambdaLattice.Associated
import Canon.Lemmas.TensorCat.BoundaryDual.Balanced

/-!
# Standard solutions in a C*-module category

* `TensorCat.exists_isStandardSolution`: every object of an indecomposable C*-module category has a
  dual with a standard solution of the conjugate equations.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear

attribute [local instance] selfLeftAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M]

/-- **Standard solutions.**  Every object `m` of an indecomposable C*-module category has a dual
with a standard solution of the conjugate equations. -/
theorem exists_isStandardSolution (hM : IsIndecomposableModuleCategory C M) (m : M) :
    ∃ (conj : M ⥤ C) (_ : conj.LeftLinear C) (rbar : 𝟭 C ⟶ actionRight C m ⋙ conj)
      (r : 𝟭 M ⟶ conj ⋙ actionRight C m) (d : ℝ), IsStandardSolution C m conj rbar r d := by
  obtain ⟨G, hGl, adj, hG, hGμ, hadj, hs⟩ := exists_balanced_rightAdjoint hM m
  let r : 𝟭 M ⟶ G ⋙ actionRight C m :=
    { app := fun n => dagger (dualCounit adj n)
      naturality := fun n n' g => by
        have h := congrArg (fun x => dagger x) (dualCounit_naturality adj (dagger g))
        simp only [dagger_comp, dagger_dagger] at h
        rw [IsUnitaryModuleCategory.dagger_actionHomLeft, ← hG, dagger_dagger] at h
        exact h.symm }
  have hr : ∀ n, dagger (C := M) (X := n) (Y := G.obj n ⊙ₗ m) (r.app n) = dualCounit adj n :=
    fun n => dagger_dagger _
  -- the loops of the unit at every object
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hunit : ∀ (f : m ⟶ m) (t : ℂ), unitLoop adj f = t • 𝟙 (𝟙_ C) → ∀ c : C,
      dualUnit adj c ≫ G.map (c ⊴ₗ f) ≫ dagger (dualUnit adj c) = t • 𝟙 c := fun f t h c => by
    rw [unit_comp_map_comp_dagger adj hG hGμ hadj, h, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  obtain ⟨d, hd, -⟩ := hs (𝟙 m)
  have hd' : (d.re : ℂ) = d := by
    have h : starRingEnd ℂ d • 𝟙 (𝟙_ C) = d • 𝟙 (𝟙_ C) := by
      have h1 := congrArg (fun x => dagger x) hd
      rw [dagger_smul, dagger_id] at h1
      rw [← h1, ← hd]
      simp only [unitLoop, dagger_comp, dagger_dagger, Category.assoc, ← hG _,
        IsUnitaryModuleCategory.dagger_actionHomRight, dagger_id]
    exact Complex.conj_eq_iff_re.1 (smul_id_injective ℂ (id_nonzero (𝟙_ C)) h)
  refine ⟨G, hGl, adj.unit, r, d.re, fun _ _ f => hG f, hGμ, dualUnit_tensor adj hadj,
    dagger_dualCounit_action adj hGμ hadj, fun c => ?_, fun n => ?_, fun c => ?_, fun f => ?_⟩
  · have h := congrArg (fun x => dagger x) (dualUnit_comp_dualCounit adj c)
    simp only [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, dagger_id] at h
    exact h
  · exact (congrArg (fun x => dualUnit adj (G.obj n) ≫ G.map x) (hr n)).trans
      (dualUnit_comp_map_dualCounit adj n)
  · have h := hunit (𝟙 m) d hd c
    rw [actionHomRight_id, G.map_id, Category.id_comp] at h
    rw [hd']
    exact h
  · obtain ⟨t, ht, ht'⟩ := hs f
    refine ⟨t, hunit f t ht, fun n => ?_⟩
    exact (congrArg (fun x => dagger (dualCounit adj n) ≫ G.obj n ⊴ₗ f ≫ x) (hr n)).trans (ht' n)

end TensorCat
