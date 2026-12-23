/-
A positive module trace on an indecomposable semisimple module category.
-/
import Canon.Lemmas.Ostrik.SeparableAlgebra
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.StringNet.Fusion
import Canon.TensorCat.ModuleTrace

/-!
# A positive module trace

Let `C` be a spherical fusion category in which the simple objects have positive dimension.
An indecomposable semisimple module category `M` over `C` is the category of modules over an
algebra of `C`, so that it has a faithful module functor to `C`, and the trace of `C` pulled back
along this functor is a module trace that is positive on the simple objects of `M`.

* `TensorCat.map_actionPartialTrace`: module functors keep partial traces.
-/

universe w v u v₂ u₂ v₃ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction PivotalCategoryB
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] {N : Type u₃}
  [Category.{v₃} N] [MonoidalLeftAction C N]

/-- A functor of module categories keeps partial traces. -/
theorem map_actionPartialTrace (F : M ⥤ N) [F.LeftLinear C] {X : C} {m : M}
    (f : X ⊙ₗ m ⟶ X ⊙ₗ m) :
    F.map (actionPartialTrace f) = actionPartialTrace (μₗ F X m ≫ F.map f ≫ δₗ F X m) := by
  have h1 : ∀ {Y : C} (c : 𝟙_ C ⟶ Y ⊗ X), (λₗ (F.obj m)).inv ≫ c ⊵ₗ F.obj m ≫
      (αₗ Y X (F.obj m)).hom ≫ Y ⊴ₗ μₗ F X m =
        F.map ((λₗ m).inv ≫ c ⊵ₗ m ≫ (αₗ Y X m).hom) ≫ δₗ F Y (X ⊙ₗ m) := fun {Y} c => by
    simp only [Functor.map_comp, Category.assoc]
    rw [← cancel_mono (μₗ F Y (X ⊙ₗ m))]
    simp only [Category.assoc, δₗ_comp_μₗ, Category.comp_id]
    rw [← μₗ_associativity, μₗ_naturality_left_assoc, μₗ_unitality_inv_assoc]
  have h2 : ∀ {Y : C} (e : Y ⊗ X ⟶ 𝟙_ C), Y ⊴ₗ δₗ F X m ≫ (αₗ Y X (F.obj m)).inv ≫
      e ⊵ₗ F.obj m ≫ (λₗ (F.obj m)).hom =
        μₗ F Y (X ⊙ₗ m) ≫ F.map ((αₗ Y X m).inv ≫ e ⊵ₗ m ≫ (λₗ m).hom) := fun {Y} e => by
    simp only [Functor.map_comp]
    rw [← cancel_epi (δₗ F Y (X ⊙ₗ m))]
    simp only [δₗ_comp_μₗ_assoc]
    rw [δₗ_associativity_inv_assoc, ← δₗ_naturality_left_assoc, δₗ_unitality_hom]
  simp only [actionPartialTrace, actionHomRight_comp, Category.assoc]
  rw [reassoc_of% h1, h2]
  simp only [Functor.map_comp, Category.assoc]
  rw [← δₗ_naturality_right_assoc, δₗ_comp_μₗ_assoc]

end Functor

section Existence

open scoped ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]

/-- When the simple objects have positive dimension, so has every nonzero object. -/
theorem scalarDim_pos_of_not_isZero (hpos : ∀ x : SimpleClass C, 0 < scalarDim ℂ x.out) {X : C}
    (hX : ¬ Limits.IsZero X) : 0 < scalarDim ℂ X := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  rw [StringNet.scalarDim_eq_sum_finrank_mul ℂ X]
  obtain ⟨d⟩ := nonempty_decomposition_out ℂ X
  obtain ⟨t, ht⟩ : ∃ t, d.ι t ≠ 0 := by
    by_contra! h
    refine hX ((Limits.IsZero.iff_id_eq_zero X).2 ?_)
    rw [← d.total]
    exact Finset.sum_eq_zero fun t _ => by rw [h t, Limits.comp_zero]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (by positivity) (hpos i).le)
    ⟨d.idx t, Finset.mem_univ _, mul_pos ?_ (hpos _)⟩
  have : Module.Finite ℂ ((d.idx t).out ⟶ X) := IsLocallyFinite.finite_hom _ _
  have : Nontrivial ((d.idx t).out ⟶ X) := ⟨d.ι t, 0, ht⟩
  exact_mod_cast Module.finrank_pos

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [ActionLinear ℂ C M] [IsLocallyFinite ℂ M] [IsSemisimple M]

/-- **A positive module trace.** An indecomposable semisimple module category over a spherical
fusion category with positive dimensions has a module trace that is positive on the simple
objects. -/
theorem exists_moduleTrace_pos (hpos : ∀ x : SimpleClass C, 0 < scalarDim ℂ x.out)
    (hM : IsIndecomposableModuleCategory C M) :
    ∃ Θ : ModuleTrace ℂ C M, ∀ m : M, Simple m → 0 < Θ.tr m (𝟙 m) := by
  have hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsFusion.unit_end
  obtain ⟨A, -, F, hF, hadd, hlin, heq⟩ :=
    Ostrik.exists_isSeparableAlgebra_rightMod_equivalence ℂ hM
  let tr : ∀ m : M, (m ⟶ m) →ₗ[ℂ] ℂ := fun m =>
    { toFun := fun f => StateSum.scalarTraceForm ℂ _ (F.map f).1
      map_add' := fun f g => by
        rw [F.map_add]
        exact map_add (StateSum.scalarTraceForm ℂ _) (F.map f).1 (F.map g).1
      map_smul' := fun r f => by
        rw [F.map_smul]
        exact map_smul (StateSum.scalarTraceForm ℂ _) r (F.map f).1 }
  have htr : ∀ m (f : m ⟶ m), tr m f = scalarTrace ℂ (F.map f).1 := fun m f =>
    StateSum.scalarTraceForm_apply ℂ hu _
  have hcomm : ∀ {m n : M} (f : m ⟶ n) (g : n ⟶ m), tr m (f ≫ g) = tr n (g ≫ f) := fun f g => by
    rw [htr, htr, F.map_comp, F.map_comp]
    exact scalarTrace_comp_comm ℂ (F.map f).1 (F.map g).1
  have hp : ∀ m : M, Simple m → 0 < tr m (𝟙 m) := fun m hm => by
    rw [htr, F.map_id]
    refine scalarDim_pos_of_not_isZero hpos fun h => id_nonzero m (F.map_injective ?_)
    exact Subtype.ext (h.eq_of_src _ _)
  refine ⟨{
    tr := tr
    tr_comm := hcomm
    nondegenerate := fun {m n} f hf => ?_
    tr_action := fun X m f => ?_ }, hp⟩
  · by_contra h0
    have : Limits.HasKernels M := IsLocallyFinite.hasKernels ℂ M
    obtain ⟨d⟩ := nonempty_decomposition_out ℂ m
    obtain ⟨e⟩ := nonempty_decomposition_out ℂ n
    obtain ⟨t, ht⟩ : ∃ t, d.ι t ≫ f ≠ 0 := by
      by_contra! h
      refine h0 ?_
      rw [← Category.id_comp f, ← d.total, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun t _ => by rw [Category.assoc, h t, Limits.comp_zero]
    obtain ⟨s, hs⟩ : ∃ s, (d.ι t ≫ f) ≫ e.π s ≠ 0 := by
      by_contra! h
      refine ht ?_
      rw [← Category.comp_id (d.ι t ≫ f), ← e.total, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun s _ => by rw [← Category.assoc, h s, Limits.zero_comp]
    have := isIso_of_hom_simple hs
    have h := hf (e.π s ≫ inv ((d.ι t ≫ f) ≫ e.π s) ≫ d.ι t)
    rw [← Category.assoc, ← Category.assoc, hcomm, ← Category.assoc, ← Category.assoc,
      IsIso.hom_inv_id] at h
    exact (hp _ inferInstance).ne' h
  · rw [htr, htr, map_actionPartialTrace]
    refine (congrArg (scalarTrace ℂ) (?_ : (F.map f).1 =
      ((F.map f).1 ≫ (δₗ F X m).1) ≫ (μₗ F X m).1)).trans
        ((scalarTrace_comp_comm ℂ _ _).trans (congrArg (endScalar ℂ) ?_))
    · exact ((congrArg Subtype.val (show (F.map f ≫ δₗ F X m) ≫ μₗ F X m = F.map f by simp))).symm
    · refine (leftTrace_tensor (μₗ F X m ≫ F.map f ≫ δₗ F X m).1).trans (congrArg leftTrace ?_)
      simp only [Pivotal.leftPartialTrace]
      rfl

end Existence

end TensorCat
