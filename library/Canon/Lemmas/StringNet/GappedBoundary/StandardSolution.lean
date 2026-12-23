import Canon.LambdaLattice.Associated
import Canon.Lemmas.TensorCat.BoundaryDual.Balanced
import Canon.Lemmas.TensorCat.BoundaryDual.Dimension
import Canon.Lemmas.TensorCat.CStar.PivotalDimension
import Canon.StringNet.GappedBoundary.Model.Space

/-!
# The quantum dimension of a boundary label and the Morita context

Let `C` be a C*-fusion category and `M` a C*-module category. In the Morita context of `C` and the
module endofunctors of `M`, the dual of an object `m` of `M` is the module functor `n ↦ n ⊗ m̄`
from `M` to `C`, right adjoint to `c ↦ c ⊗ m`, with equal traces of `m` and `m̄`. The loop of this
dual, the quantum dimension of `m` in the Morita context, is `StringNet.boundaryDim C m`.

* `StringNet.eq_boundaryDim_iff_exists_dual`: the comparison.
* `StringNet.eq_boundaryDim_of_isStandardSolution`: the same for a standard solution of the
  conjugate equations.
-/

universe v u u₂

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open PivotalCategoryB (scalarDim)

attribute [local instance] selfLeftAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The quantum dimension of `m` is the square root of the dimension of an object `m ⊗ m̄` that
represents the morphisms `c ⊗ m ⟶ m`. -/
theorem boundaryDim_eq_sqrt_FPdim {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction C M] [IsModuleCategory ℂ C M] {m : M} {A : C}
    (hA : ∀ c : C, Module.finrank ℂ (c ⊙ₗ m ⟶ m) = Module.finrank ℂ (c ⟶ A)) :
    boundaryDim C m = √(FPdim A) := by
  have : Finite (TensorCat.SimpleClass C) := TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  rw [boundaryDim, FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ, finsum_eq_sum_of_fintype]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [hA, norm_scalarDim_eq_FPdim, mul_comm]

section Dual

variable {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M]

omit [RigidCategory C] [PivotalCategoryB C] in
/-- Coevaluations `η c : c ⟶ (c ⊗ m) ⊗ m̄` and `r n : n ⟶ (n ⊗ m̄) ⊗ m` that satisfy the conjugate
equations make the unitary module functor `G : n ↦ n ⊗ m̄` right adjoint to `c ↦ c ⊗ m`. -/
theorem exists_adjunction_of_dagger {m : M} {G : M ⥤ C} [G.LeftLinear C]
    {η : ∀ c : C, c ⟶ G.obj (c ⊙ₗ m)} {r : ∀ n : M, n ⟶ G.obj n ⊙ₗ m} (hG : IsDaggerFunctor G)
    (hGμ : ∀ (c : C) (n : M), dagger (μₗ G c n) = δₗ G c n)
    (hη : ∀ {c c' : C} (f : c ⟶ c'), f ≫ η c' = η c ≫ G.map (f ⊵ₗ m))
    (hr : ∀ {n n' : M} (f : n ⟶ n'), f ≫ r n' = r n ≫ G.map f ⊵ₗ m)
    (hr' : ∀ (c : C) (n : M), r (c ⊙ₗ n) =
      c ⊴ₗ r n ≫ (αₗ c (G.obj n) m).inv ≫ μₗ G c n ⊵ₗ m)
    (h1 : ∀ c : C, r (c ⊙ₗ m) ≫ dagger (η c) ⊵ₗ m = 𝟙 (c ⊙ₗ m))
    (h2 : ∀ n : M, η (G.obj n) ≫ G.map (dagger (r n)) = 𝟙 (G.obj n)) :
    ∃ adj : actionRight C m ⊣ G, (∀ c, dualUnit adj c = η c) ∧
      (∀ n, dagger (dualCounit adj n) = r n) ∧
      ∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ dualCounit adj (c ⊙ₗ n) =
        (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ dualCounit adj n := by
  have h3 {n n' : M} (f : n ⟶ n') : G.map f ⊵ₗ m ≫ dagger (r n') = dagger (r n) ≫ f := by
    have h := congrArg dagger (hr (dagger f))
    rw [dagger_comp, dagger_comp, dagger_dagger, hG, IsUnitaryModuleCategory.dagger_actionHomLeft,
      dagger_dagger] at h
    exact h.symm
  have h4 : ∀ c : C, η c ⊵ₗ m ≫ dagger (r (c ⊙ₗ m)) = 𝟙 (c ⊙ₗ m) := fun c => by
    have h := congrArg dagger (h1 c)
    rwa [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, dagger_dagger, dagger_id] at h
  refine ⟨Adjunction.mkOfUnitCounit
    { unit := { app := η, naturality := fun _ _ f => hη f }
      counit := { app := fun n => dagger (r n), naturality := fun _ _ f => h3 f }
      left_triangle := ?_
      right_triangle := ?_ }, fun _ => rfl, fun n => dagger_dagger (r n), fun c n => ?_⟩
  · ext c
    exact (congrArg (η c ⊵ₗ m ≫ ·) (Category.id_comp (dagger (r (c ⊙ₗ m))))).trans (h4 c)
  · ext n
    exact (congrArg (η (G.obj n) ≫ ·) (Category.id_comp (G.map (dagger (r n))))).trans (h2 n)
  · change μₗ G c n ⊵ₗ m ≫ dagger (r (c ⊙ₗ n)) = (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ dagger (r n)
    rw [hr', dagger_comp, dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, hGμ,
      IsUnitaryModuleCategory.dagger_actionAssocIso_inv,
      IsUnitaryModuleCategory.dagger_actionHomRight, Category.assoc, ← comp_actionHomLeft_assoc,
      Functor.LeftLinear.μₗ_comp_δₗ, id_actionHomLeft, Category.id_comp]

/-- The loop of a balanced dual of `m` is the quantum dimension of `m`. -/
theorem unitLoop_id_eq_boundaryDim {m : M} {G : M ⥤ C} [G.LeftLinear C] (adj : actionRight C m ⊣ G)
    (hG : IsDaggerFunctor G) (hGμ : ∀ (c : C) (n : M), dagger (μₗ G c n) = δₗ G c n)
    (hadj : ∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ dualCounit adj (c ⊙ₗ n) =
      (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ dualCounit adj n)
    (hs : ∀ f : m ⟶ m, ∃ t : ℂ,
      unitLoop adj f = t • 𝟙 (𝟙_ C) ∧ ∀ n : M, counitLoop adj f n = t • 𝟙 n) :
    unitLoop adj (𝟙 m) = (boundaryDim C m : ℂ) • 𝟙 (𝟙_ C) := by
  rw [boundaryDim_eq_sqrt_FPdim fun c => finrank_action_hom_eq adj c m]
  exact unitLoop_id_eq_sqrt_FPdim adj hG hGμ hadj hs

/-- **The quantum dimension of a boundary label.** Let `m` be an object of an indecomposable
C*-module category `M` over `C`. A real number `d` is its quantum dimension if and only if `m` has a
dual in the Morita context of `C` and `M` for which the traces of `m` and its dual agree and whose
loop is `d`. The dual `m̄` is given as the unitary module functor `G : n ↦ n ⊗ m̄`, right adjoint to
`c ↦ c ⊗ m`. -/
theorem eq_boundaryDim_iff_exists_dual (hM : IsIndecomposableModuleCategory C M) (m : M) (d : ℝ) :
    d = boundaryDim C m ↔
      ∃ (G : M ⥤ C) (_ : G.LeftLinear C) (adj : actionRight C m ⊣ G),
        (∀ (n n' : M) (f : n ⟶ n'), G.map (dagger f) = dagger (G.map f)) ∧
        (∀ (c : C) (n : M), dagger (μₗ G c n) = δₗ G c n) ∧
        (∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ adj.counit.app (c ⊙ₗ n) =
          (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ adj.counit.app n) ∧
        (∀ f : m ⟶ m, ∃ t : ℂ,
          adj.unit.app (𝟙_ C) ≫ G.map (𝟙_ C ⊴ₗ f) ≫ dagger (adj.unit.app (𝟙_ C)) = t • 𝟙 (𝟙_ C) ∧
            ∀ n : M, dagger (adj.counit.app n) ≫ G.obj n ⊴ₗ f ≫ adj.counit.app n = t • 𝟙 n) ∧
        adj.unit.app (𝟙_ C) ≫ dagger (adj.unit.app (𝟙_ C)) = (d : ℂ) • 𝟙 (𝟙_ C) := by
  have key (G : M ⥤ C) (adj : actionRight C m ⊣ G) :
      unitLoop adj (𝟙 m) = dualUnit adj (𝟙_ C) ≫ dagger (dualUnit adj (𝟙_ C)) := by
    rw [unitLoop, actionHomRight_id, G.map_id, Category.id_comp]
  constructor
  · rintro rfl
    obtain ⟨G, hGl, adj, hG, hGμ, hadj, hs⟩ := exists_balanced_rightAdjoint hM m
    exact ⟨G, hGl, adj, fun _ _ f => hG f, hGμ, hadj, hs,
      (key G adj).symm.trans (unitLoop_id_eq_boundaryDim adj hG hGμ hadj hs)⟩
  · rintro ⟨G, _, adj, hG, hGμ, hadj, hs, hd⟩
    exact Complex.ofReal_injective (smul_id_injective ℂ (id_ne_zero_of_bijective_algebraMap
      (IsFusion.unit_end (k := ℂ) (C := C))) (hd.symm.trans ((key G adj).symm.trans
        (unitLoop_id_eq_boundaryDim adj (fun _ _ f => hG _ _ f) hGμ hadj hs))))

end Dual

/-- The dimension of a standard solution of the conjugate equations for `m` is its quantum
dimension. -/
theorem eq_boundaryDim_of_isStandardSolution {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] [IsCStarModuleCategory C M] {m : M}
    {conj : M ⥤ C} [conj.LeftLinear C] {rbar : 𝟭 C ⟶ actionRight C m ⋙ conj}
    {r : 𝟭 M ⟶ conj ⋙ actionRight C m} {d : ℝ} (hd : IsStandardSolution C m conj rbar r d) :
    d = boundaryDim C m := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8⟩ := hd
  obtain ⟨adj, hη, hε, hadj⟩ := exists_adjunction_of_dagger (η := fun c => rbar.app c)
    (r := fun n => r.app n) (fun _ _ f => h1 _ _ f) h2 (fun f => rbar.naturality f)
    (fun f => r.naturality f) h4 h5 h6
  have key := unitLoop_id_eq_boundaryDim adj (fun _ _ f => h1 _ _ f) h2 hadj fun f => by
    obtain ⟨t, ht, ht'⟩ := h8 f
    refine ⟨t, ?_, fun n => ?_⟩
    · rw [unitLoop, hη]
      exact ht _
    · rw [counitLoop, hε, ← dagger_dagger (dualCounit adj n), hε]
      exact ht' n
  rw [unitLoop, actionHomRight_id, conj.map_id, Category.id_comp, hη] at key
  exact Complex.ofReal_injective (smul_id_injective ℂ (id_ne_zero_of_bijective_algebraMap
    (IsFusion.unit_end (k := ℂ) (C := C))) ((h7 (𝟙_ C)).symm.trans key))

end StringNet
