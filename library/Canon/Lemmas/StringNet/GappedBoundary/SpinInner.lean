import Canon.Lemmas.StringNet.GappedBoundary.StandardSolution

/-!
# The inner product of the spins at a boundary vertex and the Morita context

Let `C` be a C*-fusion category and `M` an indecomposable C*-module category. A spin at a boundary
vertex is a morphism `m ⟶ x ⊙ n` or `x ⊙ m ⟶ n` of `M`. In the Morita context of `C` and `M` the
formula of a bulk vertex makes sense for it: the inner product of `η` and `ξ` is the closed diagram
of `ξ` and `η†` divided by the root of the product of the three quantum dimensions.

* `StringNet.boundarySpinInner_iff_exists_dual`: the bulk edge leaves the vertex.
* `StringNet.boundarySpinInner_merge_iff_exists_dual`: the bulk edge comes in.
-/

universe v u u₂

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open PivotalCategoryB (scalarDim)

attribute [local instance] selfLeftAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [hM : IsCStarModuleCategory C M]

/-- The loop of a dual of the boundary label `m` with an endomorphism `f` of `m` on it is the
quantum dimension of `m` times the scalar `f`. -/
theorem eq_endScalar_iff_exists_dual (hi : IsIndecomposableModuleCategory C M) {m : M} [Simple m]
    (f : m ⟶ m) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((boundaryDim C m / r : ℝ) : ℂ) * endScalar ℂ f = z ↔
      ∃ (G : M ⥤ C) (_ : G.LeftLinear C) (adj : actionRight C m ⊣ G),
        (∀ (n n' : M) (g : n ⟶ n'), G.map (dagger g) = dagger (G.map g)) ∧
        (∀ (c : C) (n : M), dagger (μₗ G c n) = δₗ G c n) ∧
        (∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ adj.counit.app (c ⊙ₗ n) =
          (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ adj.counit.app n) ∧
        (∀ g : m ⟶ m, ∃ t : ℂ,
          adj.unit.app (𝟙_ C) ≫ G.map (𝟙_ C ⊴ₗ g) ≫ dagger (adj.unit.app (𝟙_ C)) = t • 𝟙 (𝟙_ C) ∧
            ∀ n : M, dagger (adj.counit.app n) ≫ G.obj n ⊴ₗ g ≫ adj.counit.app n = t • 𝟙 n) ∧
        adj.unit.app (𝟙_ C) ≫ G.map (𝟙_ C ⊴ₗ f) ≫ dagger (adj.unit.app (𝟙_ C)) =
          (r * z) • 𝟙 (𝟙_ C) := by
  have := hM.toIsModuleCategory.toIsLocallyFinite
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have key (G : M ⥤ C) [G.LeftLinear C] (adj : actionRight C m ⊣ G)
      (hG : ∀ (n n' : M) (g : n ⟶ n'), G.map (dagger g) = dagger (G.map g))
      (hGμ : ∀ (c : C) (n : M), dagger (μₗ G c n) = δₗ G c n)
      (hadj : ∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ adj.counit.app (c ⊙ₗ n) =
        (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ adj.counit.app n)
      (hs : ∀ g : m ⟶ m, ∃ t : ℂ, unitLoop adj g = t • 𝟙 (𝟙_ C) ∧
        ∀ n : M, counitLoop adj g n = t • 𝟙 n) :
      unitLoop adj f = (r * (((boundaryDim C m / r : ℝ) : ℂ) * endScalar ℂ f)) • 𝟙 (𝟙_ C) := by
    have hf : endScalar ℂ f • 𝟙 m = f :=
      endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ m) f
    have h := unitLoop_id_eq_boundaryDim adj (fun _ _ g => hG _ _ g) hGμ hadj hs
    have h' : unitLoop adj f = endScalar ℂ f • unitLoop adj (𝟙 m) := by
      conv_lhs => rw [← hf]
      rw [unitLoop, unitLoop, ActionLinear.actionHomRight_smul, map_smul_of_rightAdjoint adj,
        Linear.smul_comp, Linear.comp_smul]
    rw [h', h, smul_smul, Complex.ofReal_div]
    congr 1
    field_simp
  constructor
  · rintro rfl
    obtain ⟨G, hGl, adj, hG, hGμ, hadj, hs⟩ := exists_balanced_rightAdjoint hi m
    exact ⟨G, hGl, adj, fun _ _ g => hG g, hGμ, hadj, hs, key G adj (fun _ _ g => hG g) hGμ hadj hs⟩
  · rintro ⟨G, _, adj, hG, hGμ, hadj, hs, h⟩
    exact mul_left_cancel₀ hr' (smul_id_injective ℂ (id_ne_zero_of_bijective_algebraMap
      (IsFusion.unit_end (k := ℂ) (C := C))) ((key G adj hG hGμ hadj hs).symm.trans h))

variable {x : C} {m n : M} [Simple x] [Simple m] [Simple n]

omit [DaggerCategory C] [IsCStarFusion C] [DaggerCategory M] in
/-- The root of the product of the three quantum dimensions at a boundary vertex is positive. -/
theorem sqrt_dim_mul_dim_mul_dim_pos (x : C) (m n : M) [Simple x] [Simple m] [Simple n]
    [IsModuleCategory ℂ C M] : 0 < √(‖scalarDim ℂ x‖ * boundaryDim C m * boundaryDim C n) :=
  Real.sqrt_pos.2 (mul_pos (mul_pos (FurtherNotions.GappedBoundary.norm_scalarDim_pos x)
    (boundaryDim_pos m)) (boundaryDim_pos n))

/-- **The inner product of the spins at a boundary vertex, as the source defines it.** For a bulk
edge `x` that leaves the boundary, `z` is the inner product of `η, ξ : m ⟶ x ⊙ n` if and only if
`√(d_x d_m d_n) z` is the closed diagram of `ξ` and `η†` for the spherical dual `m̄` of `m` in the
Morita context of `C` and `M`, given as the module functor `G : n ↦ n ⊗ m̄`. -/
theorem boundarySpinInner_iff_exists_dual (hi : IsIndecomposableModuleCategory C M)
    (η ξ : m ⟶ x ⊙ₗ n) (z : ℂ) :
    (boundarySpinInner true x m n).inner η ξ = z ↔
      ∃ (G : M ⥤ C) (_ : G.LeftLinear C) (adj : actionRight C m ⊣ G),
        (∀ (n n' : M) (g : n ⟶ n'), G.map (dagger g) = dagger (G.map g)) ∧
        (∀ (c : C) (n : M), dagger (μₗ G c n) = δₗ G c n) ∧
        (∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ adj.counit.app (c ⊙ₗ n) =
          (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ adj.counit.app n) ∧
        (∀ g : m ⟶ m, ∃ t : ℂ,
          adj.unit.app (𝟙_ C) ≫ G.map (𝟙_ C ⊴ₗ g) ≫ dagger (adj.unit.app (𝟙_ C)) = t • 𝟙 (𝟙_ C) ∧
            ∀ n : M, dagger (adj.counit.app n) ≫ G.obj n ⊴ₗ g ≫ adj.counit.app n = t • 𝟙 n) ∧
        adj.unit.app (𝟙_ C) ≫ G.map (𝟙_ C ⊴ₗ (ξ ≫ dagger η)) ≫ dagger (adj.unit.app (𝟙_ C)) =
          (√(‖scalarDim ℂ x‖ * boundaryDim C m * boundaryDim C n) * z) • 𝟙 (𝟙_ C) :=
  eq_endScalar_iff_exists_dual hi (ξ ≫ dagger η) (sqrt_dim_mul_dim_mul_dim_pos x m n) z

/-- The same for a bulk edge `x` that comes in: `z` is the inner product of `η, ξ : x ⊙ m ⟶ n` if
and only if `√(d_x d_m d_n) z` is the closed diagram of `ξ` and `η†` for the dual of `n`. -/
theorem boundarySpinInner_merge_iff_exists_dual (hi : IsIndecomposableModuleCategory C M)
    (η ξ : x ⊙ₗ m ⟶ n) (z : ℂ) :
    (boundarySpinInner false x m n).inner η ξ = z ↔
      ∃ (G : M ⥤ C) (_ : G.LeftLinear C) (adj : actionRight C n ⊣ G),
        (∀ (m m' : M) (g : m ⟶ m'), G.map (dagger g) = dagger (G.map g)) ∧
        (∀ (c : C) (m : M), dagger (μₗ G c m) = δₗ G c m) ∧
        (∀ (c : C) (m : M), μₗ G c m ⊵ₗ n ≫ adj.counit.app (c ⊙ₗ m) =
          (αₗ c (G.obj m) n).hom ≫ c ⊴ₗ adj.counit.app m) ∧
        (∀ g : n ⟶ n, ∃ t : ℂ,
          adj.unit.app (𝟙_ C) ≫ G.map (𝟙_ C ⊴ₗ g) ≫ dagger (adj.unit.app (𝟙_ C)) = t • 𝟙 (𝟙_ C) ∧
            ∀ m : M, dagger (adj.counit.app m) ≫ G.obj m ⊴ₗ g ≫ adj.counit.app m = t • 𝟙 m) ∧
        adj.unit.app (𝟙_ C) ≫ G.map (𝟙_ C ⊴ₗ (dagger η ≫ ξ)) ≫ dagger (adj.unit.app (𝟙_ C)) =
          (√(‖scalarDim ℂ x‖ * boundaryDim C m * boundaryDim C n) * z) • 𝟙 (𝟙_ C) := by
  rw [← eq_endScalar_iff_exists_dual hi (dagger η ≫ ξ) (sqrt_dim_mul_dim_mul_dim_pos x m n) z]
  change ((boundaryDim C n / _ : ℝ) : ℂ) * endScalar ℂ (dagger η ≫ dagger (dagger ξ)) = z ↔ _
  rw [dagger_dagger]

end StringNet
