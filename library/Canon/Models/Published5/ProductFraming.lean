/-
Framings of subsets of a product of a normed space with the line.
-/
import Canon.Lemmas.Manifold.CurveFraming
import Canon.Manifold.CurveFraming

/-!
# Framings in a thickened normed space

The thickened surface `F × ℝ` over a normed space `F` is a product of two manifolds and itself a
normed space.  Framings of its subsets are the same for both.
-/

open Set Filter
open scoped Topology Manifold

namespace Published5

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The framings of a subset of `F × ℝ` are the same for the product of the two manifolds and for
the normed space. -/
theorem isCurveFraming_prod_iff (K : Set (F × ℝ)) (v : K → F × ℝ) :
    Manifold.IsCurveFraming (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) K v ↔
      Manifold.IsCurveFraming 𝓘(ℝ, F × ℝ) K v := by
  have key : ∀ (J : ModelWithCorners ℝ (F × ℝ) (F × ℝ)) (cs : ChartedSpace (F × ℝ) (F × ℝ))
      (hm : IsManifold J 1 (F × ℝ)), J = 𝓘(ℝ, F × ℝ) → cs = chartedSpaceSelf (F × ℝ) →
      (Manifold.IsCurveFraming J K v ↔
        @Manifold.IsCurveFraming (F × ℝ) _ _ (F × ℝ) _ 𝓘(ℝ, F × ℝ) (F × ℝ) _
          (chartedSpaceSelf (F × ℝ)) inferInstance K v) := by
    rintro _ _ _ rfl rfl
    exact Iff.rfl
  exact key _ _ _ modelWithCornersSelf_prod.symm chartedSpaceSelf_prod

/-- A continuous field along a subset `K` of `F × ℝ` is a framing when it is nowhere a multiple of
the velocity of a curve that stays in `K`. -/
theorem isCurveFraming_of_hasDerivAt {K : Set (F × ℝ)} {v : K → F × ℝ} (hv : Continuous v)
    (h : ∀ (γ : ℝ → F × ℝ) (h : ∀ᶠ t in 𝓝[≥] 0, γ t ∈ K) (w : F × ℝ), HasDerivAt γ w 0 →
      ∀ c : ℝ, v ⟨γ 0, h.self_of_nhdsWithin self_mem_Ici⟩ ≠ c • w) :
    Manifold.IsCurveFraming (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) K v := by
  refine (isCurveFraming_prod_iff K v).2
    ⟨Manifold.continuous_tangentBundle_mk_iff.2 ⟨continuous_subtype_val, hv⟩,
      fun γ hγ hd c hc => ?_⟩
  obtain ⟨γ', w, h1, h2, h3⟩ := Manifold.exists_hasDerivAt_of_eq_smul_mfderivWithin hd hc
  have hγ' : ∀ᶠ t in 𝓝[≥] 0, γ' t ∈ K := by
    filter_upwards [hγ, self_mem_nhdsWithin] with t ht ht0
    rwa [h2 t ht0]
  exact h γ' hγ' w h1 c ((congrArg v (Subtype.ext (h2 0 le_rfl))).trans h3)

end Published5
