/-
Smooth forms on the compactified configuration space.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Space

/-!
# Smooth forms on the compactified configuration space

The forms on configurations of distinct points that are called smooth on the compactified
configurations are the restrictions of the smooth forms on the compactified configuration space, a
manifold with corners.

## Main results

* `QuantisationTheory.BVBFV.isSmoothOnCompactification_iff_exists_compactified`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV Jacobi.Compactification

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N] {e : EuclideanEmbedding n N}

namespace CompactifiedConfigurations

/-- The derivative of the points of a compactified configuration. -/
def pointsDeriv (z : CompactifiedConfigurations e m) :
    EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] PowerVector n m :=
  ContinuousLinearMap.pi fun i =>
    mfderiv (modelWithCornersEuclideanQuadrant (m * n)) (𝓡 n) (fun z => points z i) z

/-- The inclusion has at distinct points the derivative of their blow-up. -/
theorem mfderiv_val {z : CompactifiedConfigurations e m} (hz : Injective (points z)) :
    (mfderiv (modelWithCornersEuclideanQuadrant (m * n)) 𝓘(ℝ, BlowupSpace e.dim m)
      (fun z : CompactifiedConfigurations e m => z.1) z :
        EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] BlowupSpace e.dim m) =
      (blowupTangent e.toFun (points z)).comp (pointsDeriv z) := by
  set I := modelWithCornersEuclideanQuadrant (m * n)
  set L : EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] BlowupSpace e.dim m :=
    mfderiv I 𝓘(ℝ, BlowupSpace e.dim m) (fun z : CompactifiedConfigurations e m => z.1) z with hL
  have hval : HasMFDerivAt I 𝓘(ℝ, BlowupSpace e.dim m)
      (fun z : CompactifiedConfigurations e m => z.1) z L :=
    ((contMDiff_val z).mdifferentiableAt (by simp)).hasMFDerivAt
  have hpos (z : CompactifiedConfigurations e m) : e.toFun ∘ points z = z.1.1 :=
    funext fun i => toFun_points z i
  -- the positions
  have h1 (v : EuclideanSpace ℝ (Fin (m * n))) :
      (L v).1 = embeddingTangent e.toFun (points z) (pointsDeriv z v) := funext fun i => by
    have h := (((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ
      (Fin m → EuclideanSpace ℝ (Fin e.dim)) (Finset (Fin m) → Fin m →
        EuclideanSpace ℝ (Fin e.dim)))).hasMFDerivAt (x := z.1)).comp z hval
    have h' := ((e.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt (x := points z i)).comp z
      ((contMDiff_points i z).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show e.toFun ∘ (fun z => points z i) = fun z : CompactifiedConfigurations e m => z.1.1 i
      from funext fun z => toFun_points z i] at h'
    exact DFunLike.congr_fun (hasMFDerivAt_unique h h') v
  -- the blow-up
  have h2 (v : EuclideanSpace ℝ (Fin (m * n))) : L v = fderiv ℝ blowupMap z.1.1 (L v).1 := by
    have hz' : Injective z.1.1 := hpos z ▸ e.isEmbedding.injective.comp hz
    have h : HasMFDerivAt I 𝓘(ℝ, BlowupSpace e.dim m)
        ((fun z : BlowupSpace e.dim m => blowupMap z.1) ∘
          fun z : CompactifiedConfigurations e m => z.1) z _ :=
      (hasMFDerivAt_iff_hasFDerivAt.2 (((contDiffAt_blowupMap hz').differentiableAt
        (by simp)).hasFDerivAt.comp z.1 hasFDerivAt_fst)).comp z hval
    refine DFunLike.congr_fun (hasMFDerivAt_unique hval (h.congr_of_eventuallyEq ?_)) v
    filter_upwards [contMDiff_val.continuous.continuousAt.preimage_mem_nhds
      (isOpen_injective_fst.mem_nhds hz')] with z' hz'
    have hi : Injective (points z') := fun a b h => hz' (by rw [← hpos, comp_apply, h]; rfl)
    exact (hpos z' ▸ blowupMap_points hi).symm
  ext1 v
  rw [h2, h1, ← hpos]
  rfl

/-- At distinct points the derivative of the points is onto. -/
theorem surjective_pointsDeriv {z : CompactifiedConfigurations e m} (hz : Injective (points z)) :
    Surjective (pointsDeriv z) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (pointsDeriv z).toLinearMap)
    (by rw [finrank_euclideanSpace_fin, Module.finrank_pi_fintype]; simp)).1 fun v v' h => ?_
  refine injective_mfderiv_val z ((DFunLike.congr_fun (mfderiv_val hz) v).trans
    (Eq.trans ?_ (DFunLike.congr_fun (mfderiv_val hz) v').symm))
  exact congrArg (blowupTangent e.toFun (points z)) h

/-- The restriction of a form on the space of blown-up configurations. -/
theorem pullback_val_apply (Θ : BlowupSpace e.dim m → BlowupSpace e.dim m [⋀^Fin d]→L[ℝ] ℝ)
    {z : CompactifiedConfigurations e m} (hz : Injective (points z))
    (v : Fin d → EuclideanSpace ℝ (Fin (m * n))) :
    Manifold.pullback (modelWithCornersEuclideanQuadrant (m * n)) 𝓘(ℝ, BlowupSpace e.dim m)
      (fun z : CompactifiedConfigurations e m => z.1) Θ z v =
        blowupPullback e.toFun Θ (points z) fun j => pointsDeriv z (v j) := by
  have h (x : BlowupSpace e.dim m) (hx : x = z.1) : Θ z.1 (fun j =>
      (blowupTangent e.toFun (points z)).comp (pointsDeriv z) (v j)) =
        Θ x fun j => blowupTangent e.toFun (points z) (pointsDeriv z (v j)) := by
    subst hx
    rfl
  rw [← mfderiv_val hz] at h
  exact h _ (blowupMap_points hz)

end CompactifiedConfigurations

open CompactifiedConfigurations

/-- **The smooth forms on the compactified configurations** of a closed manifold are the
restrictions of the smooth forms on the compactified configuration space, a manifold with
corners. -/
theorem isSmoothOnCompactification_iff_exists_compactified (e : EuclideanEmbedding n N)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} :
    IsSmoothOnCompactification κ ↔ ∃ θ : (z : CompactifiedConfigurations e m) →
        TangentSpace (modelWithCornersEuclideanQuadrant (m * n)) z [⋀^Fin d]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (modelWithCornersEuclideanQuadrant (m * n)) θ ∧
        ∀ z, Injective (points z) → ∀ v, θ z v = κ (points z) fun j i =>
          (mfderiv (modelWithCornersEuclideanQuadrant (m * n)) (𝓡 n) (fun z => points z i) z (v j) :
            EuclideanSpace ℝ (Fin n)) := by
  set I := modelWithCornersEuclideanQuadrant (m * n)
  constructor
  · intro hκ
    obtain ⟨Θ, hΘ, hκΘ⟩ := hκ e.dim e.toFun e.contMDiff e.isEmbedding e.injective_mfderiv
    refine ⟨Manifold.pullback I 𝓘(ℝ, BlowupSpace e.dim m)
      (fun z : CompactifiedConfigurations e m => z.1) Θ,
      Manifold.IsSmoothForm.pullback ((Manifold.isSmoothForm_self_iff Θ).2 hΘ) contMDiff_val,
      fun z hz v => (pullback_val_apply Θ hz v).trans (hκΘ (points z) hz _).symm⟩
  · rintro ⟨θ, hθ, hθκ⟩
    obtain ⟨Θ, hΘ, rfl⟩ := exists_contDiff_pullback_val_eq
      (fun z : compactified e.toFun m => slice z) isClosed_closure θ hθ
    have hκΘ (y : Fin m → N) (hy : Injective y) (w : Fin d → PowerVector n m) :
        κ y w = blowupPullback e.toFun Θ y w := by
      obtain ⟨z, rfl, -⟩ := existsUnique_points_eq (e := e) hy
      choose v hv using fun j => surjective_pointsDeriv hy (w j)
      obtain rfl : (fun j => pointsDeriv z (v j)) = w := funext hv
      exact (hθκ z hy v).symm.trans (pullback_val_apply Θ hy v)
    intro D' ε' h₁' h₂' h₃'
    obtain ⟨Θ', hΘ', h'⟩ := exists_blowupPullback_eq e.contMDiff e.isEmbedding.injective
      e.injective_mfderiv h₁' h₂'.injective h₃' hΘ
    exact ⟨Θ', hΘ', fun y hy w => (hκΘ y hy w).trans (h' y hy w)⟩

end QuantisationTheory.BVBFV

end
