/-
The height and the projection of a collar.
-/
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.OutwardMinimum

/-!
# The coordinates of a collar

A collar of the boundary of a manifold has a height and a projection to the boundary, which together
are a submersion.  The height decreases in the outward directions.

## Main results

* `Manifold.exists_collarCoordinates`: the height and the projection.
-/

open Function Set
open scoped ContDiff Manifold

namespace Manifold

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] {EN : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [Nonempty N]

/-- **The height and the projection of a collar.** -/
theorem exists_collarCoordinates {c : EuclideanHalfSpace 1 × N → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) (𝓡∂ m) ∞ c) (hinj : Injective c) :
    ∃ (t : W → ℝ) (p : W → N), (∀ s x, t (c (s, x)) = halfLineCoord s) ∧
      (∀ s x, p (c (s, x)) = x) ∧
      ContMDiffOn (𝓡∂ m) (𝓘(ℝ, ℝ).prod J) ∞ (fun w => (t w, p w)) (range c) ∧
      (∀ q, Surjective (mfderiv (𝓡∂ m) (𝓘(ℝ, ℝ).prod J) (fun w => (t w, p w)) (c q))) ∧
      ∀ (x : N) (ν : TangentSpace (𝓡∂ m) (c (halfLineMk 0, x))),
        IsOutwardPointing (𝓡∂ m) (c (halfLineMk 0, x)) ν →
          @id ℝ (mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) t (c (halfLineMk 0, x)) ν) < 0 := by
  have hg : ∀ p, invFun c (c p) = p := leftInverse_invFun hinj
  have hκ : ContMDiff ((𝓡∂ 1).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      fun q : EuclideanHalfSpace 1 × N => (halfLineCoord q.1, q.2) :=
    (contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
  let k : W → ℝ × N := fun w => (halfLineCoord (invFun c w).1, (invFun c w).2)
  have hk (q) : ContMDiffAt (𝓡∂ m) (𝓘(ℝ, ℝ).prod J) ∞ k (c q) :=
    hκ.contMDiffAt.comp (c q) (contMDiffAt_of_leftInverse_of_isLocalDiffeomorph hc hg q)
  have hk' (q) : Surjective (mfderiv (𝓡∂ m) (𝓘(ℝ, ℝ).prod J) k (c q)) := by
    have h1 : k ∘ c = Prod.map halfLineCoord id := funext fun q => by
      simp [k, hg, Prod.map]
    have h2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord q.1
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasMFDerivAt.comp q.1
        (𝓡∂ 1).hasMFDerivAt
    have h3 := (h2.prodMap (hasMFDerivAt_id (I := J) q.2)).mfderiv
    rw [← h1, mfderiv_comp q ((hk q).mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))] at h3
    rintro ⟨a, b⟩
    have h4 : EuclideanSpace.single (0 : Fin 1) a 0 = a := by simp
    exact ⟨_, (DFunLike.congr_fun h3 (EuclideanSpace.single (0 : Fin 1) a, b)).trans (Prod.ext
      ((DFunLike.congr_fun h2.mfderiv _).trans h4) (DFunLike.congr_fun mfderiv_id b))⟩
  refine ⟨fun w => (k w).1, fun w => (k w).2, fun s x => by simp [k, hg],
    fun s x => by simp [k, hg], ?_, hk', fun x ν hν => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (hk q).contMDiffWithinAt
  · refine hν.mfderiv_neg ((hk _).fst.mdifferentiableAt (by simp)) (fun w => ?_) fun h0 => ?_
    · simp only [k, hg]
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact halfLineCoord_nonneg _
    · obtain ⟨v, hv⟩ := hk' (halfLineMk 0, x) (1, 0)
      have h1 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := J) (k (c (halfLineMk 0, x)))).comp _
        ((hk _).mdifferentiableAt (by simp)).hasMFDerivAt
      exact (one_ne_zero (α := ℝ)) ((congrArg Prod.fst hv).symm.trans
        ((DFunLike.congr_fun h1.mfderiv v).symm.trans (DFunLike.congr_fun h0 v)))

end Manifold
