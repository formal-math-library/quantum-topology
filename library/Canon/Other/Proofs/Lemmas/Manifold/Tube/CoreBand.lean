import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Skein.FramedLink

/-!
# The cores of tubes as framed bands

The cores of disjoint tubes, framed towards their longitudes, are the bands of a framed link.

## Main results

* `Canon.isFramedLinkBand_tubeCoreBand`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M] {n : ℕ} {σ : Fin n → Circle × ℂ → M}

/-- The framed core of a tube is periodic. -/
theorem periodic_tubeCoreBand
    (hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (σ i)) (i : Fin n) :
    Periodic (fun t => tangentMap 𝓘(ℝ, ℝ × ℂ) I (σ i ∘ Link.tubeCover)
      ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩) 1 := fun t => by
  set θ := σ i ∘ Link.tubeCover
  have hper : ∀ (t : ℝ) (z : ℂ), θ (t + 1, z) = θ (t, z) := fun t z =>
    congrArg (σ i) (Prod.ext (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) rfl)
  have hld : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ θ := fun p =>
    (CircleSurgery.isLocalDiffeomorph_tubeCover p).comp _ _ (hl i _)
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × ℂ => p + ((1 : ℝ), (0 : ℂ))) (t, 0)
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) := ((hasFDerivAt_id _).add_const _).hasMFDerivAt
  have hc := ((hld.contMDiff.mdifferentiableAt (by simp)
    (x := (t, (0 : ℂ)) + ((1 : ℝ), (0 : ℂ)))).hasMFDerivAt).comp (t, 0) hd
  rw [show θ ∘ (fun p : ℝ × ℂ => p + ((1 : ℝ), (0 : ℂ))) = θ from funext fun p =>
    (congrArg θ (Prod.ext rfl (add_zero p.2) : p + ((1 : ℝ), (0 : ℂ)) = (p.1 + 1, p.2))).trans
      (hper p.1 p.2),
    show (t, (0 : ℂ)) + ((1 : ℝ), (0 : ℂ)) = (t + 1, 0) by simp] at hc
  exact Bundle.TotalSpace.ext (hper t 0)
    (heq_of_eq (congrArg (fun f => f ((0 : ℝ), (1 : ℂ))) hc.mfderiv).symm)

/-- The framed cores of disjoint tubes are the bands of a framed link. -/
theorem isFramedLinkBand_tubeCoreBand
    (hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (σ i))
    (hi : ∀ i, Injective (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j))) :
    IsFramedLinkBand fun i t =>
      tangentMap 𝓘(ℝ, ℝ × ℂ) I (σ i ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  refine ⟨fun i => ?_, fun i => periodic_tubeCoreBand hl i, fun i j s t e => ?_,
    fun i t => ?_⟩
  · have hld : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ (σ i ∘ Link.tubeCover) :=
      fun p => (CircleSurgery.isLocalDiffeomorph_tubeCover p).comp _ _ (hl i _)
    have hm : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ × ℂ)) ∞
        fun t : ℝ => (((t, 0), ((0 : ℝ), 1)) : ModelProd (ℝ × ℂ) (ℝ × ℂ)) :=
      (contMDiff_id.prodMk_space contMDiff_const).prodMk contMDiff_const
    erw [chartedSpaceSelf_prod] at hm
    exact (hld.contMDiff.contMDiff_tangentMap (by simp)).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hm)
  · change σ i (Link.tubeCover (s, 0)) = σ j (Link.tubeCover (t, 0)) at e
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (mem_range_self _) ⟨_, e.symm⟩
    obtain ⟨-, k, hk⟩ := Link.exists_int_of_tubeCover_eq (hi i e)
    exact ⟨rfl, k, hk⟩
  · have hld : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ (σ i ∘ Link.tubeCover) :=
      fun p => (CircleSurgery.isLocalDiffeomorph_tubeCover p).comp _ _ (hl i _)
    set D := (hld (t, 0)).mfderivToContinuousLinearEquiv (by simp) with hD
    have hv : curveVelocity I (fun u => (σ i ∘ Link.tubeCover) (u, 0)) t =
        D ((1 : ℝ), (0 : ℂ)) := by
      have hp : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) (fun u : ℝ => (u, (0 : ℂ))) t
          (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : ℂ))) :=
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t _)).hasFDerivAt.hasMFDerivAt
      show mfderiv 𝓘(ℝ) I ((σ i ∘ Link.tubeCover) ∘ fun u : ℝ => (u, (0 : ℂ)))
        t (1 : ℝ) = _
      rw [(((hld.contMDiff.mdifferentiableAt (by simp)
        (x := (t, (0 : ℂ)))).hasMFDerivAt).comp t hp).mfderiv, hD]
      show mfderiv 𝓘(ℝ, ℝ × ℂ) I (σ i ∘ Link.tubeCover) (t, 0)
        (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : ℂ)) 1) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) I (σ i ∘ Link.tubeCover) (t, 0) ((1 : ℝ), (0 : ℂ))
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    show LinearIndependent ℝ (M := E)
      ![curveVelocity I (fun u => (σ i ∘ Link.tubeCover) (u, 0)) t,
        D ((0 : ℝ), (1 : ℂ))]
    rw [hv]
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    have e' : (a • ((1 : ℝ), (0 : ℂ)) + b • ((0 : ℝ), (1 : ℂ)) : ℝ × ℂ) = 0 :=
      D.injective ((map_add D _ _).trans ((congrArg₂ (· + ·) (map_smul D a _)
        (map_smul D b _)).trans (e.trans (map_zero D).symm)))
    simpa using e'

end Canon

end
