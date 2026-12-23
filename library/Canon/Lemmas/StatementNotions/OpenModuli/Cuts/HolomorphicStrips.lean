/-
Making strips of a surface holomorphic.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Radius
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexMaps
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Implant
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.StripCollars
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Structures

/-!
# Holomorphic strips

The complex structure of a surface can be changed off the collars so that the middle parts of given
embeddings of the half-plane without the origin become holomorphic.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_structures`
-/

open ChainFactorization Set Filter Topology Function Manifold TopologicalSpace OpenClosedTFT
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

/-- A smooth function of the half-plane without the origin that cuts out its middle part. -/
theorem exists_cutoff : ∃ χ : punctured → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ ∧
    (∀ p : punctured, 3 / 8 ≤ ‖p.1.1‖ → ‖p.1.1‖ ≤ 24 → χ p = 1) ∧
    ∀ p : punctured, ¬ (1 / 4 ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ 32) → χ p = 0 := by
  refine ⟨fun p => Real.smoothTransition (8 * (‖p.1.1‖ - 1 / 4)) *
    Real.smoothTransition ((32 - ‖p.1.1‖) / 8), fun p => ?_, fun p h h' => ?_, fun p h => ?_⟩
  · have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ) ∞ (fun p : punctured => ‖p.1.1‖) p :=
      (contDiffAt_norm ℝ p.2).contMDiffAt.comp p
        ((𝓡∂ 2).contMDiff.comp contMDiff_subtype_val).contMDiffAt
    have h2 : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (8 * (r - 1 / 4)) *
        Real.smoothTransition ((32 - r) / 8) :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))
    exact h2.contMDiff.contMDiffAt.comp p h1
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  · beta_reduce
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (32 - ‖p.1.1‖) / 8) (by linarith), mul_zero]

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {X : SurfaceFamily α β 0}

/-- **Holomorphic strips.** -/
theorem exists_structures {o : Manifold.Orientation (𝓡∂ 2) X.carrier}
    (ho : IsComplexOrientation o (X.J default)) {ι : Type} [Finite ι]
    {w : ι → EuclideanHalfSpace 2 → X.carrier}
    (hw : ∀ i z, z.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (w i) z)
    (hwo : ∀ i z, z.1 ≠ 0 → planeOrientation.PreservesAt o (w i) z)
    (hwi : ∀ i j z z', z.1 ≠ 0 → z'.1 ≠ 0 → w i z = w j z' → i = j ∧ z = z')
    (hwF : ∀ i z, z.1 ≠ 0 → w i z ∉ X.collars) :
    ∃ J : X.Structures 0, ∀ b i z, 3 / 8 < ‖z.1‖ → ‖z.1‖ < 24 → ∀ v : Plane,
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (w i) z (planeI v) =
        J.1 b (w i z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (w i) z v) := by
  let f : ι → punctured → X.carrier := fun i p => w i p.1
  have hf : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (f i) := fun i p =>
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtype_val punctured p)
      (hg := hw i p.1 p.2)
  have hfi : ∀ i j p q, f i p = f j q → i = j ∧ p = q := fun i j p q h =>
    (hwi i j p.1 q.1 p.2 q.2 h).imp_right Subtype.ext
  have hfe : ∀ i, IsEmbeddingFamily fun _ : ExtendedSimplex 0 => f i := fun i =>
    .const 0 (hf i) fun p q h => (hfi i i p q h).2
  let K : ι → ∀ p : punctured, TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p := fun i =>
    pullbackEnd (fun _ : ExtendedSimplex 0 => f i) X.J default
  have hK : ∀ i, IsComplexFamily (n := 0) fun _ => K i := fun i => by
    have h := X.isComplexFamily.pullback (hfe i)
    rwa [show pullbackEnd (fun _ : ExtendedSimplex 0 => f i) X.J = fun _ => K i from
      funext fun b => congrArg _ (Subsingleton.elim b default)] at h
  have hI : IsComplexFamily (n := 0) fun _ (p : punctured) =>
      (planeI : TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p) :=
    isComplexFamily_planeI 0 fun _ _ => rfl
  have h1 : 0 < complexSign planeI := by
    show 0 < (EuclideanSpace.single 1 1 : Plane) 1
    simp
  have h2 : IsComplexOrientation (planeOrientation.restrictOpens punctured) fun _ => planeI :=
    fun x => isComplexOrientation_planeOrientation h1 x.1
  have hfo : ∀ i p, (planeOrientation.restrictOpens punctured).PreservesAt o (f i) p := fun i p =>
    (hwo i p.1 p.2).comp (planeOrientation.restrictOpens_preserves punctured p)
      ((hw i p.1 p.2).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val punctured p).mdifferentiableAt (n := ∞) (by simp))
  have hKf : ∀ i p v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p (K i p v) =
      X.J default (f i p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p v) := fun i =>
    mfderiv_pullbackEnd (hfe i) default
  have hinj : ∀ i p, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f i) p) := fun i =>
    fun p => ((hfe i).isInvertible_mfderiv default p).injective
  have hKI : ∀ i (p : punctured) (v : TangentSpace (𝓡∂ 2) p), ∃ s t : ℝ, 0 < t ∧
      (planeI v : TangentSpace (𝓡∂ 2) p) = s • v + t • K i p v := fun i p v => by
    obtain ⟨s, t, ht, h⟩ := h2.exists_eq ho (fun _ => planeI_planeI)
      (X.isComplexFamily.comp_self default) (hfo i p) v
    refine ⟨s, t, ht, hinj i p (h.trans ?_)⟩
    rw [← hKf]
    exact ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_cutoff
  choose T hT hTo hT0 hT1 using fun i => exists_interpolation (hK i) hI (hKI i) hχ
  have hX : IsComplexFamily (n := 0) fun _ => X.J default := by
    have h := X.isComplexFamily
    rwa [show X.J = fun _ => X.J default from funext fun b => congrArg _ (Subsingleton.elim b _)]
      at h
  have hC : IsClosed (⋃ i, f i '' {p | 1 / 4 ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ 32}) := by
    refine (isCompact_iUnion fun i => ?_).isClosed
    rw [show f i '' {p | 1 / 4 ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ 32} =
      w i '' ({z | ‖z.1‖ ≤ 32} ∩ {z | 1 / 4 ≤ ‖z.1‖}) from Subset.antisymm
        (fun x ⟨p, hp, h⟩ => ⟨p.1, ⟨hp.2, hp.1⟩, h⟩) fun x ⟨z, hz, h⟩ =>
          ⟨⟨z, norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hz.2)⟩, ⟨hz.2, hz.1⟩, h⟩]
    refine ((CappedSurface.isCompact_halfPlane 32).inter_right (isClosed_le continuous_const
      (continuous_norm.comp continuous_subtype_val))).image_of_continuousOn fun z hz =>
        (hw i z (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hz.2))).contMDiffAt.continuousAt
          |>.continuousWithinAt
  obtain ⟨J, hJ, hJX, hJT⟩ := exists_implant hX hf hfi hT hC fun i p hp v => by
    rw [hT0 i p (hχ0 p hp)]
    exact hKf i p v
  refine ⟨⟨fun _ => J, hJ, fun b x v => ?_, fun b x hx => hJX x fun h => ?_⟩,
    fun b i z hz hz' v => ?_⟩
  · by_cases hx : x ∈ ⋃ i, f i '' {p | 1 / 4 ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ 32}
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨u, rfl⟩ := ((hfe i).isInvertible_mfderiv default p).surjective v
      obtain ⟨s, t, ht, h⟩ := hTo i p u
      refine ⟨s, t, ht, (hJT i p u).symm.trans ?_⟩
      rw [h, ← hKf]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
    · exact ⟨0, 1, one_pos, by rw [hJX x hx]; simp⟩
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    exact hwF i p.1 p.2 hx
  · have hz0 : z.1 ≠ 0 := norm_pos_iff.1 (by linarith)
    have h3 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : punctured → EuclideanHalfSpace 2)
        ⟨z, hz0⟩ (ContinuousLinearMap.id ℝ Plane) := by
      rw [← mfderiv_opens_subtype_val]
      exact ((contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have h4 := (((hw i z hz0).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (⟨z, hz0⟩ : punctured) h3).mfderiv
    have h := hJT i ⟨z, hz0⟩ v
    rw [hT1 i ⟨z, hz0⟩ (hχ1 _ hz.le hz'.le)] at h
    exact (DFunLike.congr_fun h4 (planeI v)).symm.trans
      (h.trans (congrArg (J (w i z)) (DFunLike.congr_fun h4 v)))

end SurfaceFamily

end StatementNotions.OpenModuli
