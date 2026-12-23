import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelDiscStep
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic

/-!
# Level discs found in the interior read as a manifold without boundary

A smooth level disc in the interior, read as a manifold without boundary, whose rim is not
null-homotopic in the interior part of a surface, gives a compression making the surface smaller.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A level disc in the boundaryless interior with essential rim gives a compression chart along
which the surface gets smaller. -/
theorem IsSmoothTwoSidedSurface.exists_compressionChart_of_interiorDisc [T2Space M]
    [CompactSpace M] {S : Set M} (hS : IsSmoothTwoSidedSurface S)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {ι : N → M}
    (hι : IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ ι) (he : IsOpenEmbedding ι)
    (hrangeι : range ι = (𝓡∂ 3).interior M) {W O : Set N} {H G : N → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W) (hzero : {y | y ∈ W ∧ H y = 0} = ι ⁻¹' S)
    (hO : IsOpen O) (hOW : O ⊆ W) (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O)
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N} (hφ : Continuous φ) (hinj : Injective φ)
    (hrange : range φ = {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ H y})
    (hrim : ∀ p, H (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (hdG : ∀ y ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ))
    (hdH : ∀ y ∈ range φ, H y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v ≠ (0 : ℝ))
    (hind : ∀ y ∈ range φ, H y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ))
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y // y ∈ W ∧ H y = 0}))
    (hγ : ∀ z, (γ z : N) = φ ⟨z, sphere_subset_closedBall z.2⟩) (hγn : ¬ γ.Nullhomotopic) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M, IsCompressionChart S e ∧
      IsSmoothTwoSidedSurface (compressed S e) ∧
      surfaceMeasure (compressed S e) < surfaceMeasure S := by
  have hιO : IsOpen (ι '' O) := he.isOpenMap _ hO
  obtain ⟨G', hG', hGι⟩ := hι.exists_contMDiffOn_image he.injective hO hG
  obtain ⟨H', hH', hHι⟩ := hι.exists_contMDiffOn_image he.injective hO (hH.mono hOW)
  have hιI : ι '' O ⊆ (𝓡∂ 3).interior M := (image_subset_range _ _).trans hrangeι.le
  have hφO : ∀ p, φ p ∈ O := fun p => (hrange.le ⟨p, rfl⟩).1
  have hG'e : ∀ y, G' (ι y) = G y := congrFun hGι
  have hH'e : ∀ y, H' (ι y) = H y := congrFun hHι
  -- the differentials move along the local diffeomorphism
  have hd : ∀ {f : M → ℝ} {f₀ : N → ℝ}, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f (ι '' O) → f ∘ ι = f₀ →
      ∀ y ∈ O, ∀ v : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ y v : ℝ) =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (ι y) (hι.mfderivToContinuousLinearEquiv (by simp) y v) :=
    fun hf hf₀ y hy v => hf₀ ▸ hι.mfderiv_comp_eq
      ((hf.contMDiffAt (hιO.mem_nhds ⟨y, hy, rfl⟩)).mdifferentiableAt (by simp)) v
  let k : ↥(S ∩ (𝓡∂ 3).interior M) → N := fun x => (hrangeι.ge x.2.2).choose
  have hk : ∀ x, ι (k x) = x := fun x => (hrangeι.ge x.2.2).choose_spec
  let kc : C(↥(S ∩ (𝓡∂ 3).interior M), {y // y ∈ W ∧ H y = 0}) :=
    ⟨fun x => ⟨k x, hzero.ge (show ι (k x) ∈ S by rw [hk]; exact x.2.1)⟩,
      (he.isInducing.continuous_iff.2 (by
        rw [show ι ∘ k = Subtype.val from funext hk]
        exact continuous_subtype_val)).subtype_mk _⟩
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ↥(S ∩ (𝓡∂ 3).interior M)) :=
    ⟨fun z => ⟨ι (γ z).1, hzero.le (γ z).2, hrangeι ▸ mem_range_self _⟩,
      (he.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
  have hR : ¬ R.Nullhomotopic := fun hn => hγn (by
    rw [show γ = kc.comp R from ContinuousMap.ext fun z =>
      Subtype.ext (he.injective (hk (R z)).symm)]
    exact hn.comp_right kc)
  refine hS.exists_compressionChart_of_disc hιO hιI hG' hH' ?_ (φ₀ := ι ∘ φ) (he.continuous.comp hφ)
    (he.injective.comp hinj) ?_ (fun p => by rw [comp_apply, hH'e]; exact hrim p) ?_ ?_ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [hH'e]
    exact ⟨fun h => (hzero.ge h).2, fun h => hzero.le ⟨hOW hy, h⟩⟩
  · rw [range_comp, hrange]
    ext x
    constructor
    · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨mem_image_of_mem ι h1, (hG'e y).trans h2, (hH'e y).symm ▸ h3⟩
    · rintro ⟨⟨y, hy, rfl⟩, h2, h3⟩
      rw [hG'e] at h2
      rw [hH'e] at h3
      exact ⟨y, ⟨hy, h2, h3⟩, rfl⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨v, hv⟩ := hdG _ ⟨p, rfl⟩
    exact ⟨_, fun h => hv ((hd hG' hGι _ (hφO p) v).trans h)⟩
  · rintro _ ⟨p, rfl⟩ h0
    obtain ⟨v, hv⟩ := hdH _ ⟨p, rfl⟩ ((hH'e _).symm.trans h0)
    exact ⟨_, fun h => hv ((hd hH' hHι _ (hφO p) v).trans h)⟩
  · rintro _ ⟨p, rfl⟩ h0
    obtain ⟨v, hv0, hv⟩ := hind _ ⟨p, rfl⟩ ((hH'e _).symm.trans h0)
    exact ⟨_, (hd hH' hHι _ (hφO p) v).symm.trans hv0,
      fun h => hv ((hd hG' hGι _ (hφO p) v).trans h)⟩
  · convert hS.not_boundsDiscIn_of_not_nullhomotopic R hR using 2
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, mem_sphere_zero_iff_norm.2 hp⟩, congrArg ι (hγ _)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall z.2⟩, mem_sphere_zero_iff_norm.1 z.2,
        (congrArg ι (hγ z)).symm⟩

end Canon

end
