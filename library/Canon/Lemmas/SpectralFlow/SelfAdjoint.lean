/-
Gap levels of norm-continuous families of bounded self-adjoint operators on a Hilbert space.
-/
import Canon.Analysis.SpectralFlow
import Canon.Lemmas.Analysis.SelfAdjointWindow
import Canon.Lemmas.SpectralFlow.Flow

/-!
# Gap levels of norm-continuous families of self-adjoint operators

Let `B t` be a family of bounded self-adjoint operators on a Hilbert space `𝓗` over `𝕜 = ℝ` or
`ℂ`, continuous for the operator norm over `[σ, τ]`, and let `a > 0` be a level such that, all
along `[σ, τ]`, neither `a` nor `-a` is in the spectrum of `B t` and the spectrum of `B t` meets
`[-a, a]` in a finite set of eigenvalues of finite multiplicity: the windows of Phillips'
definition of the spectral flow.  Then `a` is a gap level (`SpectralFlow.IsGapLevel`) of the
family: the eigenvalues in the window move continuously.  This is the stability of the number
of eigenvalues of a self-adjoint operator in a window
(`ContinuousLinearMap.exists_pos_forall_finrank_iSup_eigenspace_eq`); no eigenbasis is asked.
The multiplicities of `SpectralFlow.eigenCount` are the dimensions over `𝕜`.

## Main results

* `SpectralFlow.isGapLevel_of_isSelfAdjoint`: the levels of Phillips' windows are gap levels.
-/

namespace SpectralFlow

open Module Set Topology

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]

/-- A real number of the window `[-a, a]` of a self-adjoint operator `T` which is not an
eigenvalue of `T` is not in the spectrum of `T`. -/
theorem notMem_spectrum_of_eigenspace_eq_bot [CompleteSpace 𝓗] {T : 𝓗 →L[𝕜] 𝓗}
    (hT : IsSelfAdjoint T) {a : ℝ} (hpos : (a : 𝕜) ∉ spectrum 𝕜 T)
    (hneg : ((-a : ℝ) : 𝕜) ∉ spectrum 𝕜 T)
    (hfin : {μ : ℝ | μ ∈ Icc (-a) a ∧ (μ : 𝕜) ∈ spectrum 𝕜 T}.Finite) {x : ℝ}
    (hx : x ∈ Icc (-a) a) (hxe : eigenspace ((T : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤) x = ⊥) :
    (x : 𝕜) ∉ spectrum 𝕜 T := by
  rw [eigenspace_toPMap_ofReal] at hxe
  rcases hx.1.eq_or_lt with h1 | h1
  · rwa [← h1]
  rcases hx.2.eq_or_lt with h2 | h2
  · rwa [h2]
  exact ContinuousLinearMap.notMem_spectrum_of_finite_of_eigenspace_eq_bot hT hfin ⟨h1, h2⟩ hxe

/-- **Phillips' windows give gap levels.**  Let `B t` be a family of bounded self-adjoint
operators on a Hilbert space over `𝕜 = ℝ` or `ℂ`, continuous for the operator norm over
`[σ, τ]`, and let `a > 0` be such that, for all `t` in `[σ, τ]`, neither `a` nor `-a` is in the
spectrum of `B t`, finitely many numbers of `[-a, a]` are in the spectrum of `B t`, and the
eigenspaces of `B t` for the numbers of `[-a, a]` are finite-dimensional.  Then `a` is a gap
level of the family over `[σ, τ]`. -/
theorem isGapLevel_of_isSelfAdjoint [CompleteSpace 𝓗] {B : ℝ → 𝓗 →L[𝕜] 𝓗} {σ τ a : ℝ}
    (ha : 0 < a) (hB : ContinuousOn B (Icc σ τ)) (hsa : ∀ t ∈ Icc σ τ, IsSelfAdjoint (B t))
    (hpos : ∀ t ∈ Icc σ τ, (a : 𝕜) ∉ spectrum 𝕜 (B t))
    (hneg : ∀ t ∈ Icc σ τ, ((-a : ℝ) : 𝕜) ∉ spectrum 𝕜 (B t))
    (hfin : ∀ t ∈ Icc σ τ, {μ : ℝ | μ ∈ Icc (-a) a ∧ (μ : 𝕜) ∈ spectrum 𝕜 (B t)}.Finite)
    (hdim : ∀ t ∈ Icc σ τ, ∀ μ ∈ Icc (-a) a,
      FiniteDimensional 𝕜 (End.eigenspace (B t : End 𝕜 𝓗) ((μ : ℝ) : 𝕜))) :
    IsGapLevel (fun t => (B t : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤) σ τ a := by
  have hbot : ∀ (T : 𝓗 →L[𝕜] 𝓗) (x : ℝ), (x : 𝕜) ∉ spectrum 𝕜 T →
      eigenspace ((T : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤) x = ⊥ := by
    intro T x hx
    rw [eigenspace_toPMap_ofReal]
    by_contra hne
    exact hx (ContinuousLinearMap.mem_spectrum_of_eigenspace_ne_bot hne)
  refine ⟨ha, fun t ht => ⟨hbot _ _ (hpos t ht), hbot _ _ (hneg t ht), ?_, ?_⟩⟩
  · rw [spectralSubspace_toPMap_eq_iSup]
    exact ContinuousLinearMap.finiteDimensional_iSup_eigenspace (hfin t ht) (hdim t ht)
  · intro x hx y hy hxe hye
    have hxσ : (x : 𝕜) ∉ spectrum 𝕜 (B t) :=
      notMem_spectrum_of_eigenspace_eq_bot (hsa t ht) (hpos t ht) (hneg t ht) (hfin t ht) hx hxe
    have hyσ : (y : 𝕜) ∉ spectrum 𝕜 (B t) :=
      notMem_spectrum_of_eigenspace_eq_bot (hsa t ht) (hpos t ht) (hneg t ht) (hfin t ht) hy hye
    have hsubset : Icc x y ⊆ Icc (-a) a := Icc_subset_Icc hx.1 hy.2
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · obtain ⟨η, hη, hstab⟩ :=
        ContinuousLinearMap.exists_pos_forall_finrank_iSup_eigenspace_eq (hsa t ht) hxy hxσ hyσ
          ((hfin t ht).subset fun μ hμ => ⟨hsubset hμ.1, hμ.2⟩)
          (fun μ hμ => hdim t ht μ (hsubset hμ))
      filter_upwards [(hB t ht).eventually (Metric.ball_mem_nhds (B t) hη),
        ContinuousLinearMap.eventually_notMem_spectrum (hB t ht) hxσ,
        ContinuousLinearMap.eventually_notMem_spectrum (hB t ht) hyσ, self_mem_nhdsWithin]
        with s hs hxs hys hsmem
      rw [eigenCount_toPMap_eq_finrank, eigenCount_toPMap_eq_finrank]
      exact hstab (B s) (hsa s hsmem) (by rwa [← dist_eq_norm]) hxs hys
        ((hfin s hsmem).subset fun μ hμ => ⟨hsubset hμ.1, hμ.2⟩)
        (fun μ hμ => hdim s hsmem μ (hsubset hμ))
    · subst hxy
      filter_upwards [ContinuousLinearMap.eventually_notMem_spectrum (hB t ht) hxσ]
        with s hxs
      unfold eigenCount
      rw [spectralSubspace_Icc_self, spectralSubspace_Icc_self, hxe, hbot _ _ hxs]
    · have h0 : ∀ T : 𝓗 →ₗ.[𝕜] 𝓗, eigenCount T (Icc x y) = 0 := by
        intro T
        have hbot' : spectralSubspace T (Icc x y) = ⊥ :=
          eq_bot_iff.mpr (iSup₂_le fun μ hμ => absurd hμ (Icc_eq_empty (not_le.mpr hxy) ▸
            notMem_empty μ))
        rw [eigenCount, hbot', finrank_bot]
      exact Filter.Eventually.of_forall fun s => (h0 _).trans (h0 _).symm

end SpectralFlow
