/-
Tubes thinned into given neighbourhoods of the components.
-/
import Canon.Lemmas.Clasper.TubeShrink

/-!
# Thin tubes

Each solid torus of a tube can be thinned, by the radial map of the plane onto a small disc, into
any neighbourhood of its core, and the orientation is kept.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_thin_tube`: the thinned tube.
-/

open scoped Manifold ContDiff Topology
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A radius inside which a solid torus lies in a neighbourhood of its core. -/
theorem exists_radius (T : Tube L) (i : Fin n) {W : Set M} (hW : IsOpen W)
    (hL : ∀ t, L i t ∈ W) : ∃ ε : ℝ, 0 < ε ∧ ∀ t w, ‖w‖ < ε → T i (t, w) ∈ W := by
  have hsub : Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({0} : Set ℂ) ⊆ T i ⁻¹' W := by
    rintro ⟨t, w⟩ ⟨-, rfl⟩
    rw [mem_preimage, T.core]
    exact hL t
  obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hW.preimage (T.continuous i)) hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  refine ⟨δ, hδ, fun t w hw => ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
  simp only [zero_add, zsmul_eq_mul] at hk
  rw [← T.apply_add_int_mul i t k w]
  exact @hUV (t + k * (2 * Real.pi), w) ⟨hU (Ico_subset_Icc_self hk),
    hball (mem_ball_zero_iff.2 hw)⟩

/-- **Thinning a tube.** -/
theorem exists_thin_tube [T2Space M] (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) {W : Fin n → Set M} (hW : ∀ i, IsOpen (W i))
    (hL : ∀ i t, L i t ∈ W i) :
    ∃ T' : Tube L, T'.PreservesOrientation o ∧ ∀ i, range (T' i) ⊆ W i ∩ range (T i) := by
  choose ε hε hεW using fun i => exists_radius T i (hW i) (hL i)
  let φ : Fin n → ℝ × ℂ → ℝ × ℂ := fun i p => (p.1, ε i • Clasper.discShrink p.2)
  have hφs : ∀ i, ContDiff ℝ ∞ (φ i) := fun i =>
    contDiff_fst.prodMk ((Clasper.contDiff_discShrink.comp contDiff_snd).const_smul (ε i))
  have hφd : ∀ i p, HasFDerivAt (φ i) ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (ε i • (fderiv ℝ Clasper.discShrink p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    fun i p => hasFDerivAt_fst.prodMk
      (((Clasper.contDiff_discShrink.differentiable (by simp) p.2).hasFDerivAt.comp p
        hasFDerivAt_snd).const_smul (ε i))
  have hφi : ∀ i p, Function.Injective (fderiv ℝ (φ i) p) := fun i p a b hab => by
    rw [(hφd i p).fderiv] at hab
    have hab := Prod.ext_iff.1 hab
    exact Prod.ext hab.1
      (Clasper.injective_fderiv_discShrink _ (smul_right_injective ℂ (hε i).ne' hab.2))
  have hcomp : ∀ i p, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ φ i) p =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (φ i p)).comp (fderiv ℝ (φ i) p) := fun i p => by
    rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
      ((hφs i).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  refine ⟨{ toFun := fun i => T i ∘ φ i
            contMDiff' := fun i => ?_
            periodic' := fun i t w => T.periodic i t _
            mfderiv_injective' := fun i p => ?_
            injective' := fun i j s t w w' e => ?_
            core' := fun i t => ?_ }, fun i p => ?_, fun i => ?_⟩
  · have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i ∘ φ i) :=
      (T.contMDiff_self i).comp (hφs i).contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  · have h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ φ i) p) := by
      rw [hcomp]
      exact (T.mfderiv_self_injective i _).comp (hφi i p)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  · obtain ⟨rfl, h2, h3⟩ := T.injective e
    exact ⟨rfl, Clasper.discShrink_injective (smul_right_injective ℂ (hε i).ne' h2), h3⟩
  · show T i (t, ε i • Clasper.discShrink 0) = L i t
    rw [Clasper.discShrink_zero, smul_zero, T.core]
  · refine Manifold.Orientation.PreservesAt.comp (g := T i) (f := φ i) (hT i _) ?_
      ((T.contMDiff_self i).mdifferentiableAt (by simp))
      ((hφs i).contMDiff.mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun x _ => ((hφs i).contMDiff.of_le (by simp)).contMDiffAt) (fun x _ => ?_)
      (mem_univ (0 : ℝ × ℂ)) ?_ (mem_univ p)
    · rw [mfderiv_eq_fderiv]
      exact ⟨hφi i x, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ (φ i) x).toLinearMap)).1 (hφi i x)⟩
    · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
      rw [(hφd i 0).fderiv]
      have hA : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ε i •
          (fderiv ℝ Clasper.discShrink (0 : ℝ × ℂ).2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :
            ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
          LinearMap.prodMap LinearMap.id (ε i • LinearMap.id) := by
        rw [show (0 : ℝ × ℂ).2 = 0 from rfl, Clasper.fderiv_discShrink_zero]
        ext v <;> simp
      change 0 < LinearMap.det _
      rw [hA, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
        LinearMap.det_id, mul_one, Complex.finrank_real_complex]
      exact pow_pos (hε i) 2
  · rintro _ ⟨p, rfl⟩
    refine ⟨hεW i _ _ ?_, ⟨_, rfl⟩⟩
    rw [norm_smul, Real.norm_of_nonneg (hε i).le]
    simpa using mul_lt_mul_of_pos_left (Clasper.norm_discShrink_lt_one p.2) (hε i)

end SeibergWitten.TorsionSide.BallCut

end
