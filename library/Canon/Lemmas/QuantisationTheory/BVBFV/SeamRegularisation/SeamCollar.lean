/-
The collar of a seam given by a retraction and a height.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The collar of a seam

Along a compact seam of interior points let a retraction `p` onto the seam and a height `t`
vanishing on it have no common kernel.  Then `(p, t)` has a smooth inverse on the product of the
seam with a short interval.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_seamCollar`: the collar.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] [T2Space S] [CompactSpace S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] {seam : S → M} {W : Set M} {p : M → S} {t : M → ℝ}

/-- **The collar.** -/
theorem exists_seamCollar [Nonempty M] (hseam : Continuous seam) (hW : IsOpen W)
    (hsW : range seam ⊆ W) (hint : ∀ x ∈ W, (𝓡∂ (k + 1)).IsInteriorPoint x)
    (hp : ContMDiffOn (𝓡∂ (k + 1)) (𝓡 k) ∞ p W) (hps : ∀ s, p (seam s) = s)
    (ht : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ) ∞ t) (ht0 : ∀ s, t (seam s) = 0)
    (hker : ∀ s, ∀ v : EuclideanSpace ℝ (Fin (k + 1)),
      mfderiv (𝓡∂ (k + 1)) (𝓡 k) p (seam s) v = 0 →
        mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t (seam s) v = 0 → v = 0) :
    ∃ (V : Set M) (B : S × ℝ → M) (δ : ℝ), 0 < δ ∧ IsOpen V ∧ range seam ⊆ V ∧ V ⊆ W ∧
      ContMDiffOn ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ B (univ ×ˢ Ioo (-δ) δ) ∧
      (∀ q ∈ (univ : Set S) ×ˢ Ioo (-δ) δ, B q ∈ V ∧ p (B q) = q.1 ∧ t (B q) = q.2) ∧
      (∀ x ∈ V, |t x| < δ ∧ B (p x, t x) = x) ∧ ∀ s, B (s, 0) = seam s := by
  set I := 𝓡∂ (k + 1)
  set J := (𝓡 k).prod 𝓘(ℝ)
  set Ψ : M → S × ℝ := fun x => (p x, t x) with hΨ
  have hΨs : ∀ x ∈ W, ContMDiffAt I J ∞ Ψ x := fun x hx =>
    (hp.contMDiffAt (hW.mem_nhds hx)).prodMk (ht x)
  have hloc : ∀ x ∈ range seam, IsLocalDiffeomorphAt I J ∞ Ψ x := by
    rintro _ ⟨s, rfl⟩
    have hsm := hsW (mem_range_self s)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hint _ hsm)
      (eventually_of_mem (hW.mem_nhds hsm) hΨs) ?_
    set A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ :=
      mfderiv I J Ψ (seam s) with hA
    suffices hinj : Injective A from ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp)).1 hinj⟩
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    rw [hA, mfderiv_prodMk ((hp.contMDiffAt (hW.mem_nhds hsm)).mdifferentiableAt (by simp))
      (ht.mdifferentiableAt (by simp))] at hv
    exact hker s v (Prod.mk_eq_zero.1 hv).1 (Prod.mk_eq_zero.1 hv).2
  have hKi : InjOn Ψ (range seam) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    have h := congrArg Prod.fst hab
    simp only [hΨ, hps] at h
    rw [h]
  obtain ⟨T, hT, hinjT⟩ := hKi.exists_mem_nhdsSet (isCompact_range hseam)
    (fun x hx => (hΨs x (hsW hx)).continuousAt) fun x hx => by
      obtain ⟨Φ, hx', hΦ⟩ := hloc x hx
      exact ⟨Φ.source, Φ.open_source.mem_nhds hx', Φ.injOn.congr hΦ.symm⟩
  set O : Set M := {x | IsLocalDiffeomorphAt I J ∞ Ψ x}
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx', hΦ⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hx') fun y hy => ⟨Φ, hy, hΦ⟩
  set V := W ∩ (O ∩ interior T) with hV
  have hVo : IsOpen V := hW.inter (hOo.inter isOpen_interior)
  have hsV : range seam ⊆ V := fun x hx =>
    ⟨hsW hx, hloc x hx, subset_interior_iff_mem_nhdsSet.2 hT hx⟩
  have hinj : InjOn Ψ V := hinjT.mono fun x hx => interior_subset hx.2.2
  have himg : IsOpen (Ψ '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hx', hΦ⟩ := hx.2.1
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hVo.inter Φ.open_source) inter_subset_right).mem_nhds ⟨x, ⟨hx, hx'⟩, (hΦ hx').symm⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, hΦ hy.2⟩
  obtain ⟨A, C, -, hC, hA, hC0, hAC⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    himg (fun q hq => ⟨seam q.1, hsV (mem_range_self _),
      Prod.ext (hps q.1) ((ht0 q.1).trans hq.2.symm)⟩ :
        (univ : Set S) ×ˢ ({0} : Set ℝ) ⊆ Ψ '' V)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC 0 (hC0 rfl)
  have hsub : (univ : Set S) ×ˢ Ioo (-δ) δ ⊆ Ψ '' V := fun q hq =>
    hAC ⟨hA hq.1, hball (by simpa [Real.dist_eq, abs_lt] using hq.2)⟩
  set B := invFunOn Ψ V
  have hBV : ∀ q ∈ (univ : Set S) ×ˢ Ioo (-δ) δ, B q ∈ V ∧ Ψ (B q) = q := fun q hq =>
    ⟨invFunOn_mem (hsub hq), invFunOn_eq (hsub hq)⟩
  have hleft : ∀ x ∈ V, B (Ψ x) = x := hinj.leftInvOn_invFunOn
  have hΨc : ContinuousOn Ψ V := fun x hx => (hΨs x hx.1).continuousAt.continuousWithinAt
  refine ⟨V ∩ Ψ ⁻¹' (univ ×ˢ Ioo (-δ) δ), B, δ, hδ,
    hΨc.isOpen_inter_preimage hVo (isOpen_univ.prod isOpen_Ioo), ?_, fun x hx => hx.1.1, ?_,
    fun q hq => ⟨⟨(hBV q hq).1, by rw [mem_preimage, (hBV q hq).2]; exact hq⟩,
      congrArg Prod.fst (hBV q hq).2, congrArg Prod.snd (hBV q hq).2⟩,
    fun x hx => ⟨abs_lt.2 hx.2.2, hleft x hx.1⟩, fun s => ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨hsV (mem_range_self s), mem_univ _, show t (seam s) ∈ Ioo (-δ) δ by simp [ht0, hδ]⟩
  · rintro q hq
    obtain ⟨x, hx, rfl⟩ := hsub hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hl : IsLocalDiffeomorphAt I J ∞ Ψ x := hx.2.1
    refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
      (isOpen_univ.prod isOpen_Ioo).mem_nhds hq,
      hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
        (show V ∈ 𝓝 (hl.localInverse (Ψ x)) by
          rw [hl.localInverse_left_inv hl.localInverse_mem_target]
          exact hVo.mem_nhds hx)] with q' hq' hqi hqV
    exact hinj (hBV q' hqi).1 hqV ((hBV q' hqi).2.trans (hl.localInverse_right_inv hq').symm)
  · have h := hleft (seam s) (hsV (mem_range_self s))
    simp only [hΨ, hps, ht0] at h
    exact h

end QuantisationTheory.BVBFV.SeamRegularisation
