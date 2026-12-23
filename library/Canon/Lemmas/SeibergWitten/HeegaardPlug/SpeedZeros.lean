/-
Zeros of the fields near a line that slides.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSmooth

/-!
# Zeros of fields for a line that slides

The fields have length one on a line that slides, so they have no zeros near it, also if the line
moves slowly.

## Main results

* `SeibergWitten.HeegaardPlug.IsSlidingLine.eventually_field_ne_zero`: no zeros near the line.
* `SeibergWitten.HeegaardPlug.IsSpeedFamily.exists_field_eq_zero`: no new zeros at small speeds.
-/

open Filter Manifold Metric Set FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {K : ℝ → ExactField o} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M}
  {a b η : ℝ} {G : ℝ → ℝ → ExactField o}

/-- Near a line that slides the fields have no zeros. -/
theorem IsSlidingLine.eventually_field_ne_zero
    (h : IsSlidingLine K Θ Z n a b η) (hη : 0 < η) : ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ closedBall 0 δ ×ˢ Icc (a - δ) (b + δ), (K s).field (Θ s (n p)) ≠ 0 := by
  have hc : ∀ᶠ z : ℂ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (a - η / 2) (b + η / 2),
      (K q.1).field (Θ q.1 (n (z, q.2))) ≠ 0 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
    have ht : q.2 ∈ Ioo (a - η) (b + η) := Icc_subset_Ioo (by linarith) (by linarith) hq.2
    have h2 : ContinuousAt (fun z : ℂ × ℝ × ℝ => n (z.1, z.2.2)) (0, q) :=
      ContinuousAt.comp (f := fun z : ℂ × ℝ × ℝ => (z.1, z.2.2))
        (h.isLocalDiffeomorphAt (0, q.2) ⟨mem_ball_self hη, ht⟩).contMDiffAt.continuousAt
        (by fun_prop)
    have h3 : ContinuousAt (fun z : ℂ × ℝ × ℝ => (z.2.1, n (z.1, z.2.2))) (0, q) :=
      (by fun_prop : ContinuousAt (fun z : ℂ × ℝ × ℝ => z.2.1) (0, q)).prodMk h2
    have h4 : ContinuousAt (fun z : ℂ × ℝ × ℝ => (z.2.1, Θ z.2.1 (n (z.1, z.2.2)))) (0, q) :=
      (by fun_prop : ContinuousAt (fun z : ℂ × ℝ × ℝ => z.2.1) (0, q)).prodMk
        (h.isIsotopy.1.continuous.continuousAt.comp h3)
    refine (h.isSmoothFamily_field.continuous.continuousAt.comp h4).eventually_ne fun h5 => ?_
    have h6 := (h.dotProduct_self q.1 q.2 ht).1
    rw [show (K q.1).field (Θ q.1 (n (0, q.2))) = 0 from h5, zero_dotProduct] at h6
    exact zero_ne_one h6
  obtain ⟨δ₀, hδ₀, h1⟩ := nhds_basis_closedBall.eventually_iff.1 hc
  filter_upwards [Ioc_mem_nhdsGT (lt_min hδ₀ (half_pos hη))] with δ hδ s hs p hp
  have h2 := hδ.2.trans (min_le_left _ _)
  have h3 := hδ.2.trans (min_le_right _ _)
  exact h1 (closedBall_subset_closedBall h2 hp.1) (s, p.2)
    ⟨hs, by linarith [hp.2.1], by linarith [hp.2.2]⟩

/-- At small speeds the fields have no zeros that the static ones do not have. -/
theorem IsSpeedFamily.exists_field_eq_zero
    (h : IsSpeedFamily K Θ Z n a b η G) (h' : IsSlidingLine K Θ Z n a b η) (hη : 0 < η)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2),
      (K s).field (Θ s (n p)) ≠ 0) :
    ∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, |r| ≤ κ → ∀ y, (G s r).field y = 0 → (K s).field y = 0 := by
  have hB : closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2) ⊆ lineBox a b η :=
    prod_mono (closedBall_subset_ball (by linarith)) (Icc_subset_Ioo (by linarith) (by linarith))
  have hc : ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ
      closedBall (0 : ℂ) (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2),
        (G q.1 r).field (Θ q.1 (n q.2)) ≠ 0 := by
    refine (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      isCompact_Icc)).eventually_forall_of_forall_eventually fun q hq => ?_
    have h1 : IsSmoothFunctionFamily fun q : ℝ × ℝ => (G q.1 q.2).field :=
      isSmoothFamily_field (F := fun q : ℝ × ℝ => G q.1 q.2) (fun q => h.frame_eq q.1 q.2)
        h.contMDiff_form
    have h2 : ContinuousAt (fun z : ℝ × ℝ × ℂ × ℝ => n z.2.2) (0, q) :=
      ContinuousAt.comp (f := fun z : ℝ × ℝ × ℂ × ℝ => z.2.2)
        (h'.isLocalDiffeomorphAt q.2 (hB hq.2)).contMDiffAt.continuousAt (by fun_prop)
    have h3 : ContinuousAt (fun z : ℝ × ℝ × ℂ × ℝ => (z.2.1, n z.2.2)) (0, q) :=
      (by fun_prop : ContinuousAt (fun z : ℝ × ℝ × ℂ × ℝ => z.2.1) (0, q)).prodMk h2
    have h4 : ContinuousAt (fun z : ℝ × ℝ × ℂ × ℝ => ((z.2.1, z.1), Θ z.2.1 (n z.2.2))) (0, q) :=
      (by fun_prop : ContinuousAt (fun z : ℝ × ℝ × ℂ × ℝ => (z.2.1, z.1)) (0, q)).prodMk
        (h'.isIsotopy.1.continuous.continuousAt.comp h3)
    refine (h1.continuous.continuousAt.comp h4).eventually_ne ?_
    simpa [h.eq_static] using hn q.1 hq.1 q.2 hq.2
  obtain ⟨κ, hκ, h1⟩ := nhds_basis_closedBall.eventually_iff.1 hc
  refine ⟨κ, hκ, fun s hs r hr y hy => ?_⟩
  by_cases h2 : (Θ s).symm y ∈ n '' (closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2))
  · obtain ⟨p, hp, h3⟩ := h2
    refine absurd ?_ (h1 (by simpa using hr) (s, p) ⟨hs, hp⟩)
    simpa [h3] using hy
  · have h3 : IsClosed (n '' (closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2))) :=
      (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn fun p hp =>
        (h'.isLocalDiffeomorphAt p (hB hp)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    have h4 : ∀ᶠ x in 𝓝 y, (G s r).form x = (K s).form x := by
      filter_upwards [(h3.preimage (Θ s).symm.continuous).isOpen_compl.mem_nhds h2] with x hx
      have h4 := h.form_eq s r _ hx
      rwa [(Θ s).apply_symm_apply] at h4
    have h5 : curlField (K 0).frame (G s r).form y = curlField (K 0).frame (K s).form y := by
      unfold curlField
      rw [extDeriv_congr_of_eventuallyEq h4]
    rw [curlField_eq_of_extDeriv_apply (h.frame_eq s r ▸ (G s r).extDeriv_apply),
      curlField_eq_of_extDeriv_apply (h'.frame_eq s ▸ (K s).extDeriv_apply)] at h5
    rwa [← h5]

end SeibergWitten.HeegaardPlug
