import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.DiscUnion

/-!
# A disc read from a given arc of its rim

## Main results

* `Canon.IsDiscMap.exists_reparam_upper`
-/

noncomputable section

open Set Metric Function

namespace Canon

/-- A disc is parametrised anew with a given arc of its rim as the image of the upper half
circle. -/
theorem IsDiscMap.exists_reparam_upper {X : Type*} [TopologicalSpace X] [T2Space X] {g q : ℂ → X}
    (hg : IsDiscMap g) (hq : IsDiscMap q)
    (hrim : q '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} ⊆ g '' sphere 0 1) :
    ∃ f : ℂ → X, IsDiscMap f ∧ f '' closedBall 0 1 = g '' closedBall 0 1 ∧
      f '' sphere 0 1 = g '' sphere 0 1 ∧ EqOn f q {z | ‖z‖ = 1 ∧ 0 ≤ z.im} := by
  set α : ℂ → ℂ := fun w => invFunOn g (sphere 0 1) (q (starRingEnd ℂ w))
  have hmaps : MapsTo (fun w : ℂ => q (starRingEnd ℂ w)) lowerArc (g '' sphere 0 1) := fun w hw =>
    hrim ⟨starRingEnd ℂ w, ⟨by simpa using (mem_lowerArc_iff.1 hw).1,
      by simpa using (mem_lowerArc_iff.1 hw).2⟩, rfl⟩
  have hlow : MapsTo (starRingEnd ℂ) lowerArc (closedBall 0 1) := fun w hw =>
    mem_closedBall_zero_iff.2 (by simpa using (mem_lowerArc_iff.1 hw).1.le)
  have hαc : ContinuousOn α lowerArc :=
    (continuousOn_invFunOn (isCompact_sphere _ _)
      (hg.continuousOn.mono sphere_subset_closedBall)
      (hg.injOn.mono sphere_subset_closedBall)).comp
      (hq.continuousOn.comp Complex.continuous_conj.continuousOn hlow) hmaps
  have hαi : InjOn α lowerArc := fun v hv w hw e => by
    have e' := congrArg g e
    simp only [α, invFunOn_eq (hmaps hv), invFunOn_eq (hmaps hw)] at e'
    exact (starRingEnd ℂ).injective (hq.injOn (hlow hv) (hlow hw) e')
  obtain ⟨T, hT, hTα⟩ := exists_homeomorph_extend_lowerArc hαc hαi fun w hw =>
    mem_sphere_zero_iff_norm.1 (invFunOn_mem (hmaps hw))
  set ρ : ℂ ≃ₜ ℂ := Complex.conjCAE.toHomeomorph.trans T
  have hρ : ∀ z, ‖ρ z‖ = ‖z‖ := fun z => by simp [ρ, hT]
  obtain ⟨-, hρS, hρD⟩ := image_ball_of_norm_eq hρ
  refine ⟨g ∘ ρ, hg.comp ⟨ρ.continuous.continuousOn, ρ.injective.injOn⟩
    (fun z hz => by simpa [hρ] using hz), by rw [image_comp, hρD], by rw [image_comp, hρS],
    fun z hz => ?_⟩
  have hz' : starRingEnd ℂ z ∈ lowerArc :=
    mem_lowerArc_iff.2 ⟨by simpa using hz.1, by simpa using hz.2⟩
  show g (T (starRingEnd ℂ z)) = q z
  rw [hTα hz']
  exact (invFunOn_eq (hmaps hz')).trans (congrArg q (Complex.conj_conj z))

end Canon
