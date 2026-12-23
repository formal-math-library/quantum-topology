import Canon.Other.Proofs.Lemmas.Manifold.Aspherical.TubeComplement

/-!
# Radial pushes of a tube

A map of the open solid torus that is the identity outside a compact set extends by the identity
from a tube to the whole space. Pushing radially shows that the complement of an open tube about
a knot is connected.

## Main results

* `Canon.continuousOn_extend_id`, `Canon.image_extend_id`, `Canon.injOn_extend_id`
* `Canon.isConnected_compl_image_tube`
-/

noncomputable section

open Set Metric Filter Function Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : Circle × ℂ → X}

/-- A map of the solid torus which is the identity outside a compact set, extended by the identity
from a tube, is continuous where the map is. -/
theorem continuousOn_extend_id (hf : IsOpenEmbedding f) {g : Circle × ℂ → Circle × ℂ}
    {D : Set (Circle × ℂ)} (hD : IsCompact D) (hid : ∀ p ∉ D, g p = p) {S : Set X}
    (hg : ContinuousOn g (f ⁻¹' S)) : ContinuousOn (extend f (f ∘ g) id) S := by
  intro x hx
  by_cases h : x ∈ range f
  · obtain ⟨p, rfl⟩ := h
    have hinv : ContinuousAt (invFun f) (f p) := by
      rw [ContinuousAt, leftInverse_invFun hf.injective p, ← hf.map_nhds_eq, tendsto_map'_iff,
        invFun_comp hf.injective]
      exact tendsto_id
    have hc : ContinuousWithinAt ((f ∘ g) ∘ invFun f) (S ∩ range f) (f p) := by
      refine ContinuousWithinAt.comp_of_eq (t := f ⁻¹' S)
        (hf.continuous.continuousAt.comp_continuousWithinAt (hg p hx)) hinv.continuousWithinAt
        (fun y ⟨hy, hyr⟩ => ?_) (leftInverse_invFun hf.injective p)
      show f (invFun f y) ∈ S
      rwa [invFun_eq hyr]
    rw [continuousWithinAt_inter (hf.isOpen_range.mem_nhds (mem_range_self p))] at hc
    refine hc.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hf.isOpen_range.mem_nhds (mem_range_self p))]
      rintro _ ⟨q, rfl⟩
      simp [hf.injective.extend_apply, leftInverse_invFun hf.injective q]
    · simp [hf.injective.extend_apply, leftInverse_invFun hf.injective p]
  · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (extend_apply' _ _ _ h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((hD.image hf.continuous).isClosed.isOpen_compl.mem_nhds
        fun h' => h (image_subset_range _ _ h'))] with y hy
    by_cases hy' : y ∈ range f
    · obtain ⟨q, rfl⟩ := hy'
      rw [hf.injective.extend_apply, comp_apply, hid q fun hq => hy ⟨q, hq, rfl⟩]
      rfl
    · exact extend_apply' _ _ _ hy'

omit [TopologicalSpace X] [T2Space X] in
/-- The image of a set under a map of the solid torus extended by the identity. -/
theorem image_extend_id (hf : Injective f) {g : Circle × ℂ → Circle × ℂ} {S : Set X} :
    extend f (f ∘ g) id '' S = S \ range f ∪ f '' (g '' (f ⁻¹' S)) := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    by_cases h : y ∈ range f
    · obtain ⟨p, rfl⟩ := h
      exact Or.inr ⟨g p, ⟨p, hy, rfl⟩, (hf.extend_apply (f ∘ g) id p).symm⟩
    · exact Or.inl ⟨by rwa [extend_apply' _ _ _ h], by rwa [extend_apply' _ _ _ h]⟩
  · rintro (⟨hx, h⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact ⟨x, hx, extend_apply' _ _ _ h⟩
    · exact ⟨f p, hp, hf.extend_apply (f ∘ g) id p⟩

omit [TopologicalSpace X] [T2Space X] in
/-- A map of the solid torus extended by the identity is injective where the map is. -/
theorem injOn_extend_id (hf : Injective f) {g : Circle × ℂ → Circle × ℂ} {S : Set X}
    (hg : InjOn g (f ⁻¹' S)) : InjOn (extend f (f ∘ g) id) S := by
  intro x hx y hy e
  by_cases h : x ∈ range f <;> by_cases h' : y ∈ range f
  · obtain ⟨p, rfl⟩ := h
    obtain ⟨q, rfl⟩ := h'
    rw [hf.extend_apply, hf.extend_apply] at e
    exact congrArg f (hg hx hy (hf e))
  · obtain ⟨p, rfl⟩ := h
    rw [hf.extend_apply, extend_apply' _ _ _ h'] at e
    exact absurd ⟨_, e⟩ h'
  · obtain ⟨q, rfl⟩ := h'
    rw [hf.extend_apply, extend_apply' _ _ _ h] at e
    exact absurd ⟨_, e.symm⟩ h
  · rwa [extend_apply' _ _ _ h, extend_apply' _ _ _ h'] at e

/-- The complement of an open tube about a core in a connected space is connected. -/
theorem isConnected_compl_image_tube [PreconnectedSpace X] (hf : IsOpenEmbedding f) :
    IsConnected (f '' (univ ×ˢ ball 0 1))ᶜ := by
  let g : Circle × ℂ → Circle × ℂ := fun p => (p.1, max 1 ‖p.2‖⁻¹ • p.2)
  have hid : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ → g p = p := fun p hp => by
    simp [g, max_eq_left (inv_le_one_of_one_le₀ hp)]
  set K := range fun z => f (z, 0)
  have hKw : ∀ p : Circle × ℂ, f p ∈ Kᶜ → p.2 ≠ 0 := fun p hp h0 =>
    hp ⟨p.1, congrArg f (Prod.ext rfl h0.symm)⟩
  have hg : ContinuousOn g (f ⁻¹' Kᶜ) := by
    have hmax : ContinuousOn (fun p : Circle × ℂ => max 1 ‖p.2‖⁻¹) (f ⁻¹' Kᶜ) := ?_
    exact continuous_fst.continuousOn.prodMk (hmax.smul continuous_snd.continuousOn)
    exact (continuousOn_const (c := (1 : ℝ))).sup
      (continuous_snd.norm.continuousOn.inv₀ fun p hp => by simpa using hKw p hp)
  have hD : IsCompact (univ ×ˢ closedBall (0 : ℂ) 1 : Set (Circle × ℂ)) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  convert (isConnected_compl_tube_core hf).image (extend f (f ∘ g) id)
    (continuousOn_extend_id hf hD (fun p hp => hid p (le_of_lt (by simpa using hp))) hg) using 1
  refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
  · by_cases h : x ∈ range f
    · obtain ⟨p, rfl⟩ := h
      have hp : 1 ≤ ‖p.2‖ := not_lt.1 fun h => hx ⟨p, ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩
      refine ⟨f p, ?_, by rw [hf.injective.extend_apply, comp_apply, hid p hp]⟩
      rintro ⟨z, hz⟩
      rw [← congrArg Prod.snd (hf.injective hz)] at hp
      norm_num at hp
    · exact ⟨x, fun ⟨z, hz⟩ => h ⟨_, hz⟩, extend_apply' _ _ _ h⟩
  · rintro ⟨y, hy, rfl⟩ ⟨q, ⟨-, hq⟩, hqx⟩
    by_cases h : y ∈ range f
    · obtain ⟨p, rfl⟩ := h
      rw [hf.injective.extend_apply] at hqx
      rw [hf.injective hqx, mem_ball_zero_iff, norm_smul,
        Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at hq
      have hp : 0 < ‖p.2‖ := norm_pos_iff.2 (hKw p hy)
      have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ‖p.2‖⁻¹) hp.le
      rw [inv_mul_cancel₀ hp.ne'] at this
      linarith
    · rw [extend_apply' _ _ _ h] at hqx
      exact h ⟨q, hqx⟩

end Canon

end
