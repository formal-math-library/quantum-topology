/-
One time at the ends of two tangles of bands which agree outside a compact set.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.CapCores
import Canon.Lemmas.Links5.Proofs.StatedBoundary.EndTime

/-!
# A common time for two tangles

Let two tangles of bands agree outside a compact set which contains no end of the second one.
Then there is one time which is a time at the ends of both tangles, vanishes near the compact set,
and grows along the cores at all ends of the second tangle and at the ends of the first one that
are also ends of the second.

## Main results

* `Links5.exists_common_isEndTime`: the common time.
* `Links5.IsSameEnd.alongVel_ne_zero`: at a common end a function grows along one band when it grows
  along the other.
-/

noncomputable section

open Set Filter Skein Skein.MarkedBridge
open Canon.Skein (endTime endTime_mem thickeningModel)
open Skein.KRel (fromEnd fromEnd_mem_Icc)
open scoped Manifold ContDiff Topology

namespace Links5

/-- The derivative of a function of a rectangle along its core, from an end inwards. -/
theorem hasDerivWithinAt_fromEnd {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g bandRect) (b : Bool)
    {v δ : ℝ} (hv : 0 < v) (hδ : v * δ ≤ 1) :
    HasDerivWithinAt (fun τ => g (fromEnd b (v * τ), 0))
      ((1 - 2 * endTime b) * v * alongVel g (endTime b, 0)) (Icc 0 δ) 0 := by
  have hp : ((endTime b, 0) : ℝ × ℝ) ∈ bandRect := ⟨endTime_mem b, by norm_num⟩
  have hl : HasDerivAt (fun τ : ℝ => ((fromEnd b (v * τ), 0) : ℝ × ℝ))
      ((1 - 2 * endTime b) * v, 0) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have h := (hasDerivAt_id (0 : ℝ)).const_mul v
    cases b
    · simpa [endTime] using h
    · have := h.const_sub 1
      norm_num [endTime] at this ⊢
      exact this
  have hm : MapsTo (fun τ : ℝ => ((fromEnd b (v * τ), 0) : ℝ × ℝ)) (Icc 0 δ) bandRect := fun τ hτ =>
    ⟨fromEnd_mem_Icc b ⟨mul_nonneg hv.le hτ.1, (mul_le_mul_of_nonneg_left hτ.2 hv.le).trans hδ⟩,
      by norm_num⟩
  refine ((hg.differentiableOn (by simp) _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq
    (0 : ℝ) hl.hasDerivWithinAt hm (by cases b <;> simp [endTime])).congr_deriv ?_
  rw [show (((1 - 2 * endTime b) * v, 0) : ℝ × ℝ) = ((1 - 2 * endTime b) * v) • (1, 0) by simp,
    map_smul]
  rfl

variable {F : Type*} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

/-- At a common end a function grows along one band when it grows along the other. -/
theorem IsSameEnd.alongVel_ne_zero {q : Fin m × Bool} {q' : Fin m' × Bool} (h : IsSameEnd a q a' q')
    {T : F × ℝ → ℝ} (hT : ContDiffOn ℝ ∞ (fun p => T (a q.1 p)) bandRect)
    (hT' : ContDiffOn ℝ ∞ (fun p => T (a' q'.1 p)) bandRect)
    (h0 : alongVel (fun p => T (a' q'.1 p)) (endTime q'.2, 0) ≠ 0) :
    alongVel (fun p => T (a q.1 p)) (endTime q.2, 0) ≠ 0 := by
  obtain ⟨v, hv, δ, hδ, h⟩ := h
  obtain ⟨η, hη, hηδ, hη1, hηv⟩ : ∃ η > 0, η ≤ δ ∧ 1 * η ≤ 1 ∧ v * η ≤ 1 :=
    ⟨min δ (min 1 v⁻¹), by positivity, min_le_left _ _,
      by rw [one_mul]; exact (min_le_right _ _).trans (min_le_left _ _),
      (le_inv_mul_iff₀ hv).1 (by rw [mul_one]; exact (min_le_right _ _).trans (min_le_right _ _))⟩
  have h1 := hasDerivWithinAt_fromEnd hT q.2 one_pos hη1
  have h2 := (hasDerivWithinAt_fromEnd hT' q'.2 hv hηv).congr
    (f₁ := fun τ => T (a q.1 (fromEnd q.2 (1 * τ), 0)))
    (fun τ hτ => by rw [one_mul, h τ ⟨hτ.1, hτ.2.trans hηδ⟩ 0 (by norm_num)])
    (by rw [one_mul, h 0 ⟨le_rfl, hδ.le⟩ 0 (by norm_num)])
  have e := (uniqueDiffOn_Icc hη 0 ⟨le_rfl, hη.le⟩).eq_deriv _ h1 h2
  intro h3
  rw [h3, mul_zero] at e
  have hb : 1 - 2 * endTime q'.2 ≠ 0 := by cases q'.2 <;> norm_num [endTime]
  exact mul_ne_zero (mul_ne_zero hb hv.ne') h0 e.symm

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **Two tangles which agree outside a compact set have a common time at their common ends.** -/
theorem exists_common_isEndTime (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') {K : Set (F × ℝ)} (hK : IsCompact K)
    (hsub : bandSystemSet c a ⊆ K ∪ bandSystemSet c' a')
    (hend : ∀ j b, a' j (endTime b, 0) ∉ K) :
    ∃ T : F × ℝ → ℝ, IsEndTime c a T ∧ IsEndTime c' a' T ∧ (∀ᶠ y in 𝓝ˢ K, T y = 0) ∧
      (∀ j b, alongVel (fun p => T (a' j p)) (endTime b, 0) ≠ 0) ∧
      ∀ (q : Fin m × Bool) (q' : Fin m' × Bool), IsSameEnd a q a' q' →
        alongVel (fun p => T (a q.1 p)) (endTime q.2, 0) ≠ 0 := by
  have hcl : IsClosed (bandSet c) := by
    have h0 : IsBandSystem thickeningModel c (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) :=
      ⟨h.1.1, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by
        simp [arcBandSet]⟩
    simpa [bandSystemSet, arcBandSet] using h0.isCompact.isClosed
  have hbd : ∀ j b, a' j (endTime b, 0) ∈ thickeningModel.boundary (F × ℝ) := fun j b =>
    (h'.1.2.2.2.2.1 j _ ⟨endTime_mem b, by norm_num⟩).2 (by cases b <;> simp [endTime])
  obtain ⟨T, hT, hTK, hTv⟩ := exists_isEndTime h' (hK.isClosed.union hcl)
  have hz : ∀ y ∈ K ∪ bandSet c, T y = 0 := fun y hy => hTK.self_of_nhdsSet y hy
  have hv : ∀ j b, alongVel (fun p => T (a' j p)) (endTime b, 0) ≠ 0 := fun j b =>
    hTv j b (not_or.2 ⟨hend j b, fun ⟨i, s, t, ht, e⟩ =>
      (thickeningModel.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.1.1.2.2.2.2 i s t ht)
        (e ▸ hbd j b)⟩)
  have hmem : ∀ j, ∀ p ∈ bandRect, a j p ∈ K ∪ bandSystemSet c' a' := fun j p hp =>
    hsub (.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩))
  refine ⟨T, ⟨hT.smooth, fun y hy => hz y (.inr hy), fun j p hp => ?_, fun j p hp he => ?_⟩, hT,
    hTK.filter_mono (nhdsSet_mono subset_union_left), hv, fun q q' hq => hq.alongVel_ne_zero
      (hT.smooth.comp_contMDiffOn (h.1.2.1 q.1)).contDiffOn
      (hT.smooth.comp_contMDiffOn (h'.1.2.1 q'.1)).contDiffOn (hv q'.1 q'.2)⟩
  · rcases hmem j p hp with hy | hy | hy
    · exact (hz _ (.inl hy)).ge
    · exact (hT.closed _ hy).ge
    · obtain ⟨j', p', hp', e⟩ := mem_iUnion.1 hy
      exact e ▸ hT.nonneg j' p' hp'
  · rcases hmem j p hp with hy | hy | hy
    · exact hz _ (.inl hy)
    · exact hT.closed _ hy
    · obtain ⟨j', p', hp', e⟩ := mem_iUnion.1 hy
      rw [← e]
      exact hT.ends j' p' hp' ((h'.1.2.2.2.2.1 j' p' hp').1
        (e ▸ (h.1.2.2.2.2.1 j p hp).2 he))

end Links5
