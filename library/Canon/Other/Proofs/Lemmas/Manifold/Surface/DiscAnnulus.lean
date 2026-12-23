import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# A disc enlarged by an annulus

An embedded disc and an embedded annulus that starts at its rim and otherwise misses it make
together an embedded disc.

## Main results

* `Canon.IsDiscMap.exists_extend_annulus`
-/

noncomputable section

open Set Metric Function

namespace Canon.IsDiscMap

variable {X : Type*} [TopologicalSpace X] {D : ℂ → X}

/-- A disc and an annulus at its rim, disjoint from it elsewhere, make a disc whose rim is the
other end of the annulus. -/
theorem exists_extend_annulus (hD : IsDiscMap D) {A : ℂ → ℝ → X}
    (hAc : ContinuousOn (uncurry A) (sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn (uncurry A) (sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ ζ ∈ sphere (0 : ℂ) 1, A ζ 0 = D ζ)
    (hout : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, A ζ t ∉ D '' closedBall 0 1) :
    ∃ f, IsDiscMap f ∧ (∀ z ∈ sphere (0 : ℂ) 1, f z = A z 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ D '' closedBall 0 1 ∨
        ∃ ζ ∈ sphere (0 : ℂ) 1, ∃ t ∈ Icc (0 : ℝ) 1, f z = A ζ t ∧ (z ∈ ball 0 1 → t < 1) := by
  classical
  set f : ℂ → X := fun z => if ‖z‖ ≤ 1 / 2 then D (2 * z) else A (circleDir z) (2 * ‖z‖ - 1)
  set R : Set ℂ := closedBall 0 1 ∩ {z | 1 / 2 ≤ ‖z‖}
  have hdir : ∀ z : ℂ, (circleDir z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have htwo : ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 → 2 * z ∈ closedBall (0 : ℂ) 1 := fun {z} h => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_two]
    linarith
  have hpar : ∀ {z : ℂ}, z ∈ R → 2 * ‖z‖ - 1 ∈ Icc (0 : ℝ) 1 := fun {z} hz => by
    have h1 : (1 : ℝ) / 2 ≤ ‖z‖ := hz.2
    exact ⟨by linarith, by linarith [mem_closedBall_zero_iff.1 hz.1]⟩
  have hR : EqOn f (fun z => A (circleDir z) (2 * ‖z‖ - 1)) R := fun z hz => by
    by_cases h : ‖z‖ ≤ 1 / 2
    · have h' : ‖z‖ = 1 / 2 := h.antisymm hz.2
      simp only [f, if_pos h, h']
      rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, h0 _ (hdir z)]
      congr 1
      conv_lhs => rw [← norm_mul_circleDir z, h']
      push_cast
      ring
    · exact if_neg h
  have hcases : ∀ z ∈ closedBall (0 : ℂ) 1, (‖z‖ ≤ 1 / 2 ∧ f z = D (2 * z)) ∨
      (1 / 2 < ‖z‖ ∧ z ∈ R ∧ f z = A (circleDir z) (2 * ‖z‖ - 1)) := fun z hz =>
    (le_or_gt ‖z‖ (1 / 2)).imp (fun h => ⟨h, if_pos h⟩)
      fun h => ⟨h, ⟨hz, h.le⟩, hR ⟨hz, h.le⟩⟩
  refine ⟨f, ⟨?_, ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
  · rw [show closedBall (0 : ℂ) 1 = closedBall 0 (1 / 2) ∪ R from Subset.antisymm
      (fun z hz => (le_total ‖z‖ (1 / 2)).imp mem_closedBall_zero_iff.2 fun h => ⟨hz, h⟩)
      (union_subset (closedBall_subset_closedBall (by norm_num)) inter_subset_left)]
    refine ((hD.continuousOn.comp (by fun_prop) fun z hz =>
      htwo (mem_closedBall_zero_iff.1 hz)).congr fun z hz =>
        if_pos (mem_closedBall_zero_iff.1 hz)).union_of_isClosed ?_ isClosed_closedBall
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    refine (hAc.comp (ContinuousOn.prodMk (continuous_subtype_val.comp_continuousOn fun z hz => ?_)
      (by fun_prop)) fun z hz => ⟨hdir z, hpar hz⟩).congr hR
    refine (continuousAt_circleDir fun h => ?_).continuousWithinAt
    have := hz.2
    simp only [mem_ofPred_eq, h, norm_zero] at this
    linarith
  · intro z hz w hw h
    rcases hcases z hz with ⟨hz', ez⟩ | ⟨hz', hzR, ez⟩ <;>
      rcases hcases w hw with ⟨hw', ew⟩ | ⟨hw', hwR, ew⟩ <;> rw [ez, ew] at h
    · exact mul_left_cancel₀ two_ne_zero (hD.injOn (htwo hz') (htwo hw') h)
    · exact absurd ⟨_, htwo hz', h⟩
        (hout _ (hdir w) _ ⟨by linarith, (hpar hwR).2⟩)
    · exact absurd ⟨_, htwo hw', h.symm⟩
        (hout _ (hdir z) _ ⟨by linarith, (hpar hzR).2⟩)
    · have e := hAi (x₁ := ((circleDir z : ℂ), 2 * ‖z‖ - 1))
        (x₂ := ((circleDir w : ℂ), 2 * ‖w‖ - 1)) ⟨hdir z, hpar hzR⟩ ⟨hdir w, hpar hwR⟩ h
      obtain ⟨e1, e2⟩ : (circleDir z : ℂ) = circleDir w ∧ 2 * ‖z‖ - 1 = 2 * ‖w‖ - 1 :=
        Prod.ext_iff.1 e
      rw [← norm_mul_circleDir z, ← norm_mul_circleDir w, show ‖z‖ = ‖w‖ by linarith, e1]
  · have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have e := hR (x := z) ⟨sphere_subset_closedBall hz, by
      show 1 / 2 ≤ ‖z‖
      linarith⟩
    refine e.trans ?_
    show A _ _ = _
    rw [show (circleDir z : ℂ) = z by
      conv_rhs => rw [← norm_mul_circleDir z, h1]
      simp, h1]
    norm_num
  · rcases hcases z hz with ⟨h, e⟩ | ⟨-, hzR, e⟩
    · exact Or.inl (e ▸ mem_image_of_mem D (htwo h))
    · exact Or.inr ⟨_, hdir z, _, hpar hzR, e, fun hb => by
        linarith [mem_ball_zero_iff.1 hb]⟩

end Canon.IsDiscMap

end
