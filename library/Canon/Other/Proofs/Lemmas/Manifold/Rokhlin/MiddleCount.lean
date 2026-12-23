import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleHandles
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The critical points of the middle handles

Off the centres of the saddle charts the height varies at unit speed along an orbit, or along a
radial line of an axis, so there are at most as many critical points between the two levels as
handles.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A function that varies to first order along a differentiable curve is not critical there. -/
theorem not_isCriticalPoint_of_curve {f : X → ℝ} {γ : ℝ → X} {s d : ℝ} (hd : d ≠ 0)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s) (h : HasDerivAt (f ∘ γ) d s) :
    ¬ IsCriticalPoint I f (γ s) := fun hc ↦ hd <| by
  have h1 := hc.1.hasMFDerivAt.comp s hγ.hasMFDerivAt
  rw [hc.2] at h1
  have e := DFunLike.congr_fun (h1.mfderiv.symm.trans h.hasFDerivAt.hasMFDerivAt.mfderiv) (1 : ℝ)
  exact (one_smul ℝ d).symm.trans e.symm

namespace Bordism.MiddleHandles

variable {M : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {N N' : ClosedOrientedManifold 3} {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier}
  {ι' : N'.carrier → W.carrier}

/-- Between the levels the only critical points are the centres of the saddle charts. -/
theorem eq_chart_zero_of_isCriticalPoint (K : W.MiddleHandles f a b ι ι') {x : W.carrier}
    (hx : IsCriticalPoint (collarModel 3) f x) (hf : f x ∈ Ioo a b) : ∃ j, K.chart j 0 = x := by
  have hband : f x ∈ Ioo K.lo K.hi := ⟨K.lo_lt.trans hf.1, hf.2.trans K.lt_hi⟩
  by_cases hax : x ∈ ⋃ j, K.chart j '' saddleAxes K.width K.lo K.hi (K.value j)
  · obtain ⟨j, p, ⟨hp, haxis⟩, rfl⟩ := mem_iUnion.1 hax
    refine ⟨j, congrArg (K.chart j) (by_contra fun hp0 ↦ ?_)⟩
    have hline : HasDerivAt (fun s : ℝ ↦ s • p) p 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
    have hchart : MDifferentiableAt 𝓘(ℝ, ℝ) (collarModel 3) (fun s : ℝ ↦ K.chart j (s • p)) 1 := by
      refine MDifferentiableAt.comp 1 ?_ hline.differentiableAt.mdifferentiableAt
      rw [one_smul]
      exact (K.chart_isLocalDiffeomorphAt j p hp).contMDiffAt.mdifferentiableAt (by simp)
    have hd : HasDerivAt (f ∘ fun s : ℝ ↦ K.chart j (s • p))
        (2 * (-‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) 1 := by
      have hquad : HasDerivAt (fun s : ℝ ↦ K.value j + s ^ 2 * (-‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
          (2 * (-‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) 1 := by
        simpa using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const _).const_add (K.value j)
      refine hquad.congr_of_eventuallyEq ?_
      have hopen : IsOpen (saddleDomain K.width K.lo K.hi (K.value j)) :=
        (isOpen_lt (continuous_fst.norm.mul continuous_snd.norm) continuous_const).inter
          (isOpen_Ioo.preimage (f := fun p : ℂ × ℂ ↦ K.value j - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
            (by fun_prop))
      filter_upwards [hline.continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (by rwa [one_smul]))] with s hs
      show f (K.chart j (s • p)) = _
      rw [K.chart_height j _ hs]
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hne : (2 : ℝ) * (-‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≠ 0 := by
      rcases haxis with h | h
      · have : p.2 ≠ 0 := fun h2 ↦ hp0 (Prod.ext h h2).symm
        simp [h, this]
      · have : p.1 ≠ 0 := fun h1 ↦ hp0 (Prod.ext h1 h).symm
        simp [h, this]
    have := not_isCriticalPoint_of_curve hne hchart hd
    rw [one_smul] at this
    exact this hx
  · obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ :
        x ∈ K.orbit '' ((⋃ j, coreCircle (K.tube j))ᶜ ×ˢ Ioo K.lo K.hi) := by
      rw [K.orbit_image]
      exact ⟨hband, hax⟩
    exfalso
    refine not_isCriticalPoint_of_curve one_ne_zero (γ := fun s ↦ K.orbit (y, s))
      ((K.orbit_isLocalDiffeomorphAt y hy t ht).contMDiffAt.mdifferentiableAt (by simp)
        |>.comp t (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) ?_ hx
    refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact K.orbit_height y hy s hs

/-- There are at most as many critical points between the levels as handles. -/
theorem ncard_criticalPoints_le (K : W.MiddleHandles f a b ι ι') :
    {x | IsCriticalPoint (collarModel 3) f x ∧ f x ∈ Ioo a b}.ncard ≤ K.count := by
  refine (ncard_le_ncard (t := range fun j ↦ K.chart j 0)
    (fun x hx ↦ K.eq_chart_zero_of_isCriticalPoint hx.1 hx.2) (finite_range _)).trans ?_
  rw [← image_univ]
  exact (ncard_image_le (s := univ)).trans (by simp)

end Bordism.MiddleHandles

end Canon

end
