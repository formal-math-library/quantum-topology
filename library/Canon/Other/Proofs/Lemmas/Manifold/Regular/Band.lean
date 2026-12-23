import Canon.Other.Proofs.Lemmas.Manifold.Flow.CollarClock

/-!
# The collar of a regular band

A band between two values of a smooth function which is compact and has no critical point is the
whole domain of a collar by a flow: its flow raises the function at unit speed through the band.

## Main results

* `Canon.exists_isFlowCollar_band`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : M → ℝ}

/-- A compact band without critical points, less its two ends, has a collar by a flow on all of
it. -/
theorem exists_isFlowCollar_band (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F) {l u : ℝ}
    (hC : IsCompact (F ⁻¹' Icc l u))
    (hreg : ∀ x ∈ F ⁻¹' Icc l u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F x ≠ 0) :
    ∃ (Φ : ℝ → M → M) (X : M → E),
      IsFlowCollar (fun x => F x - (l + u) / 2) Φ X ((u - l) / 2) (F ⁻¹' Ioo l u) := by
  obtain ⟨X, K, V, hXs, hK, hzero, hV, hCV, -, hXH⟩ :=
    exists_field_mfderiv_eq_one isOpen_univ hF.contMDiffOn hC (subset_univ _) hreg
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := exists_flow_of_eq_zero hXs hK hzero
  have hΦ := contMDiff_flow_of_eq_zero hXs hΦ0 hint hK hzero
  have hΦc : ∀ x, Continuous fun s => Φ s x := fun x =>
    hΦ.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have hd : ∀ x t, Φ t x ∈ V → HasDerivAt (fun s => F (Φ s x) - s) 0 t := fun x t ht => by
    have h1 := ((hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hint x t)).hasFDerivAt
    have h2 : HasDerivAt (fun s => F (Φ s x)) 1 t := by
      let L : ℝ →L[ℝ] ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F (Φ t x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t x)))
      have h3 : L 1 = 1 :=
        (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F (Φ t x)) (one_smul ℝ (X (Φ t x)))).trans
          (hXH _ ht)
      have h4 : HasFDerivAt (fun s => F (Φ s x)) L t := h1
      simpa [h3] using h4.hasDerivAt
    simpa using h2.fun_sub (hasDerivAt_id' t)
  -- the times up to which the height has risen at unit speed are open and closed in the band
  have hlev : ∀ x, F x ∈ Ioo l u → ∀ t, F x + t ∈ Ioo l u → F (Φ t x) = F x + t := by
    intro x hx t ht
    set T := {s : ℝ | F (Φ s x) = F x + s}
    have hT : IsClosed T :=
      isClosed_eq (hF.continuous.comp (hΦc x)) (continuous_const.add continuous_id)
    have key : ∀ s ∈ uIcc 0 t, s ∈ T → s ∈ interior T := fun s hs hsT => by
      have hm : F x + s ∈ Ioo l u := by
        rcases mem_uIcc.1 hs with h | h <;> constructor <;>
          linarith [hx.1, hx.2, ht.1, ht.2, h.1, h.2]
      have hsV : Φ s x ∈ V :=
        hCV (show F (Φ s x) ∈ Icc l u from hsT ▸ Ioo_subset_Icc_self hm)
      obtain ⟨ε, hε, hεV⟩ := Metric.eventually_nhds_iff.1
        ((hΦc x).continuousAt.preimage_mem_nhds (hV.mem_nhds hsV))
      refine mem_interior.2 ⟨Metric.ball s ε, fun r hr => ?_, Metric.isOpen_ball,
        Metric.mem_ball_self hε⟩
      have := (convex_ball s ε).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (fun y hy => (hd x y (hεV hy)).hasDerivWithinAt) (fun _ _ => by simp)
        (Metric.mem_ball_self hε) hr
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
      show F (Φ r x) = F x + r
      have hs' : F (Φ s x) = F x + s := hsT
      linarith
    have h0 : (0 : ℝ) ∈ interior T :=
      key 0 left_mem_uIcc (show F (Φ 0 x) = F x + 0 by rw [hΦ0, add_zero])
    refine show t ∈ T from interior_subset
      (isPreconnected_uIcc.subset_left_of_subset_union isOpen_interior
      hT.isOpen_compl (disjoint_compl_right.mono_left interior_subset) (fun s hs => ?_)
      ⟨0, left_mem_uIcc, h0⟩ right_mem_uIcc)
    by_cases h : s ∈ T
    · exact Or.inl (key s hs h)
    · exact Or.inr h
  refine ⟨Φ, X, isOpen_Ioo.preimage hF.continuous, (hF.sub contMDiff_const).contMDiffOn, hΦ, hXs,
    hΦ0, hadd, hint, fun x hx => abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun x hx t ht => ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hm : F x + t ∈ Ioo l u := ⟨by linarith, by linarith⟩
  refine ⟨show F (Φ t x) ∈ Ioo l u from (hlev x hx t hm).symm ▸ hm, ?_⟩
  rw [hlev x hx t hm]
  ring

end Canon
