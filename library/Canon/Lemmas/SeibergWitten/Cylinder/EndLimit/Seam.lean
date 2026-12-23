/-
The necks of capped profiles off and inside the strips.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.NeckChart
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Pointwise

/-!
# Strips of the capped profiles

Off the strip `|τ| ≤ 1 / m` the frames of all capped profiles of parameter at least `m` agree,
with their volumes and their equations, and in coordinates of the necks they differ by shifts.
The strip `|τ| ≤ 1 / N` of a neck is the part at depth at least `stripDepth N`.

## Main results

* `SeibergWitten.Cylinder.IsCollar.frameVolume_restrict_eq`: the volumes.
* `SeibergWitten.Cylinder.IsCollar.seibergWittenAt_stretchFrame_eq`: the equations.
* `SeibergWitten.Cylinder.IsCollar.exists_stripCutoff`: cut-offs of the strips.
* `SeibergWitten.Cylinder.abs_neckTime_le_iff`: the strips in arclength.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

/-- Half the neck beyond the depth of a wider strip is the arclength of its edge. -/
theorem arcLength_one_div {N n : ℝ} (hN : 4 ≤ N) (hn : N ≤ n) :
    arcLength (cappedProfile n) (1 / N) = neckLength n - stripDepth N := by
  have hn0 : 0 < n := by linarith
  have hN0 : (0 : ℝ) < 1 / N := by
    have : 0 < N := by linarith
    positivity
  have h := neckLength_sub_abs_arcLength hn0 (t := 1 / N)
    ((one_div_le_one_div_of_le (by linarith) hn).trans (le_abs_self _))
    ((abs_of_pos hN0).trans_le (one_div_le_one_div_of_le four_pos hN))
  have h0 : arcLength (cappedProfile n) 0 = 0 := intervalIntegral.integral_same
  rw [abs_of_nonneg (h0.symm.trans_le ((strictMono_arcLength
    (isNeckProfile_cappedProfile n)).monotone hN0.le))] at h
  rw [stripDepth, ← h]
  ring

/-- **A strip in arclength.** -/
theorem abs_neckTime_le_iff {N n s : ℝ} (hN : 4 ≤ N) (hn : N ≤ n) :
    |neckTime (cappedProfile n) s| ≤ 1 / N ↔ |s| ≤ neckLength n - stripDepth N := by
  have hρ := isNeckProfile_cappedProfile n
  conv_rhs => rw [← arcLength_neckTime hρ s, ← arcLength_one_div hN hn]
  rw [abs_le, abs_le, ← arcLength_cappedProfile_neg, (strictMono_arcLength hρ).le_iff_le,
    (strictMono_arcLength hρ).le_iff_le]

/-- **An open strip in arclength.** -/
theorem abs_neckTime_lt_iff {N n s : ℝ} (hN : 4 ≤ N) (hn : N ≤ n) :
    |neckTime (cappedProfile n) s| < 1 / N ↔ |s| < neckLength n - stripDepth N := by
  have hρ := isNeckProfile_cappedProfile n
  conv_rhs => rw [← arcLength_neckTime hρ s, ← arcLength_one_div hN hn]
  rw [abs_lt, abs_lt, ← arcLength_cappedProfile_neg, (strictMono_arcLength hρ).lt_iff_lt,
    (strictMono_arcLength hρ).lt_iff_lt]

/-- Levels of the strips with depths as far apart as one likes. -/
theorem exists_levels (D : ℝ) :
    ∃ N : ℕ → ℕ, (∀ i, 4 ≤ N i) ∧ StrictMono N ∧ D ≤ stripDepth (N 0) ∧
      ∀ i, stripDepth (N i) + 5 ≤ stripDepth (N (i + 1)) := by
  have h : ∀ (m : ℕ) (d : ℝ), ∃ j : ℕ, m < j ∧ 4 ≤ j ∧ d ≤ stripDepth j := fun m d => by
    obtain ⟨j, hj⟩ := eventually_atTop.1 ((eventually_gt_atTop m).and ((eventually_ge_atTop 4).and
      ((tendsto_stripDepth.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop d)))
    exact ⟨j, hj j le_rfl⟩
  choose f hf₁ hf₂ hf₃ using h
  let N : ℕ → ℕ := Nat.rec (f 0 D) fun _ m => f m (stripDepth m + 5)
  exact ⟨N, fun i => by cases i <;> exact hf₂ _ _, strictMono_nat_of_lt_succ fun i => hf₁ _ _,
    hf₃ _ _, fun i => hf₃ _ _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U V : Set M} {τ : M → ℝ}

omit [TopologicalSpace M] in
/-- Off a strip the coordinate is beyond it. -/
theorem notMem_strip_iff {c : ℝ} {x : M} :
    x ∈ (V ∩ τ ⁻¹' Icc (-c) c)ᶜ ↔ (x ∈ V → c < |τ x|) := by
  simp only [mem_compl_iff, mem_inter_iff, mem_preimage, mem_Icc, ← abs_le, not_and, not_le]

omit [TopologicalSpace M] in
/-- A wider strip contains a thinner one. -/
theorem compl_strip_subset {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) :
    (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ ⊆ (V ∩ τ ⁻¹' Icc (-(1 / n)) (1 / n))ᶜ := fun x hx => by
  rw [notMem_strip_iff] at hx ⊢
  exact fun h => (one_div_le_one_div_of_le hm hmn).trans_lt (hx h)

omit [TopologicalSpace M] in
/-- **The profiles agree off a strip.** -/
theorem neckScale_cappedProfile_eq {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) {x : M}
    (hx : x ∈ (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ) :
    neckScale V τ (cappedProfile n) x = neckScale V τ (cappedProfile m) x := by
  by_cases h : x ∈ V
  · have h' := (notMem_strip_iff.1 hx h).le
    rw [neckScale_of_mem h, neckScale_of_mem h, cappedProfile_eq hm h',
      cappedProfile_eq (hm.trans_le hmn) ((one_div_le_one_div_of_le hm hmn).trans h')]
  · simp [neckScale, indicator_of_notMem h]

omit [IsManifold I ∞ M] in
/-- **The frames agree off a strip.** -/
theorem stretchFrame_cappedProfile_eq {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) {x : M}
    (hx : x ∈ (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ) (i : Fin 3) :
    stretchFrame V τ (cappedProfile n) e i x = stretchFrame V τ (cappedProfile m) e i x := by
  simp only [stretchFrame, stretchFactor, neckScale_cappedProfile_eq hm hmn hx]

omit [IsManifold I ∞ M] in
/-- The derivatives along the frames agree off a strip. -/
theorem frameDeriv_cappedProfile_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) {x : M}
    (hx : x ∈ (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ) (i : Fin 3) (f : M → W) :
    frameDeriv (stretchFrame V τ (cappedProfile n) e) i f x =
      frameDeriv (stretchFrame V τ (cappedProfile m) e) i f x := by
  unfold frameDeriv
  rw [stretchFrame_cappedProfile_eq hm hmn hx]

/-- Off a strip the two frames are identified. -/
theorem IsCollar.isFrameIdentification_compl_strip (hU : IsCollar he u V τ) {m n : ℝ} (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    IsFrameIdentification (stretchFrame V τ (cappedProfile n) e)
      (stretchFrame V τ (cappedProfile m) e) (OpenPartialHomeomorph.ofSet
        (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ
        (hU.isClosed_inter_preimage (one_div_le_one_div_of_le two_pos hm)).isOpen_compl) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  mfderiv_eq x hx i := by
    show mfderiv I I id x (stretchFrame V τ (cappedProfile n) e i x) = _
    rw [mfderiv_id]
    exact stretchFrame_cappedProfile_eq (by linarith) hmn hx i

variable [FiniteDimensional ℝ E]

/-- **The equations agree off a strip.** -/
theorem IsCollar.seibergWittenAt_stretchFrame_eq (hU : IsCollar he u V τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : ℝ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ m n x, neckScale V τ (cappedProfile m) x = neckScale V τ (cappedProfile n) x →
      η m x = η n x)
    {m n : ℝ} (hm : 2 ≤ m) (hmn : m ≤ n) {x : M}
    (hx : x ∈ (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u (η n) x J =
      seibergWittenAt (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile m)) u (η m) x
        J := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine seibergWittenAt_of_identification (hU.isFrameIdentification_compl_strip hm hmn) hu
    (fun y _ => ?_) hx (fun k => ?_) J
  · rw [hU.direction_stretchFrame (isNeckProfile_cappedProfile n),
      hU.direction_stretchFrame (isNeckProfile_cappedProfile m)]
    rfl
  · rw [hη n m x (neckScale_cappedProfile_eq (by linarith) hmn hx),
      stretchFrame_cappedProfile_eq (by linarith) hmn hx,
      stretchFrame_cappedProfile_eq (by linarith) hmn hx]
    rfl

/-- **The volumes agree off a strip.** -/
theorem IsCollar.frameVolume_restrict_eq [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    (hU : IsCollar he u V τ) {m n : ℝ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (frameVolume (stretchFrame V τ (cappedProfile n) e)).restrict
        (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ =
      (frameVolume (stretchFrame V τ (cappedProfile m) e)).restrict
        (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ := by
  have h := (hU.isFrameIdentification_compl_strip hm hmn).map_restrict
  simpa using h

omit [FiniteDimensional ℝ E] in
/-- **Cut-offs of the strips.** -/
theorem IsCollar.exists_stripCutoff (hU : IsCollar he u V τ) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ 1 / 4) :
    ∃ ζ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ζ ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ V, |τ x| ≤ s → ζ x = 1) ∧ ∀ x, (x ∈ V → t ≤ |τ x|) → ζ x = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨s, t, hs, hst⟩
  have hb0 : ∀ p : ℝ, t ≤ |p| → b p = 0 := fun p hp =>
    b.zero_of_le_dist (by simpa [Real.dist_eq, b] using hp)
  obtain ⟨ζ, hζ, hζU, hζout, -⟩ :=
    hU.exists_extension (φ := b) b.contDiff fun p hp => hb0 p (ht.trans hp)
  refine ⟨ζ, hζ, fun x => ?_, fun x hx hxs => ?_, fun x hx => ?_⟩
  · by_cases h : x ∈ V
    · rw [hζU x h]
      exact ⟨b.nonneg, b.le_one⟩
    · rw [hζout x h]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [hζU x hx]
    exact b.one_of_mem_closedBall (by simpa [Real.dist_eq, b] using hxs)
  · by_cases h : x ∈ V
    · rw [hζU x h]
      exact hb0 _ (hx h)
    · exact hζout x h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
/-- **Coordinates of two necks differ by a shift** near a point outside the thinner strip. -/
theorem neckChart_eventuallyEq_shift (Φ : (Fin 3 → ℝ) → M) {m n : ℝ} (hm : 4 ≤ m) (hmn : m ≤ n)
    {y : Fin 3 → ℝ} (hy : |y 2| < neckLength m)
    (h : 1 / m < |neckTime (cappedProfile m) (y 2)|) :
    (fun z => neckChart Φ n
        (z + Pi.single 2 ((if 0 ≤ y 2 then 1 else -1) * (neckLength n - neckLength m)))) =ᶠ[𝓝 y]
      neckChart Φ m := by
  have hm0 : 0 < m := by linarith
  have hρ := isNeckProfile_cappedProfile m
  have hy0 : y 2 ≠ 0 := fun h0 => by
    have h00 : neckTime (cappedProfile m) (y 2) = 0 := by
      have h1 : arcLength (cappedProfile m) 0 = 0 := intervalIntegral.integral_same
      conv_lhs => rw [h0, ← h1]
      exact neckTime_arcLength hρ 0
    rw [h00, abs_zero] at h
    linarith [one_div_pos.2 hm0]
  have hc : Continuous fun z : Fin 3 → ℝ => z 2 := continuous_apply 2
  have hsign : ∀ᶠ z : Fin 3 → ℝ in 𝓝 y, (0 ≤ z 2 ↔ 0 ≤ y 2) := by
    rcases hy0.lt_or_gt with h0 | h0
    · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with z hz
      simp [not_le.2 hz, not_le.2 h0]
    · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h0] with z hz
      simp [hz.le, h0.le]
  filter_upwards [hsign, hc.abs.continuousAt.eventually_lt continuousAt_const hy,
    continuousAt_const.eventually_lt
      (((contDiff_neckTime hρ).1.continuous.comp hc).abs.continuousAt) h] with z h1 h2 h3
  have h' := neckChart_shift Φ hm0 (hm0.trans_le hmn) h2 h3.le
    ((one_div_le_one_div_of_le hm0 hmn).trans h3.le)
  simp only [h1] at h'
  exact h'

end SeibergWitten.Cylinder

end
