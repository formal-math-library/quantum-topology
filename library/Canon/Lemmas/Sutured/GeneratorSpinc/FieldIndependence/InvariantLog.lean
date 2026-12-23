/-
Logarithms on closed sets that the flow carries downwards.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.Sutured.Slides.SideRetraction
import Mathlib.Analysis.Complex.Tietze

/-!
# Logarithms on sets invariant downwards

A closed part of the lower side of a height flow that holds no saddle and is carried into itself
backwards is carried uniformly close to the bottom.  So a function without zeros on it that has a
logarithm on its points of the boundary of the manifold has one on all of it.

## Main results

* `Sutured.IsHeightFlow.exists_time_mapsTo_bottom`: uniformly close to the bottom.
* `Sutured.IsHeightFlow.hasLogOn_of_boundary`: the logarithm.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function ContinuousLog

noncomputable section

namespace Sutured.IsHeightFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  {ι : Type*} [Finite ι] {a : ι → M}

variable (h : IsHeightFlow v g Θ)
  (hz : ∀ q, v q = 0 → -1 < g q → g q ≤ 0 → q ∈ range a) {Z : Set M} (hZ : IsClosed Z)
  (hZg : ∀ q ∈ Z, g q ≤ 0) (hdown : ∀ q ∈ Z, ∀ t ≤ (0 : ℝ), Θ t q ∈ Z) (hZa : ∀ i, a i ∉ Z)

include h hz hZ hZg hdown hZa

/-- Backwards the set comes uniformly below any level above the bottom. -/
theorem exists_time_mapsTo_bottom {b : ℝ} (hb : -1 < b) :
    ∃ T ≥ (0 : ℝ), ∀ q ∈ Z, g (Θ (-T) q) < b := by
  have hgc := h.contMDiff_height.continuous
  have hpt : ∀ q ∈ Z, ∃ T : ℝ, 0 ≤ T ∧ g (Θ (-T) q) < b := by
    intro q hq
    rcases lt_or_ge (g q) b with hlt | hle
    · exact ⟨0, le_rfl, by rwa [neg_zero, h.map_zero]⟩
    have hv : v q ≠ 0 := fun h0 => by
      obtain ⟨i, rfl⟩ := hz q h0 (hb.trans_le hle) (hZg q hq)
      exact hZa i hq
    set b' := (-1 + b) / 2 with hb'
    rcases h.exists_time_or_tendsto_atBot hv (c := b') (by linarith)
      ((finite_range a).subset fun p hp => hz p hp.1 (by linarith [hp.2.1]) (hp.2.2.trans (hZg q hq)))
      with ⟨t, ht⟩ | ⟨p, hp0, hp, hlim⟩
    · refine ⟨-t, ?_, by rw [neg_neg, ht]; linarith⟩
      by_contra hlt
      have := h.strictMono_height hv (show (0 : ℝ) < t by linarith)
      simp only [h.map_zero, ht] at this
      linarith
    · obtain ⟨i, rfl⟩ := hz p hp0 (by linarith [hp.1]) (hp.2.trans (hZg q hq))
      exact absurd (hZ.mem_of_tendsto hlim ((eventually_le_atBot 0).mono (hdown q hq))) (hZa i)
  obtain ⟨s, hs⟩ := hZ.isCompact.elim_finite_subcover
    (fun n : ℕ => {q | g (Θ (-(n : ℝ)) q) < b})
    (fun n => isOpen_lt (hgc.comp (h.continuous_time _)) continuous_const) fun q hq => by
      obtain ⟨T, -, hT⟩ := hpt q hq
      obtain ⟨n, hn⟩ := exists_nat_ge T
      exact mem_iUnion.2 ⟨n, (h.monotone_height q (neg_le_neg hn)).trans_lt hT⟩
  refine ⟨(s.sup id : ℕ), Nat.cast_nonneg _, fun q hq => ?_⟩
  obtain ⟨n, hn, hqn⟩ := mem_iUnion₂.1 (hs hq)
  exact (h.monotone_height q (neg_le_neg (Nat.cast_le.2 (Finset.le_sup (f := id) hn)))).trans_lt hqn

/-- **Logarithms from the boundary.**  A function without zeros on the set has a logarithm on it
if it has one on the part in the boundary. -/
theorem hasLogOn_of_boundary {f : M → ℂ} (hf : ContinuousOn f Z) (hf0 : ∀ q ∈ Z, f q ≠ 0)
    (hlog : HasLogOn f (Z ∩ (𝓡∂ 3).boundary M)) : HasLogOn f Z := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  obtain ⟨l₀, hl₀, he⟩ := hlog
  have hbd : IsClosed ((𝓡∂ 3).boundary M) := by
    rw [← ModelWithCorners.compl_interior]
    exact (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).isClosed_compl
  set B := Z ∩ (𝓡∂ 3).boundary M with hB
  have hBc : IsClosed B := hZ.inter hbd
  obtain ⟨l, hl⟩ :=
    (ContinuousMap.mk (B.domRestrict l₀) hl₀.domRestrict).exists_restrict_eq hBc
  have hlB : ∀ q ∈ B, l q = l₀ q := fun q hq => DFunLike.congr_fun hl ⟨q, hq⟩
  set k : M → ℂ := fun q => f q * Complex.exp (-l q)
  have hk : ContinuousOn k Z := hf.mul (l.continuous.neg.cexp).continuousOn
  have hk0 : ∀ q ∈ Z, k q ≠ 0 := fun q hq => mul_ne_zero (hf0 q hq) (Complex.exp_ne_zero _)
  have hkB : ∀ q ∈ B, k q = 1 := fun q hq => by
    simp only [k, he q hq, hlB q hq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  -- near the bottom the rest is near one
  obtain ⟨U, hU, hUk⟩ := continuousOn_iff'.1 hk Complex.slitPlane Complex.isOpen_slitPlane
  obtain ⟨b, hb1, hb⟩ : ∃ b : ℝ, -1 < b ∧ ∀ q ∈ Z, g q ≤ b → k q ∈ Complex.slitPlane := by
    have hC : IsCompact (Z \ U) := hZ.isCompact.diff hU
    have hpos : ∀ q ∈ Z \ U, -1 < g q := fun q hq => by
      refine (abs_lt.1 (h.abs_lt_one q ?_)).1
      rw [← (𝓡∂ 3).compl_boundary, mem_compl_iff]
      intro hqb
      have h1 : k q ∈ Complex.slitPlane := hkB q ⟨hq.1, hqb⟩ ▸ Complex.one_mem_slitPlane
      exact hq.2 ((hUk.subset ⟨h1, hq.1⟩).1)
    rcases (Z \ U).eq_empty_or_nonempty with he' | hne
    · exact ⟨0, by norm_num, fun q hq _ =>
        (hUk.symm.subset ⟨sdiff_eq_empty.1 he' hq, hq⟩).1⟩
    · obtain ⟨m, hm, hmin⟩ := hC.exists_isMinOn hne h.contMDiff_height.continuous.continuousOn
      refine ⟨(-1 + g m) / 2, by linarith [hpos m hm], fun q hq hqb => ?_⟩
      have hqU : q ∈ U := by_contra fun hqU => by
        have hle : g m ≤ g q := hmin ⟨hq, hqU⟩
        linarith [hpos m hm]
      exact (hUk.symm.subset ⟨hqU, hq⟩).1
  obtain ⟨T, hT0, hT⟩ := h.exists_time_mapsTo_bottom hz hZ hZg hdown hZa hb1
  -- drawn to the bottom the rest has a logarithm
  have hmaps : ∀ p ∈ Z ×ˢ Icc (0 : ℝ) 1, Θ (-(T * (1 - p.2))) p.1 ∈ Z := fun p hp =>
    hdown _ hp.1 _ (neg_nonpos.2 (mul_nonneg hT0 (by linarith [hp.2.2])))
  have hc : ContinuousOn (fun p : M × ℝ => k (Θ (-(T * (1 - p.2))) p.1)) (Z ×ˢ Icc (0 : ℝ) 1) :=
    hk.comp (h.continuous_flow.comp (f := fun p : M × ℝ => (-(T * (1 - p.2)), p.1))
      (by fun_prop)).continuousOn hmaps
  have hstart : HasLogOn (fun q => k (Θ (-(T * (1 - (0 : ℝ)))) q)) Z := by
    have hsl : ∀ q ∈ Z, k (Θ (-(T * (1 - (0 : ℝ)))) q) ∈ Complex.slitPlane := fun q hq => by
      simp only [sub_zero, mul_one]
      exact hb _ (hdown q hq _ (neg_nonpos.2 hT0)) (hT q hq).le
    refine ⟨fun q => Complex.log (k (Θ (-(T * (1 - (0 : ℝ)))) q)),
      ((hk.comp (h.continuous_time _).continuousOn fun q hq =>
        hmaps (q, 0) ⟨hq, left_mem_Icc.2 zero_le_one⟩)).clog hsl, fun q hq => ?_⟩
    exact (Complex.exp_log (Complex.slitPlane_ne_zero (hsl q hq))).symm
  have hk' : HasLogOn k Z := (HasLogOn.of_homotopy hZ.isCompact _ hc
    (fun p hp => hk0 _ (hmaps p hp)) hstart).congr fun q _ => by simp [h.map_zero]
  exact (hk'.mul (hasLogOn_exp l.continuous.continuousOn)).congr fun q _ => by
    simp only [k, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

end Sutured.IsHeightFlow
