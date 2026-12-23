/-
The scale of two points times its logarithm is the form of a regular functional and not smooth.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.SmoothSpan
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.CornerCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.LogClosure

/-!
# The scale of two points times its logarithm

The scale of two points of a manifold in a Euclidean space, a multiple of their distance, times its
logarithm is a form that is left by integrating further points out of smooth forms on the
compactified configurations.  It is smooth near no point of the diagonal.  So the functionals given
by smooth forms with a field at every point are fewer than the regular functionals, on every closed
manifold of positive dimension.

## Main definitions

* `QuantisationTheory.BVBFV.scaleLog`: the scale of two points times its logarithm.

## Main results

* `QuantisationTheory.BVBFV.isFreeForm_scaleLog`: it is left by integrating points out.
* `QuantisationTheory.BVBFV.exists_apply_ne_scaleLog`: it is smooth on no open set.
* `QuantisationTheory.BVBFV.exists_isFreeForm_notMem_smoothSpan`: **it is the form of a regular
  functional that smooth forms with a field at every point do not give.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Filter Set
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {ε : N → EuclideanSpace ℝ (Fin D)}

/-- The scale of two points of an embedded manifold times its logarithm. -/
def scaleLog (ε : N → EuclideanSpace ℝ (Fin D)) (y : Fin 2 → N) :
    PowerVector n 2 [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0)
    (clusterScale (ε ∘ y) Finset.univ * Real.log (clusterScale (ε ∘ y) Finset.univ))

variable [IsManifold (𝓡 n) ∞ N]

/-- Two points meet along a smooth path of the compactified configurations, and their scale is the
time times a factor with a positive limit. -/
theorem exists_meetingPath (hn : n ≠ 0)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {U : Set N} (hU : IsOpen U) {x : N} (hx : x ∈ U) :
    ∃ (y : ℝ → Fin 2 → N) (B : ℝ → BlowupSpace D 2) (σ : ℝ → ℝ), ContDiffAt ℝ ∞ B 0 ∧
      ContinuousAt σ 0 ∧ 0 < σ 0 ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), Injective (y h) ∧ (∀ a, y h a ∈ U) ∧
        blowupMap (ε ∘ y h) = B h ∧ clusterScale (ε ∘ y h) Finset.univ = h * σ h := by
  set φ := extChartAt (𝓡 n) x with hφ
  set g := chartImmersion (n := n) ε x with hg
  have hT : IsOpen φ.target := isOpen_extChartAt_target x
  have ha : φ x ∈ φ.target := mem_extChartAt_target x
  obtain ⟨H, W, hH, hW, haW, hH1, hH2⟩ := exists_relativePosition (g := g) (a := φ x)
    (eventually_of_mem (hT.mem_nhds ha) fun u hu =>
      (contDiffOn_chartImmersion h₁ x).contDiffAt (hT.mem_nhds hu))
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1 with hv
  have hv0 : v ≠ 0 := fun h => by simpa [hv] using congrArg norm h
  set u : ℝ → Fin 2 → EuclideanSpace ℝ (Fin D) := fun h => ![0, H (φ x, h, v)] with hu
  have hus : ContDiff ℝ ∞ u := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_const
    · exact hH.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have h0 : u 0 0 ≠ u 0 1 := fun h => hv0 (injective_fderiv_chartImmersion h₁ h₃ x ha
    (((hH2 _ v haW).symm.trans h.symm).trans (map_zero _).symm))
  set s : Set ℝ := {h | u h 0 ≠ u h 1} with hs
  obtain ⟨B, V, hV, hsV, hB, hBe⟩ := exists_blowupLift (s := s) isOpen_univ (subset_univ _)
    (fun _ _ => g (φ x)) (fun _ h => h) (fun _ => u) (x := fun h i => g (φ x) + h • u h i)
    (contDiff_pi.2 fun i => contDiff_const.add (contDiff_id.smul (contDiff_pi.1 hus i))).contDiffOn
    (fun _ => hus.contDiffOn) (fun _ _ _ _ _ _ => rfl) fun S hS h hh => by
      have hS : S = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm S.card_le_univ hS)
      exact ⟨0, hS ▸ Finset.mem_univ _, 1, hS ▸ Finset.mem_univ _, hh⟩
  have hσ : Continuous fun h => clusterScale (u h) Finset.univ := by
    simp only [clusterScale_eq_norm]
    exact ((clusterCLM _).continuous.comp hus.continuous).norm
  have hpath : Tendsto (fun h : ℝ => φ x + h • v) (𝓝 0) (𝓝 (φ x)) := by
    have h : Continuous fun h : ℝ => φ x + h • v := by fun_prop
    simpa using h.tendsto 0
  refine ⟨fun h => ![x, φ.symm (φ x + h • v)], B, fun h => clusterScale (u h) Finset.univ,
    hB.contDiffAt (hV.mem_nhds (hsV h0)), hσ.continuousAt,
    clusterScale_pos_of_ne (Finset.mem_univ _) (Finset.mem_univ _) h0, ?_⟩
  have hUx : ∀ᶠ z in 𝓝 (φ x), φ.symm z ∈ U :=
    (continuousAt_extChartAt_symm x).eventually (by
      rw [extChartAt_to_inv]; exact hU.mem_nhds hx)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_ne_fun
    ((continuous_apply 0).comp hus.continuous) ((continuous_apply 1).comp hus.continuous)).mem_nhds
    h0), nhdsWithin_le_nhds (hpath.eventually (hW.mem_nhds haW)),
    nhdsWithin_le_nhds (hpath.eventually hUx)] with h hh hhs hhW hhU
  have he : ε ∘ ![x, φ.symm (φ x + h • v)] = fun i => g (φ x) + h • u h i := by
    have hgx : g (φ x) = ε x := congrArg ε (extChartAt_to_inv x)
    funext i
    fin_cases i
    · simp [hu, hgx]
    · exact hH1 _ _ _ haW hhW
  refine ⟨?_, fun a => ?_, ?_, ?_⟩
  · refine injective_pair_iff_ne.2 fun h' => hhs (smul_right_injective _ (mem_Ioi.1 hh).ne'
      (add_left_cancel (a := g (φ x)) ?_))
    exact (congrFun he 0).symm.trans ((congrArg ε h').trans (congrFun he 1))
  · fin_cases a
    exacts [hx, hhU]
  · rw [he]
    exact (hBe h hhs fun _ _ => hh).symm
  · rw [he, clusterScale_affine (c := g (φ x)) (M := h) fun _ _ => rfl, abs_of_pos hh]

/-- **No smooth form is the scale of two points times its logarithm** on an open set. -/
theorem exists_apply_ne_scaleLog (hn : n ≠ 0)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {U : Set N} (hU : IsOpen U) (hne : U.Nonempty)
    {κ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin 0]→L[ℝ] ℝ} (hκ : IsSmoothOnCompactification κ) :
    ∃ y : Fin 2 → N, Injective y ∧ (∀ a, y a ∈ U) ∧ (κ y fun _ => 0) ≠
      clusterScale (ε ∘ y) Finset.univ * Real.log (clusterScale (ε ∘ y) Finset.univ) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, B, σ, hB, hσ, hσ0, hy⟩ := exists_meetingPath hn h₁ h₃ hU hx
  obtain ⟨Θ, hΘ, hv⟩ := hκ D ε h₁ h₂ h₃
  by_contra! H
  set G : ℝ → ℝ := fun h => Θ (B h) fun _ => 0 with hG
  have hGs : ContDiffAt ℝ ∞ G 0 := ((ContinuousAlternatingMap.apply ℝ (BlowupSpace D 2) ℝ
    (fun _ : Fin 0 => 0)).contDiff).contDiffAt.comp 0 (hΘ.contDiffAt.comp 0 hB)
  set r : ℝ → ℝ := fun h => h * σ h with hr
  have hGr : G =ᶠ[𝓝[>] 0] fun h => r h * Real.log (r h) := by
    refine hy.mono fun h hh => ?_
    have h1 := H _ hh.1 hh.2.1
    rw [hv _ hh.1, hh.2.2.2] at h1
    refine Eq.trans ?_ h1
    rw [blowupPullback, hh.2.2.1]
    exact congrArg (Θ (B h)) (Subsingleton.elim (α := Fin 0 → BlowupSpace D 2) _ _)
  have hr0 : Tendsto r (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto r (𝓝 0) (𝓝 (0 * σ 0)) := tendsto_id.mul hσ.tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hσ.eventually (lt_mem_nhds hσ0))]
        with h hh hs using mul_pos hh hs
  have hG0 : G 0 = 0 := tendsto_nhds_unique (hGs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((Real.continuous_mul_log.tendsto' 0 0 (by simp)).comp
      (hr0.mono_right nhdsWithin_le_nhds)).congr' hGr.symm)
  have h1 : Tendsto (fun h => h⁻¹ * G h) (𝓝[>] 0) (𝓝 (deriv G 0)) := by
    simpa [hG0] using (hGs.differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero_right
  refine not_tendsto_nhds_of_tendsto_atBot (((hσ.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atBot
    hσ0 (Real.tendsto_log_nhdsGT_zero.comp hr0)).congr' ?_) _ h1
  filter_upwards [hGr, self_mem_nhdsWithin] with h hh hpos
  rw [hh, hr]
  simp only [comp_apply]
  rw [← mul_assoc, inv_mul_cancel_left₀ (mem_Ioi.1 hpos).ne']

variable [T2Space N] [CompactSpace N]

/-- **It is left by integrating points out** of forms smooth on the compactified configurations. -/
theorem isFreeForm_scaleLog (oN : Manifold.Orientation (𝓡 n) N) (hn : n ≠ 0)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) :
    IsFreeForm oN (scaleLog ε) := by
  have h : IsFreeForm oN fun _ : Fin 2 → N =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector n 2) (Fin 0) 1 :=
    .smooth fun _ _ _ _ _ => ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1,
      contDiff_const, fun _ _ _ => rfl⟩
  refine .congr (fun y hy => ContinuousAlternatingMap.ext fun w => ?_)
    (h.ratio_log hn h₁ h₂ h₃ (o := none) (S := Finset.univ) (by simp) (by simp) 1)
  have hs : ratioAt ε none Finset.univ y = clusterScale (ε ∘ y) Finset.univ :=
    (scaleRatio_blowupMap (by simp) (by simp) (h₂.injective.comp hy)).trans (div_one _)
  simp [scaleLog, hs]

/-- **Smooth forms with a field at every point do not give all regular functionals**: two fields on
one part of a closed manifold of positive dimension against the scale of their points times its
logarithm. -/
theorem exists_isFreeForm_notMem_smoothSpan {ι : Type} (oN : Manifold.Orientation (𝓡 n) N)
    (hn : n ≠ 0) {aPart : Set N} (hA : IsClopen aPart) {c : Fin 2 → WordKind ι} {x : N}
    (hx : ∀ a, x ∈ bif (c a).1 then aPart else aPartᶜ) :
    ∃ γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin 0]→L[ℝ] ℝ, IsFreeForm oN γ ∧
      placedValue (aPart := aPart) oN id γ c ∉ smoothSpan oN c := by
  obtain ⟨D, ε, h₁, h₂, h₃⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := N)
  have hγ := isFreeForm_scaleLog oN hn h₁ h₂.isEmbedding h₃
  refine ⟨scaleLog ε, hγ, fun H => ?_⟩
  obtain ⟨κ, κ', hκ, hκ', h⟩ := exists_smooth_of_mem_smoothSpan H 0
  have hU : IsOpen (⋂ a, bif (c a).1 then aPart else aPartᶜ) := isOpen_iInter_of_finite fun a => by
    cases (c a).1
    exacts [hA.compl.isOpen, hA.isOpen]
  obtain ⟨y, hy, hys, hne⟩ :=
    exists_apply_ne_scaleLog hn h₁ h₂.isEmbedding h₃ hU ⟨x, mem_iInter.2 hx⟩ hκ
  suffices he : scaleLog ε y = κ y from hne (he ▸ rfl)
  refine eq_of_forall_placedValue_eq (oN := oN) (c := c) hA hγ.isLogForm.1
    (isLogForm_of_isSmoothOnCompactification hκ) surjective_id (fun q β _ _ =>
      isConfigurationIntegrable_placed id hγ.isLogForm (fun a => (c a).inDegree (q a)) β)
    (fun q β hβ hq => ?_) hy fun a => mem_iInter.1 (hys a) a
  refine Complex.ext ?_ (by rw [placedValue_im, placedValue_im])
  rw [h q β hβ hq, Complex.add_re, Complex.mul_re, placedValue_im]
  simp

end QuantisationTheory.BVBFV

end
