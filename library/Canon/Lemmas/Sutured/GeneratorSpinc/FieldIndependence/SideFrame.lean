/-
A frame of the lower side of a side flow whose first row is the derivative of the height near the
boundary.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.FrameRotation
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Quotient
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.SideSpinor
import Canon.Lemmas.Sutured.GeneratorSpinc.Trajectory
import Canon.Lemmas.Sutured.Slides.LowerKilled
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerLift

/-!
# Frames adapted to the height

A side flow with a positive frame of its lower side has a continuous family of positive linear
isomorphisms of the tangent spaces near the interior of the lower side to `ℝ × ℂ` which below a
low level, and over the outside of a compact set of the middle level, have the derivative of the
height as first coordinate.  It is the family of coordinates in the frame, rotated by spinors of
the derivative of the height there, extended without zeros.

## Main results

* `Sutured.Slides.IsSideFlow.exists_sideFrame`: the frame.
* `Sutured.BalancedDiagram.exists_sideFrame`: the frame for a side flow of a diagram.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Module Topology PoleDegree EulerVect FloerAnalysis.SpinClass

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 3) M}
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}

/-- Three-space, the model of the tangent spaces. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinates as a continuous linear map of the space. -/
private def coordinatesMap (w : Fin 3 → E3) : E3 →L[ℝ] ℝ × ℂ :=
  LinearMap.toContinuousLinearMap (spaceCoordinates w)

omit [T2Space M] [CompactSpace M] in
/-- The derivative of a function is the inner product of its values on a frame with the
coordinates. -/
theorem mfderiv_apply_eq_coordinates {q : M} {e : Fin 3 → TangentSpace (𝓡∂ 3) q}
    (he : IsPositiveFrame o q e) (u : TangentSpace (𝓡∂ 3) q) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q u) =
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (e 0)) * (frameCoordinates e u).1 +
        (conj (⟨show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (e 1),
          show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (e 2)⟩ : ℂ) * (frameCoordinates e u).2).re := by
  let l : TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q
  show l u = l (e 0) * (frameCoordinates e u).1 +
    (conj (⟨l (e 1), l (e 2)⟩ : ℂ) * (frameCoordinates e u).2).re
  conv_lhs => rw [frameCoordinates_combine he u]
  simp only [map_add, map_smul, smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- A closed set is the zero set of a continuous non-negative function. -/
theorem exists_continuous_zero_iff {X : Type*} [PseudoMetricSpace X] {D : Set X}
    (hD : IsClosed D) : ∃ δ : X → ℝ, Continuous δ ∧ (∀ x, 0 ≤ δ x) ∧ ∀ x, δ x = 0 ↔ x ∈ D := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun x => by simp⟩
  · exact ⟨fun x => Metric.infDist x D, Metric.continuous_infDist_pt _,
      fun x => Metric.infDist_nonneg, fun x => (hD.mem_iff_infDist_zero hne).symm⟩

namespace Slides.IsSideFlow

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S}
  {a : Fin d → M}

/-- **The frame of a side flow.**  A side flow with a positive frame of the lower side and a field
with non-negative normal coordinate at the boundary along which the height increases has a
continuous positive family of isomorphisms to `ℝ × ℂ` whose first coordinate is the derivative of
the height below a low level and over the outside of a compact set of the middle level. -/
theorem exists_sideFrame (H : IsSideFlow ι C a v g Θ) {c : ℝ} (hca : ∀ i, c < g (a i))
    {e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q}
    (he : ∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M))
    (hpos : ∀ q, g q ≤ 0 → IsPositiveFrame o q (e q))
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    (hwb : ∀ q ∈ (𝓡∂ 3).boundary M, g q ≤ 0 →
      frameCoordinates (e q) (w q) ≠ 0 ∧ 0 ≤ (frameCoordinates (e q) (w q)).1)
    (hwg : ∀ q ∈ (𝓡∂ 3).interior M, g q ≤ 0 → q ∉ range a →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (w q)))
    {K₀ : Set S} (hCK : ∀ i, range (C i) ⊆ interior K₀) :
    ∃ U : Set M, IsOpen U ∧ U ⊆ (𝓡∂ 3).interior M ∧
      (∀ q ∈ (𝓡∂ 3).interior M, g q ≤ 0 → q ∈ U) ∧
      ∃ L : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ × ℂ,
        ContinuousOn (fun u : TangentBundle (𝓡∂ 3) M => L u.1 u.2)
          ((fun u : TangentBundle (𝓡∂ 3) M => u.1) ⁻¹' U) ∧
        (∀ q ∈ U, Bijective (L q)) ∧
        (∀ q ∈ U, ∀ f : Fin 3 → TangentSpace (𝓡∂ 3) q, IsPositiveFrame o q f →
          0 < (L q (f 0)).1 * (conj (L q (f 1)).2 * (L q (f 2)).2).im -
            (L q (f 1)).1 * (conj (L q (f 0)).2 * (L q (f 2)).2).im +
            (L q (f 2)).1 * (conj (L q (f 0)).2 * (L q (f 1)).2).im) ∧
        ∀ q ∈ U, (g q ≤ c ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ ι '' K₀) →
          ∀ u : TangentSpace (𝓡∂ 3) q,
            (L q u).1 = (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q u) := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have h := H.flow
  have hgc := h.contMDiff_height.continuous
  have hio : IsOpen ((𝓡∂ 3).interior M) := Brouwer.isOpen_manifoldInterior (𝓡∂ 3)
  have hbi : ∀ {q}, q ∉ (𝓡∂ 3).interior M ↔ q ∈ (𝓡∂ 3).boundary M := fun {q} => by
    rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  obtain ⟨O, hO, hOK⟩ :=
    H.isEmbedding.isInducing.isOpen_iff.1 (isOpen_interior (s := K₀))
  have hCO : ∀ i, ι '' range (C i) ⊆ O := fun i => by
    rw [image_subset_iff, hOK]
    exact hCK i
  set D : Set M := {q | g q ≤ 0 ∧
    (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O)}
  have hout : ∀ p ∈ (𝓡∂ 3).interior M, g p = 0 → p ∉ ι '' K₀ → p ∉ O := by
    intro p hp hp0 hpK hpO
    obtain ⟨z, rfl⟩ := H.range_eq.symm.subset ⟨hp, hp0⟩
    exact hpK ⟨z, interior_subset (hOK.subset hpO), rfl⟩
  -- the field in the frame and its extended spinors
  set n : M → ℝ × ℂ := fun q => frameCoordinates (e q) (w q)
  have hn : ContinuousOn n D :=
    ContinuousOn.comp (f := fun q : M => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
      (continuousOn_frameCoordinates (o := o) (K := {q : M | g q ≤ 0}) he hpos)
      hw.continuousOn fun q hq => hq.1
  have hwD : ∀ q ∈ D, q ∈ (𝓡∂ 3).interior M →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (w q)) := fun q hq hqi =>
    hwg q hqi hq.1 (H.notMem_range_outside hca hq hqi).2
  set A : M → ℝ × ℂ := fun q => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (e q 0),
    ⟨show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (e q 1),
      show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (e q 2)⟩)
  have hn0 : ∀ q ∈ D, n q ≠ 0 := fun q hq e0 => by
    by_cases hqi : q ∈ (𝓡∂ 3).interior M
    · have h1 := hwD q hq hqi
      rw [mfderiv_apply_eq_coordinates (hpos q hq.1) (w q)] at h1
      change 0 < (A q).1 * (n q).1 + (conj (A q).2 * (n q).2).re at h1
      rw [e0] at h1
      simp at h1
    · exact (hwb q (hbi.1 hqi) hq.1).1 e0
  obtain ⟨σ, hσ, hσ0, hσn⟩ := H.exists_extended_spinor hca hO hCO hn hn0
    fun q hq hq0 => (hwb q hq hq0).2
  -- the derivative of the height in the frame
  have hA : Continuous A := by
    have hd : ∀ i, Continuous fun q => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (e q i)) :=
      fun i => ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
        ((h.contMDiff_height.continuous_tangentMap (by simp)).comp (he i))).snd
    exact (hd 0).prodMk (Complex.equivRealProdCLM.symm.continuous.comp ((hd 1).prodMk (hd 2)))
  have hD0 : ∀ q ∈ D, q ∈ (𝓡∂ 3).interior M → project (A q) (σ q) ≠ 0 := fun q hq hqi e0 => by
    have h1 := hwD q hq hqi
    rw [mfderiv_apply_eq_coordinates (hpos q hq.1) (w q)] at h1
    change 0 < (A q).1 * (n q).1 + (conj (A q).2 * (n q).2).re at h1
    have hA0 : A q ≠ 0 := fun ha => by simp [ha] at h1
    obtain ⟨k, hk, hAk⟩ := exists_pos_smul_of_project_eq_zero (neg_ne_zero.2 (hn0 q hq)) hA0
      (by rw [neg_neg]; exact hσn q hq.1 hq.2) (hσ0 q) e0
    rw [hAk] at h1
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul,
      Complex.real_smul, map_mul, map_neg, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im] at h1
    nlinarith [mul_nonneg hk.le (add_nonneg (mul_self_nonneg (n q).1)
      (add_nonneg (mul_self_nonneg (n q).2.re) (mul_self_nonneg (n q).2.im)))]
  -- the weight, zero exactly where the first row is fixed
  obtain ⟨δ₀, hδ₀, hδ₀p, hδ₀D⟩ := exists_continuous_zero_iff (H.isClosed_outside (c := c) hO hCO)
  set δ : M → ℝ := fun q => δ₀ (if g q ≤ 0 then q else Θ (levelTime g Θ 0 q) q)
  set U₀ : Set M := {q | q ∈ (𝓡∂ 3).interior M ∧ (g q < 0 ∨ v q ≠ 0 ∧ ∃ t, g (Θ t q) = 0)}
  have hU₀ : IsOpen U₀ := isOpen_iff_mem_nhds.2 fun q hq => by
    refine Filter.inter_mem (hio.mem_nhds hq.1) ?_
    rcases hq.2 with hq' | ⟨hv, hex⟩
    · filter_upwards [(hgc.tendsto q).eventually (gt_mem_nhds hq')] with p hp using Or.inl hp
    · filter_upwards [h.eventually_field_ne_zero hv, h.eventually_levelTime_mem hv hex one_pos]
        with p hp hp' using Or.inr ⟨hp, hp'.1⟩
  have hδc : ContinuousOn δ U₀ := fun q hq => by
    refine ContinuousAt.continuousWithinAt ?_
    rcases hq.2 with hq' | ⟨hv, hex⟩
    · refine hδ₀.continuousAt.congr ?_
      filter_upwards [(hgc.tendsto q).eventually (gt_mem_nhds hq')] with p hp
      simp [δ, hp.le]
    · have hmin : ContinuousAt (fun p => (min 0 (levelTime g Θ 0 p), p)) q :=
        ((continuous_const.min continuous_id).continuousAt.comp
          (h.continuousAt_levelTime hv hex)).prodMk continuousAt_id
      refine ContinuousAt.congr (f := fun p => δ₀ (Θ (min 0 (levelTime g Θ 0 p)) p))
        (hδ₀.continuousAt.comp (h.continuous_flow.continuousAt.comp
          (f := fun p => (min 0 (levelTime g Θ 0 p), p)) hmin)) ?_
      filter_upwards [h.eventually_field_ne_zero hv, h.eventually_levelTime_mem hv hex one_pos]
        with p hp hp'
      have hp0 : g (Θ (levelTime g Θ 0 p) p) = 0 := IsHeightFlow.apply_levelTime hp'.1
      by_cases hg : g p ≤ 0
      · have hτ : 0 ≤ levelTime g Θ 0 p := by
          by_contra hlt
          have h1 : g (Θ (levelTime g Θ 0 p) p) < g (Θ 0 p) :=
            h.strictMono_height hp (not_le.1 hlt)
          rw [hp0, h.map_zero] at h1
          linarith
        simp [δ, hg, min_eq_left hτ, h.map_zero]
      · have hτ : levelTime g Θ 0 p ≤ 0 := by
          by_contra hlt
          have h1 : g (Θ 0 p) < g (Θ (levelTime g Θ 0 p) p) :=
            h.strictMono_height hp (not_le.1 hlt)
          rw [hp0, h.map_zero] at h1
          exact hg h1.le
        simp [δ, hg, min_eq_right hτ]
  have hδp : ∀ q, 0 ≤ δ q := fun q => hδ₀p _
  have hδD : ∀ q ∈ U₀, (g q ≤ c ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ ι '' K₀) → δ q = 0 := by
    intro q hq hcond
    refine (hδ₀D _).2 ?_
    by_cases hg : g q ≤ 0
    · rw [if_pos hg]
      refine ⟨hg, ?_⟩
      rcases hcond with hc' | ⟨t, ht, htK⟩
      · exact Or.inl hc'
      · exact Or.inr (Or.inr ⟨t, ht, hout _ ((h.mem_interior_iff t q).2 hq.1) ht htK⟩)
    · obtain ⟨hv, hex⟩ := hq.2.resolve_left fun hlt => hg hlt.le
      rw [if_neg hg]
      set p := Θ (levelTime g Θ 0 q) q
      have hp0 : g p = 0 := IsHeightFlow.apply_levelTime hex
      refine ⟨hp0.le, ?_⟩
      rcases hcond with hc' | ⟨t, ht, htK⟩
      · exact Or.inl (hp0.le.trans ((not_le.1 hg).le.trans hc'))
      · refine Or.inr (Or.inr ⟨0, by rwa [h.map_zero], ?_⟩)
        rw [h.map_zero]
        refine hout _ ((h.mem_interior_iff _ q).2 hq.1) hp0 ?_
        rwa [show p = Θ t q from congrArg (Θ · q) (h.levelTime_eq hv ht)]
  -- the spinors and the open set
  set s : M → ℂ × ℂ := fun q => δ q • σ q + project (A q) (σ q)
  have hs : ContinuousOn s U₀ := by
    have hp : Continuous fun p : (ℝ × ℂ) × (ℂ × ℂ) => project p.1 p.2 := by
      have := continuous_len
      unfold project
      fun_prop
    exact (hδc.smul hσ.continuousOn).add (hp.comp (hA.prodMk hσ)).continuousOn
  have hs0 : ∀ q, 0 < δ q → s q ≠ 0 := fun q hq e0 => by
    have h1 : δ q * (Complex.normSq (σ q).1 + Complex.normSq (σ q).2) +
        (conj (σ q).1 * (project (A q) (σ q)).1 + conj (σ q).2 * (project (A q) (σ q)).2).re = 0 := by
      have h2 := congrArg (fun z : ℂ × ℂ => (conj (σ q).1 * z.1 + conj (σ q).2 * z.2).re) e0
      simp only [s, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
        Prod.snd_zero, mul_zero, add_zero, Complex.zero_re] at h2
      rw [← h2]
      simp [Complex.normSq_apply]
      ring
    have h3 : 0 ≤ (conj (σ q).1 * (project (A q) (σ q)).1 +
        conj (σ q).2 * (project (A q) (σ q)).2).re := by
      by_cases hA0 : A q = 0
      · simp [project, hA0, len]
      · nlinarith [two_len_mul_inner_project (A q) (σ q), len_pos hA0,
          Complex.normSq_nonneg (project (A q) (σ q)).1,
          Complex.normSq_nonneg (project (A q) (σ q)).2]
    nlinarith [mul_pos hq (normSq_add_pos (hσ0 q))]
  have hlam : ContinuousOn (fun q => δ q + len (A q)) U₀ :=
    hδc.add (continuous_len.comp hA).continuousOn
  set P : Set M := {q | IsPositiveFrame o q (e q)}
  have hP : IsOpen P := isOpen_iff_mem_nhds.2 fun q hq =>
    eventually_isPositiveFrame (π := id) (v := e) (fun i => (he i).continuousAt) hq
  set U : Set M := (U₀ ∩ s ⁻¹' {0}ᶜ) ∩ (U₀ ∩ (fun q => δ q + len (A q)) ⁻¹' Ioi 0) ∩ P
  set N : M → ℝ := fun q => Complex.normSq (s q).1 + Complex.normSq (s q).2
  let L : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ × ℂ := fun q =>
    (((δ q + len (A q)) / N q) • spinorRotation (conj (s q).1, -(s q).2)).comp
      (coordinatesMap fun i => (show E3 from e q i))
  refine ⟨U, ((hs.isOpen_inter_preimage hU₀ isClosed_singleton.isOpen_compl).inter
    (hlam.isOpen_inter_preimage hU₀ isOpen_Ioi)).inter hP, fun q hq => hq.1.1.1.1,
    fun q hqi hq0 => ?_, L, ?_, fun q hq => ?_, fun q hq f hf => ?_, fun q hq hcond u => ?_⟩
  · -- the interior of the lower side
    have hqU₀ : q ∈ U₀ := ⟨hqi, hq0.lt_or_eq.imp_right fun h0 => ⟨fun hv => by
      obtain ⟨i, rfl⟩ := H.mem_range q hv (abs_lt.1 (h.abs_lt_one q hqi)).1 hq0
      exact (H.height_neg i).ne h0, 0, by rwa [h.map_zero]⟩⟩
    have hmain : s q ≠ 0 ∧ 0 < δ q + len (A q) := by
      rcases (hδp q).lt_or_eq with hd | hd
      · exact ⟨hs0 q hd, add_pos_of_pos_of_nonneg hd (Real.sqrt_nonneg _)⟩
      · have hqD : q ∈ D := by
          have := (hδ₀D _).1 hd.symm
          rwa [if_pos hq0] at this
        have hne := hD0 q hqD hqi
        have hA0 : A q ≠ 0 := fun ha => hne (by simp [project, ha, len, Prod.mk_zero_zero])
        refine ⟨?_, by rw [← hd, zero_add]; exact len_pos hA0⟩
        simpa [s, ← hd] using hne
    exact ⟨⟨⟨hqU₀, hmain.1⟩, hqU₀, hmain.2⟩, hpos q hq0⟩
  · -- continuity on the tangent bundle
    have hπ : ContinuousOn (fun u : TangentBundle (𝓡∂ 3) M => u.1)
        ((fun u : TangentBundle (𝓡∂ 3) M => u.1) ⁻¹' U) :=
      (FiberBundle.continuous_proj E3 (TangentSpace (𝓡∂ 3) (M := M))).continuousOn
    have hsU : ContinuousOn s U := hs.mono fun q hq => hq.1.1.1
    have hN : ContinuousOn N U :=
      (Complex.continuous_normSq.comp_continuousOn hsU.fst).add
        (Complex.continuous_normSq.comp_continuousOn hsU.snd)
    have hR : ContinuousOn
        (fun q => ((δ q + len (A q)) / N q) • spinorRotation (conj (s q).1, -(s q).2)) U :=
      ((hlam.mono fun q hq => hq.1.1.1).div hN fun q hq => (normSq_add_pos hq.1.1.2).ne').smul
        (continuousOn_spinorRotation
          ((Complex.continuous_conj.comp_continuousOn hsU.fst).prodMk hsU.snd.neg))
    exact (hR.comp hπ fun u hu => hu).clm_apply
      ((continuousOn_frameCoordinates (o := o) (K := P) he fun q hq => hq).mono fun u hu => hu.2)
  · have hk : (δ q + len (A q)) / N q ≠ 0 :=
      (div_pos hq.1.2.2 (normSq_add_pos hq.1.1.2)).ne'
    have hi : Injective (L q) := ((smul_right_injective (ℝ × ℂ) hk).comp
      (injective_spinorRotation (conj_neg_ne_zero hq.1.1.2))).comp
        (injective_frameCoordinates hq.2)
    let T : E3 →ₗ[ℝ] ℝ × ℂ := (L q).toLinearMap
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T)
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hi⟩
  · show 0 < tripleVolume (L q (f 0)) (L q (f 1)) (L q (f 2))
    have happ : ∀ x, L q x = ((δ q + len (A q)) / N q) •
        spinorRotation (conj (s q).1, -(s q).2) (frameCoordinates (e q) x) := fun x => rfl
    rw [happ, happ, happ, tripleVolume_smul, tripleVolume_spinorRotation]
    exact mul_pos (pow_pos (div_pos hq.1.2.2 (normSq_add_pos hq.1.1.2)) 3)
      (mul_pos (pow_pos (normSq_add_pos (conj_neg_ne_zero hq.1.1.2)) 3)
        (tripleVolume_frameCoordinates_pos hq.2 hf))
  · have hd := hδD q hq.1.1.1 hcond
    have hsp : IsSpinor (A q) (s q) := by
      simp only [s, hd, zero_smul, zero_add]
      exact isSpinor_project _ _
    have hrot := spinorRotation_north hsp
    have hN : N q ≠ 0 := (normSq_add_pos hq.1.1.2).ne'
    show ((δ q + len (A q)) / N q) *
      (spinorRotation (conj (s q).1, -(s q).2) (frameCoordinates (e q) u)).1 = _
    rw [mfderiv_apply_eq_coordinates hq.2 u, fst_spinorRotation_conj, hd, zero_add]
    have h1 : len (A q) * (spinorRotation (s q) (1, 0)).1 = N q * (A q).1 := congrArg Prod.fst hrot
    have h2 : (len (A q) : ℂ) * (spinorRotation (s q) (1, 0)).2 = (N q : ℂ) * (A q).2 := by
      simpa [N, Complex.real_smul] using congrArg Prod.snd hrot
    have h3 : len (A q) * (conj (spinorRotation (s q) (1, 0)).2 *
        (frameCoordinates (e q) u).2).re =
          N q * (conj (A q).2 * (frameCoordinates (e q) u).2).re := by
      rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← mul_assoc, ← mul_assoc,
        ← Complex.conj_ofReal (len (A q)), ← map_mul, h2, map_mul, Complex.conj_ofReal]
    show _ = (A q).1 * _ + (conj (A q).2 * _).re
    rw [div_mul_eq_mul_div, div_eq_iff hN]
    linear_combination (frameCoordinates (e q) u).1 * h1 + h3

end Slides.IsSideFlow

namespace BalancedDiagram

variable {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- **The frame of a side flow of a diagram.**  If every component of the boundary meets an
annulus, a side flow for the height of a diagram with the lower zeros as zeros has a frame adapted
to the height. -/
theorem exists_sideFrame (hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S} {a : Fin d → M}
    (H : Slides.IsSideFlow ι C a v D.height Θ) (ha : range D.lowerZero ⊆ range a)
    {c : ℝ} (hca : ∀ i, c < D.height (a i)) {K₀ : Set S} (hCK : ∀ i, range (C i) ⊆ interior K₀) :
    ∃ U : Set M, IsOpen U ∧ U ⊆ (𝓡∂ 3).interior M ∧
      (∀ q ∈ (𝓡∂ 3).interior M, D.height q ≤ 0 → q ∈ U) ∧
      ∃ L : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ × ℂ,
        ContinuousOn (fun u : TangentBundle (𝓡∂ 3) M => L u.1 u.2)
          ((fun u : TangentBundle (𝓡∂ 3) M => u.1) ⁻¹' U) ∧
        (∀ q ∈ U, Bijective (L q)) ∧
        (∀ q ∈ U, ∀ f : Fin 3 → TangentSpace (𝓡∂ 3) q, IsPositiveFrame o q f →
          0 < (L q (f 0)).1 * (conj (L q (f 1)).2 * (L q (f 2)).2).im -
            (L q (f 1)).1 * (conj (L q (f 0)).2 * (L q (f 2)).2).im +
            (L q (f 2)).1 * (conj (L q (f 0)).2 * (L q (f 1)).2).im) ∧
        ∀ q ∈ U, (D.height q ≤ c ∨ ∃ t, D.height (Θ t q) = 0 ∧ Θ t q ∉ ι '' K₀) →
          ∀ u : TangentSpace (𝓡∂ 3) q,
            (L q u).1 = (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q u) := by
  obtain ⟨e, he, hpos, hbot⟩ := D.exists_lowerFrame hγ
  refine H.exists_sideFrame hca he hpos D.isGradientLike.1.continuous (fun q hqb hq => ?_)
    (fun q hqi hq hqa => D.height_deriv_pos hqi fun h0 => ?_) hCK
  · obtain ⟨h₀, h₁, h₂⟩ := hbot q hqb hq
    refine ⟨fun h => D.field_ne_zero_of_mem_boundary hqb
      (injective_frameCoordinates (hpos q hq)
        (h.trans (LinearMap.map_zero (frameCoordinates (e q))).symm)), ?_⟩
    refine nonneg_of_mul_nonneg_left ?_ h₀
    rw [frameCoordinates_fst_mul (hpos q hq) h₁ h₂ (D.field q)]
    exact (D.normal_nonpos_of_height_nonneg hqb (D.isGradientLike.2.2.2.2.2.2.2.2 q)).2 hq
  · rcases (D.isGradientLike.2.2.2.1 q).1 h0 with hl | ⟨j, rfl⟩
    · exact hqa (ha hl)
    · exact (D.isGradientLike.2.2.2.2.2.1 j).2.not_ge hq

end BalancedDiagram

end Sutured
