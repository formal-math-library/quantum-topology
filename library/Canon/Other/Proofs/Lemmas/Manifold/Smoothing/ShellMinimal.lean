import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelCompression
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ShellBand
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressWeight

/-!
# Shell levels of least weight

A loop of the zeros over the open middle of the shell which bounds a disc there on one side gives
a compressing disc, and compressing lowers the weight of the zeros over the band. So a shell level
of least weight bounds no essential discs over the middle.

## Main results

* `Canon.Smoothing.exists_isShellLevel_minimal`: a shell level with only null such loops.
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff unitInterval

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] {e : E3 → N} {H : N → ℝ}
  (he : IsOpenEmbedding (shellCylinder.domRestrict e))
include he

/-- The zeros over the open middle, from those over the band. -/
theorem bandZeros_eq_of_middle {H' : N → ℝ} {c : OpenPartialHomeomorph
    (EuclideanSpace ℝ (Fin 2) × ℝ) N} {K : Set N}
    (hcW : c.target ⊆ e '' shellMiddle) (hK : K ⊆ c.target) (heq : EqOn H' H Kᶜ)
    (hzero : {y | y ∈ e '' shellMiddle ∧ H' y = 0} =
      compressed {y | y ∈ e '' shellMiddle ∧ H y = 0} c) :
    bandZeros e H' = compressed (bandZeros e H) c := by
  ext y
  by_cases hy : y ∈ c.target
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ c.source, c p = y := ⟨c.symm y, c.map_target hy, c.right_inv hy⟩
    rw [IsCompressionChart.mem_compressed_iff hp, ← IsCompressionChart.mem_compressed_iff
      (S := {y | y ∈ e '' shellMiddle ∧ H y = 0}) hp, ← hzero]
    exact ⟨fun h => ⟨hcW hy, h.1.2⟩, fun h => zeros_middle_subset_bandZeros he h⟩
  · rw [IsCompressionChart.mem_compressed_iff_of_notMem hy]
    have : H' y = H y := heq fun h => hy (hK h)
    simp only [bandZeros, shellZeros, mem_ofPred_eq, this]

variable [ChartedSpace E3 N]

/-- A shell level changed on a compact part of the image of the open middle, keeping its zeros
regular, is a shell level. -/
theorem IsShellLevel.of_eqOn [T2Space N] (h : IsShellLevel e H) {H' : N → ℝ} {K : Set N}
    (hK : IsCompact K) (hKW : K ⊆ e '' shellMiddle) (heq : EqOn H' H Kᶜ)
    (hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H' (e '' shellMiddle))
    (hr : ∀ y ∈ e '' shellMiddle, H' y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H' y ≠ 0) :
    IsShellLevel e H' := by
  obtain ⟨τ, hτ1, hτ2, hslab⟩ := h.slab
  obtain ⟨δ, hδ, hends⟩ := h.ends
  have hKU : ∀ y ∈ K, shellInverse e y ∈ shellCylinder ∧ |shellInverse e y 0| < 2 := fun y hy =>
    ⟨(shellInverse_mem ((mem_image_middle_iff he).1 (hKW hy)).1).1,
      ((mem_image_middle_iff he).1 (hKW hy)).2⟩
  have hic : ContinuousOn (shellInverse e) K :=
    (continuousOn_shellInverse he).mono fun y hy => ((mem_image_middle_iff he).1 (hKW hy)).1
  obtain ⟨b, hb, hbK⟩ := hK.exists_forall_le' (f := fun y => min (2 - |shellInverse e y 0|)
      (min (cylinderRadius (shellInverse e y) - 1) (2 - cylinderRadius (shellInverse e y))))
    ((continuousOn_const.sub ((PiLp.continuous_apply 2 _ 0).abs.comp_continuousOn hic)).inf
      (((continuous_cylinderRadius.comp_continuousOn hic).sub continuousOn_const).inf
        (continuousOn_const.sub (continuous_cylinderRadius.comp_continuousOn hic))))
    (a := 0) fun y hy => lt_min (sub_pos.2 (hKU y hy).2)
      (lt_min (sub_pos.2 (hKU y hy).1.1) (sub_pos.2 (hKU y hy).1.2))
  have hout : ∀ x ∈ shellCylinder, (2 - b < |x 0| ∨ cylinderRadius x < 1 + b ∨
      2 - b < cylinderRadius x) → e x ∉ K := fun x hx hor hxK => by
    have := hbK _ hxK
    rw [shellInverse_apply he hx, le_min_iff, le_min_iff] at this
    rcases hor with h | h | h <;> linarith [this.1, this.2.1, this.2.2]
  refine ⟨fun y hy => ?_, fun y hy h0 => ?_, ⟨max τ (2 - b / 2), hτ1.trans (le_max_left _ _),
    max_lt hτ2 (by linarith), fun x hx hx0 => ?_⟩, min δ (b / 2), lt_min hδ (half_pos hb),
    fun x hx => ⟨fun hr' => ?_, fun hr' => ?_⟩⟩
  · by_cases hyK : y ∈ K
    · exact (hs.contMDiffAt ((isOpen_image_middle he).mem_nhds (hKW hyK))).contMDiffWithinAt
    · exact ((h.smooth.contMDiffAt ((isOpen_range_shell he).mem_nhds hy)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hyK) heq)).contMDiffWithinAt
  · by_cases hyK : y ∈ K
    · exact hr y (hKW hyK) h0
    · have hev : H' =ᶠ[𝓝 y] H :=
        eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hyK) heq
      rw [hev.mfderiv_eq]
      exact h.regular y hy (hev.eq_of_nhds ▸ h0)
  · rw [heq (hout x hx (.inl (by linarith [le_max_right τ (2 - b / 2)])))]
    exact hslab x hx ((le_max_left _ _).trans hx0)
  · rw [heq (hout x hx (.inr (.inl (by linarith [min_le_right δ (b / 2)]))))]
    exact (hends x hx).1 (by linarith [min_le_left δ (b / 2)])
  · rw [heq (hout x hx (.inr (.inr (by linarith [min_le_right δ (b / 2)]))))]
    exact (hends x hx).2 (by linarith [min_le_left δ (b / 2)])

/-- A loop over the open middle that is null in the zeros is null in the zeros over the middle. -/
theorem IsShellLevel.nullhomotopic_middle (h : IsShellLevel e H) {X : Type*} [TopologicalSpace X]
    (R : C(X, {y | y ∈ e '' shellMiddle ∧ H y = 0}))
    (hR : (((⟨inclusion fun _ hy => ⟨image_mono inter_subset_right hy.1, hy.2⟩,
      continuous_inclusion _⟩ : C({y | y ∈ e '' shellMiddle ∧ H y = 0}, shellZeros e H))).comp
        R).Nullhomotopic) : R.Nullhomotopic := by
  obtain ⟨Φ, K, hΦ, hK0, hK1, hKH⟩ := h.exists_squeeze he
  let P : C(shellZeros e H, {y | y ∈ e '' shellMiddle ∧ H y = 0}) :=
    ⟨fun y => ⟨Φ ⟨y, y.2.1⟩, (Φ ⟨y, y.2.1⟩).2, (hΦ _).trans y.2.2⟩,
      (continuous_subtype_val.comp
        (Φ.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
  obtain ⟨y₀, hy⟩ := hR.comp_right P
  refine ⟨y₀, ContinuousMap.Homotopic.trans ?_ hy⟩
  exact ⟨{ toFun := fun q => ⟨K (q.1, ⟨R q.2, (R q.2).2.1⟩), (K _).2, (hKH _).trans (R q.2).2.2⟩
           continuous_toFun := (continuous_subtype_val.comp (K.continuous.comp
             (continuous_fst.prodMk ((continuous_subtype_val.comp
               (R.continuous.comp continuous_snd)).subtype_mk _)))).subtype_mk _
           map_zero_left := fun x => Subtype.ext (by simp [hK0])
           map_one_left := fun x => Subtype.ext (hK1 _) }⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SecondCountableTopology N]

/-- Compressing along a disc over the open middle whose rim is essential there lowers the
weight. -/
theorem IsShellLevel.exists_weight_lt (h : IsShellLevel e H) {F : EuclideanSpace ℝ (Fin 2) → N}
    (hF : ContinuousOn F (closedBall 0 1))
    (hFW : ∀ p ∈ closedBall 0 1, F p ∈ e '' shellMiddle)
    (hside : (∀ p ∈ closedBall 0 1, 0 ≤ H (F p)) ∨ ∀ p ∈ closedBall 0 1, H (F p) ≤ 0)
    (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y | y ∈ e '' shellMiddle ∧ H y = 0}))
    (hR : ∀ z, (R z : N) = F z) (hess : ¬ R.Nullhomotopic) :
    ∃ H', IsShellLevel e H' ∧ surfaceWeight (bandZeros e H') < surfaceWeight (bandZeros e H) := by
  classical
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  have hW := isOpen_image_middle he
  have hHW : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H (e '' shellMiddle) :=
    h.smooth.mono (image_mono inter_subset_right)
  have hreg : ∀ y ∈ e '' shellMiddle, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0 :=
    fun y hy => h.regular y ((mem_image_middle_iff he).1 hy).1
  obtain ⟨c, K, H', δ, hc, hcW, hK, hKc, heq, hH', hreg', hzero, hδc, hδ⟩ :
      ∃ (c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) N) (K : Set N) (H' : N → ℝ)
        (δ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y | y ∈ e '' shellMiddle ∧ H y = 0})),
        IsCompressionChart {y | y ∈ e '' shellMiddle ∧ H y = 0} c ∧ c.target ⊆ e '' shellMiddle ∧
        IsCompact K ∧ K ⊆ c.target ∧ EqOn H' H Kᶜ ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H' (e '' shellMiddle) ∧
        (∀ y ∈ e '' shellMiddle, H' y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H' y ≠ 0) ∧
        {y | y ∈ e '' shellMiddle ∧ H' y = 0} =
          compressed {y | y ∈ e '' shellMiddle ∧ H y = 0} c ∧
        (∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (δ z : N) = c ((z : EuclideanSpace ℝ (Fin 2)), 0)) ∧ ¬ δ.Nullhomotopic := by
    rcases hside with hup | hlow
    · obtain ⟨c, f, H', K, δ, hc, -, hcW, hK, hKc, heq, hH', hreg', hzero, hδc, hδ⟩ :=
        exists_compressed_level hW hHW hreg hF (fun p hp => ⟨hFW p hp, hup p hp⟩) R hR hess
      exact ⟨c, K, H', δ, hc, hcW, hK, hKc, heq, hH', hreg', hzero, hδc, hδ⟩
    -- the lower side is the upper one of the negative
    let φ : {y | y ∈ e '' shellMiddle ∧ H y = 0} ≃ₜ {y | y ∈ e '' shellMiddle ∧ (-H) y = 0} :=
      Homeomorph.setCongr (Set.ext fun y => by simp)
    let φ₁ : C({y | y ∈ e '' shellMiddle ∧ H y = 0}, {y | y ∈ e '' shellMiddle ∧ (-H) y = 0}) := φ
    let φ₂ : C({y | y ∈ e '' shellMiddle ∧ (-H) y = 0}, {y | y ∈ e '' shellMiddle ∧ H y = 0}) :=
      φ.symm
    obtain ⟨c, f, H', K, δ, hc, -, hcW, hK, hKc, heq, hH', hreg', hzero, hδc, hδ⟩ :=
      exists_compressed_level (H := -H) hW (contDiff_neg.contMDiff.comp_contMDiffOn hHW)
        (fun y hy h0 hd => hreg y hy (neg_eq_zero.1 h0) (by
          rw [mfderiv_neg] at hd
          exact neg_eq_zero.1 hd)) hF (fun p hp => ⟨hFW p hp, neg_nonneg.2 (hlow p hp)⟩)
        (φ₁.comp R) (fun z => hR z) fun hn => hess (by
          rw [show R = φ₂.comp (φ₁.comp R) from
            ContinuousMap.ext fun z => (φ.symm_apply_apply (R z)).symm]
          exact hn.comp_right φ₂)
    have hneg : {y | y ∈ e '' shellMiddle ∧ (-H) y = 0} =
        {y | y ∈ e '' shellMiddle ∧ H y = 0} := Set.ext fun y => by simp
    refine ⟨c, K, -H', φ₂.comp δ, hneg ▸ hc, hcW, hK, hKc, fun y hy => ?_,
      contDiff_neg.contMDiff.comp_contMDiffOn hH', fun y hy h0 hd => ?_, ?_, fun z => hδc z,
      fun hn => hδ ?_⟩
    · rw [Pi.neg_apply, heq hy, Pi.neg_apply, neg_neg]
    · refine hreg' y hy (neg_eq_zero.1 h0) ?_
      rw [mfderiv_neg] at hd
      exact neg_eq_zero.1 hd
    · rw [← hneg, ← hzero]
      ext y
      simp
    · rw [show δ = φ₁.comp (φ₂.comp δ) from
        ContinuousMap.ext fun z => (φ.apply_symm_apply (δ z)).symm]
      exact hn.comp_right φ₁
  have hKW := hKc.trans hcW
  have hnew := h.of_eqOn he hK hKW heq hH' hreg'
  have hband := bandZeros_eq_of_middle he hcW hKc heq hzero
  refine ⟨H', hnew, ?_⟩
  have hcb : IsCompressionChart (bandZeros e H) c :=
    ⟨hc.source_eq, hc.target_subset, fun p hp => by
      rw [← hc.mem_iff p hp]
      exact ⟨fun hpb => ⟨hcW (c.map_source hp), hpb.1.2⟩,
        fun hps => zeros_middle_subset_bandZeros he hps⟩⟩
  have hX := hnew.isTopologicalManifoldWithBoundary_bandZeros he
  have hXc := hnew.isCompact_bandZeros he
  rw [hband]
  refine hcb.surfaceWeight_compressed_lt_of_isCompact
    (h.isTopologicalManifoldWithBoundary_bandZeros he) (h.isCompact_bandZeros he)
    (hband ▸ hX) (hband ▸ hXc) (fun y hy => ?_) ?_ fun y hb h1 => ?_
  · have hyt : (y : N) ∈ c.target := by
      rcases hy with hy | hy
      · exact hy ▸ c.map_source (hcb.centre_mem_source (abs_of_pos centreHeight.pos))
      · exact (show (y : N) = _ from hy) ▸ c.map_source (hcb.centre_mem_source
          (by rw [abs_neg, abs_of_pos centreHeight.pos]))
    have key : ∀ (A : Set N), bandZeros e H' = A → ∀ y : A, |shellInverse e y 0| < 2 →
        y ∈ manifoldInterior 2 A := by
      rintro _ rfl y hy2
      exact hnew.mem_manifoldInterior_bandZeros he y hy2
    exact key _ hband y ((mem_image_middle_iff he).1 (hcW hyt)).2
  · -- the rim bounds no disc over the band
    rintro ⟨f, hf, hfS, hrim⟩
    refine hδ (h.nullhomotopic_middle he δ ?_)
    have hzf : ∀ z, (δ z : N) ∈ range f := fun z => by
      obtain ⟨p, -, hp⟩ := hrim.ge ⟨((z : EuclideanSpace ℝ (Fin 2)), 0), ⟨z.2, rfl⟩, (hδc z).symm⟩
      exact ⟨p, hp⟩
    choose r hr using hzf
    let rc : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨r, hf.isInducing.continuous_iff.2 (by
        rw [show f ∘ r = fun z => (δ z : N) from funext hr]
        exact continuous_subtype_val.comp δ.continuous)⟩
    let fc : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, shellZeros e H) :=
      ⟨fun p => ⟨f p, (hfS ⟨p, rfl⟩).1⟩, hf.continuous.subtype_mk _⟩
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    convert ((id_nullhomotopic _).comp_left rc).comp_right fc using 1
    exact ContinuousMap.ext fun z => Subtype.ext (hr z).symm
  · have hX' : IsTopologicalManifoldWithBoundary 2 (compressed (bandZeros e H) c) := hband ▸ hX
    have := hX'.locallyPathConnectedSpace
    have := isCompact_iff_compactSpace.1 (hband ▸ hXc)
    have := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := y)).isCompact
    have := isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := y))
    exact nonempty_homeomorph_sphere_of_homTwoCard_eq_one
      (hX'.of_isOpenEmbedding isOpen_connectedComponent.isOpenEmbedding_subtypeVal) hb h1

variable (hreg : ∀ x ∈ shellCylinder, 1 ≤ |x 0| → x ∈ regularSet e)
include hreg

/-- The image of a shell regular away from the middle has a shell level on whose zeros over the
open middle every loop that bounds a disc there on one side is null. -/
theorem exists_isShellLevel_minimal : ∃ H, IsShellLevel e H ∧
    ∀ (F : EuclideanSpace ℝ (Fin 2) → N)
      (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y | y ∈ e '' shellMiddle ∧ H y = 0})),
      ContinuousOn F (closedBall 0 1) → (∀ p ∈ closedBall 0 1, F p ∈ e '' shellMiddle) →
      (∀ p ∈ closedBall 0 1, 0 ≤ H (F p)) ∨ (∀ p ∈ closedBall 0 1, H (F p) ≤ 0) →
      (∀ z, (R z : N) = F z) → R.Nullhomotopic := by
  classical
  obtain ⟨H₀, hH₀⟩ := exists_isShellLevel he hreg
  obtain ⟨_, ⟨H, h, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    ((fun H => surfaceWeight (bandZeros e H)) '' {H | IsShellLevel e H}) ⟨_, H₀, hH₀, rfl⟩
  refine ⟨H, h, fun F R hF hFW hside hR => by_contra fun hess => ?_⟩
  obtain ⟨H', hH', hlt⟩ := h.exists_weight_lt he hF hFW hside R hR hess
  exact hmin _ ⟨H', hH', rfl⟩ hlt

end Canon.Smoothing
