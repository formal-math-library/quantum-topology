/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.CocoreSlide.Turn
import Canon.Lemmas.Skein.Relative.OffCocores
import Canon.Lemmas.Skein.Wall.WallSard
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# General position of a relative framed link against a segment of the disc

Let `D` be a smooth embedding of the plane in a surface `F`.  The *shadow* of a curve of the
thickened surface `F × [0, 1]` is its plane coordinate, where the curve lies over the image of
`D`.  For a parametrised relative framed link no centre line of which passes over the point
`D w`, and points `w ≠ w'` of the open unit disc, there are points `w''` as near to `w'` as we
like such that the shadows of the centre lines cross the segment from `w` to `w''` transversally:
finitely often, never at an end of a rectangle, and with a velocity which is not parallel to the
segment.

The lines through `w` form a pencil, and a point of the plane off `w` lies on the line of the
parameter `μ` when a function of the point which is affine in `μ` vanishes.  So the assertion is
Sard's lemma for a pencil of functions on the line.

## Main results

* `Skein.ae_forall_inner_deriv_ne_zero`: Sard's lemma for the pencil of lines through a point.
* `Skein.Dent.exists_transverse_segment`: the shadows of the centre lines of a relative framed
  link cross a segment of the disc transversally, after moving one end of the segment slightly.
* `Skein.Dent.exists_transverse_segment_of_disjoint`: the case of a link which misses the
  cocores over the two ends of the segment, in a region like the dented thickened surface.
-/

open Set Function MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Skein

/-- **Sard's lemma for the pencil of lines through a point.**  Let `e` and `n` be orthogonal
vectors of the same nonzero length, and let `ζ k` be countably many curves.  For almost every
real number `μ`, wherever a curve `ζ k` is differentiable and passes through a point other than
`w` of the line through `w` with the direction `e + μ n`, its velocity is not orthogonal to the
normal `n - μ e` of that line. -/
theorem ae_forall_inner_deriv_ne_zero {ι V : Type*} [Countable ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ζ : ι → ℝ → V) (w : V) {e n : V} (he : e ≠ 0)
    (hperp : ⟪e, n⟫ = 0) (hnorm : ‖n‖ = ‖e‖) :
    ∀ᵐ μ ∂(volume : Measure ℝ), ∀ k s, DifferentiableAt ℝ (ζ k) s → ∀ τ : ℝ, τ ≠ 0 →
      ζ k s = w + τ • (e + μ • n) → ⟪deriv (ζ k) s, n - μ • e⟫ ≠ 0 := by
  rw [ae_all_iff]
  intro k
  have hee : ⟪e, e⟫ ≠ 0 := fun h => he (inner_self_eq_zero.1 h)
  have hnn : ⟪n, n⟫ = ⟪e, e⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]
  have hne : ⟪n, e⟫ = 0 := by rw [real_inner_comm]; exact hperp
  have hd : ∀ (v : V) (s : ℝ), DifferentiableAt ℝ (ζ k) s →
      HasDerivAt (fun t => ⟪ζ k t - w, v⟫) ⟪deriv (ζ k) s, v⟫ s := by
    intro v s hs
    have h1 := (hs.hasDerivAt.sub_const w).inner ℝ (hasDerivAt_const s v)
    simpa using h1
  have key := KRel.ae_forall_deriv_add_mul_ne_zero (x := fun s => ⟪ζ k s - w, n⟫)
    (f := fun s => -⟪ζ k s - w, e⟫)
    (O := {s | DifferentiableAt ℝ (ζ k) s ∧ ⟪ζ k s - w, e⟫ ≠ 0})
    (fun s hs => (hd n s hs.1).differentiableAt) (fun s hs => (hd e s hs.1).differentiableAt.neg)
    (fun s hs => neg_ne_zero.2 hs.2)
  filter_upwards [key] with μ hμ s hs τ hτ hq
  have h1 : ζ k s - w = τ • (e + μ • n) := by rw [hq, add_sub_cancel_left]
  have hmem : s ∈ {s | DifferentiableAt ℝ (ζ k) s ∧ ⟪ζ k s - w, e⟫ ≠ 0} := by
    refine ⟨hs, ?_⟩
    rw [h1, real_inner_smul_left, inner_add_left, real_inner_smul_left, hne, mul_zero, add_zero]
    exact mul_ne_zero hτ hee
  have hzero : ⟪ζ k s - w, n⟫ + μ * -⟪ζ k s - w, e⟫ = 0 := by
    rw [h1, real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hne, hperp, hnn]
    ring
  have hderiv : deriv (fun t => ⟪ζ k t - w, n⟫ + μ * -⟪ζ k t - w, e⟫) s =
      ⟪deriv (ζ k) s, n - μ • e⟫ := by
    have h2 : HasDerivAt (fun t => ⟪ζ k t - w, n⟫ + μ * -⟪ζ k t - w, e⟫)
        (⟪deriv (ζ k) s, n⟫ + μ * -⟪deriv (ζ k) s, e⟫) s :=
      (hd n s hs).add (((hd e s hs).neg).const_mul μ)
    rw [h2.deriv, inner_sub_right, real_inner_smul_right]
    ring
  have := hμ s hmem hzero
  rwa [hderiv] at this

namespace Dent

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F}

/-- **General position against a segment.**  Let `D` be a smooth embedding of the plane in a
surface `F`, and let `w ≠ w'` be points of the open unit disc.  Suppose that no centre line of a
parametrised relative framed link of a region of `F × [0, 1]` passes over `D w`, and that the
ends of the centre lines of its rectangles do not lie over the open unit disc.  Then there are
points `w''` of the open unit disc, as near to `w'` as we like, such that the centre lines pass
over the segment from `w` to `w''` for finitely many parameters only, none of them an end of a
rectangle, and there the velocity of the plane coordinate is not a multiple of `w'' - w`. -/
theorem exists_transverse_segment [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {N : Set (F × unitInterval)} {k n m : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) N ξ b a) {w w' : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw' : w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hne : w ≠ w')
    (hbw : ∀ i s, (b i (s, 0)).1 ≠ D w) (haw : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ≠ D w)
    (hends : ∀ j, (a j (0, 0)).1 ∉ D '' Metric.ball 0 1 ∧ (a j (1, 0)).1 ∉ D '' Metric.ball 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w'' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, dist w'' w' < ε ∧ w'' ≠ w ∧
      (∀ i, {s | s ∈ Icc (0 : ℝ) 1 ∧ (b i (s, 0)).1 ∈ D '' segment ℝ w w''}.Finite) ∧
      (∀ j, {s | s ∈ Icc (0 : ℝ) 1 ∧ (a j (s, 0)).1 ∈ D '' segment ℝ w w''}.Finite) ∧
      (∀ i s, (b i (s, 0)).1 ∈ D '' segment ℝ w w'' →
        ∀ c : ℝ, deriv (fun s => invFun D (b i (s, 0)).1) s ≠ c • (w'' - w)) ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ∈ D '' segment ℝ w w'' →
        s ∈ Ioo (0 : ℝ) 1 ∧
          ∀ c : ℝ, deriv (fun s => invFun D (a j (s, 0)).1) s ≠ c • (w'' - w) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hDc : Continuous D := hD.isImmersion.contMDiff.continuous
  set e : EuclideanSpace ℝ (Fin 2) := w' - w with he
  have he0 : e ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  obtain ⟨n₀, hperp, hnorm⟩ : ∃ n₀ : EuclideanSpace ℝ (Fin 2), ⟪e, n₀⟫ = 0 ∧ ‖n₀‖ = ‖e‖ :=
    ⟨turn e, inner_turn e, norm_turn e⟩
  have hee : ⟪e, e⟫ ≠ 0 := fun h0 => he0 (inner_self_eq_zero.1 h0)
  have hnn : ⟪n₀, n₀⟫ = ⟪e, e⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]
  have hne' : ⟪n₀, e⟫ = 0 := by rw [real_inner_comm]; exact hperp
  -- the shadows of the centre lines, and a generic line of the pencil through `w`
  set ζ : Fin n ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin 2) := fun κ s =>
    Sum.elim (fun i => invFun D (b i (s, 0)).1) (fun j => invFun D (a j (s, 0)).1) κ with hζ
  have hae := ae_forall_inner_deriv_ne_zero ζ w he0 hperp hnorm
  have hw'1 : ‖w'‖ < 1 := mem_ball_zero_iff.1 hw'
  set δ : ℝ := min ε (1 - ‖w'‖) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith)
  have hU : IsOpen {μ : ℝ | ‖μ • n₀‖ < δ} :=
    isOpen_lt (continuous_norm.comp (continuous_id.smul continuous_const)) continuous_const
  obtain ⟨μ, hμ, hμU⟩ := (Measure.dense_of_ae hae).exists_mem_open hU ⟨0, by simpa using hδ0⟩
  have hμδ : ‖μ • n₀‖ < δ := hμU
  set w'' : EuclideanSpace ℝ (Fin 2) := w' + μ • n₀ with hw''
  set d : EuclideanSpace ℝ (Fin 2) := e + μ • n₀ with hd
  set ν : EuclideanSpace ℝ (Fin 2) := n₀ - μ • e with hν
  have hdw : w'' - w = d := by rw [hw'', hd, he]; abel
  have hdν : ⟪d, ν⟫ = 0 := by
    rw [hd, hν, inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hperp, hne', hnn]
    ring
  have hw''ball : w'' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, hw'']
    have := norm_add_le w' (μ • n₀)
    have := min_le_right ε (1 - ‖w'‖)
    linarith
  have hseg : segment ℝ w w'' ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (convex_ball 0 1).segment_subset hw hw''ball
  have hclosed : IsClosed (D '' segment ℝ w w'') := by
    rw [segment_eq_image']
    exact ((isCompact_Icc.image (continuous_const.add
      (continuous_id.smul continuous_const))).image hDc).isClosed
  -- a point over the segment
  have hcross : ∀ x : F, x ∈ D '' segment ℝ w w'' → x ∈ range D ∧
      ⟪invFun D x - w, ν⟫ = 0 ∧ (x ≠ D w → ∃ τ : ℝ, τ ≠ 0 ∧ invFun D x = w + τ • d) := by
    rintro x ⟨q, hq, rfl⟩
    rw [segment_eq_image'] at hq
    obtain ⟨τ, -, rfl⟩ := hq
    simp only [hdw]
    refine ⟨mem_range_self _, ?_, fun hx => ⟨τ, ?_, ?_⟩⟩
    · rw [leftInverse_invFun hinj, add_sub_cancel_left, real_inner_smul_left, hdν, mul_zero]
    · rintro rfl
      exact hx (by rw [zero_smul, add_zero])
    · rw [leftInverse_invFun hinj]
  -- a crossing at which the velocity is not orthogonal to the normal is isolated
  have hiso : ∀ (γ : ℝ → F × unitInterval) (s₀ : ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) (J.prod (𝓡∂ 1)) ∞ γ s₀ → (γ s₀).1 ∈ D '' segment ℝ w w'' →
      ⟪deriv (fun s => invFun D (γ s).1) s₀, ν⟫ ≠ 0 →
      ∀ᶠ s in 𝓝[≠] s₀, (γ s).1 ∉ D '' segment ℝ w w'' := by
    intro γ s₀ hγ hs₀ hder
    have hdiff : DifferentiableAt ℝ (fun s => invFun D (γ s).1) s₀ :=
      (contDiffAt_invFun_fst hJ hD hγ (hcross _ hs₀).1).differentiableAt (by simp)
    have h1 : HasDerivAt (fun s => ⟪invFun D (γ s).1 - w, ν⟫)
        ⟪deriv (fun s => invFun D (γ s).1) s₀, ν⟫ s₀ := by
      have h2 := (hdiff.hasDerivAt.sub_const w).inner ℝ (hasDerivAt_const s₀ ν)
      simpa using h2
    filter_upwards [h1.eventually_ne (c := 0) hder] with s hs hmem
    exact hs (hcross _ hmem).2.1
  -- transversality at the crossings of the closed bands and of the rectangles
  have hband : ∀ i s, (b i (s, 0)).1 ∈ D '' segment ℝ w w'' →
      ⟪deriv (fun s => invFun D (b i (s, 0)).1) s, ν⟫ ≠ 0 := by
    intro i s hs
    obtain ⟨hr, -, hτ⟩ := hcross _ hs
    obtain ⟨τ, hτ0, hτ⟩ := hτ (hbw i s)
    exact hμ (Sum.inl i) s ((contDiffAt_invFun_fst hJ hD (h.contMDiff_bandCore i s)
      hr).differentiableAt (by simp)) τ hτ0 hτ
  have hIoo : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ∈ D '' segment ℝ w w'' →
      s ∈ Ioo (0 : ℝ) 1 := by
    intro j s hs hmem
    have hball : (a j (s, 0)).1 ∈ D '' Metric.ball 0 1 := image_mono hseg hmem
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      exact (hends j).1 hball
    · rintro rfl
      exact (hends j).2 hball
  have harc : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ∈ D '' segment ℝ w w'' →
      ⟪deriv (fun s => invFun D (a j (s, 0)).1) s, ν⟫ ≠ 0 := by
    intro j s hs hmem
    obtain ⟨hr, -, hτ⟩ := hcross _ hmem
    obtain ⟨τ, hτ0, hτ⟩ := hτ (haw j s hs)
    exact hμ (Sum.inr j) s ((contDiffAt_invFun_fst hJ hD
      (h.contMDiffAt_arcCore j (hIoo j s hs hmem)) hr).differentiableAt (by simp)) τ hτ0 hτ
  have hpar : ∀ (v : EuclideanSpace ℝ (Fin 2)), ⟪v, ν⟫ ≠ 0 → ∀ c : ℝ, v ≠ c • (w'' - w) := by
    rintro v hv c rfl
    rw [hdw, real_inner_smul_left, hdν, mul_zero] at hv
    exact hv rfl
  refine ⟨w'', hw''ball, ?_, ?_, fun i => ?_, fun j => ?_,
    fun i s hs => hpar _ (hband i s hs),
    fun j s hs hmem => ⟨hIoo j s hs hmem, hpar _ (harc j s hs hmem)⟩⟩
  · rw [dist_eq_norm, hw'', add_sub_cancel_left]
    exact hμδ.trans_le (min_le_left _ _)
  · intro h0
    have h1 : d = 0 := by rw [← hdw, h0, sub_self]
    have h2 : ⟪d, e⟫ = ⟪e, e⟫ := by
      rw [hd, inner_add_left, real_inner_smul_left, hne', mul_zero, add_zero]
    rw [h1, inner_zero_left] at h2
    exact hee h2.symm
  · have hcomp : IsCompact {s | s ∈ Icc (0 : ℝ) 1 ∧ (b i (s, 0)).1 ∈ D '' segment ℝ w w''} :=
      isCompact_Icc.inter_right (hclosed.preimage
        (continuous_fst.comp (h.contMDiff_bandCore i).continuous))
    refine hcomp.finite (isDiscrete_iff_nhdsNE.2 fun s₀ hs₀ => Filter.inf_principal_eq_bot.2 ?_)
    filter_upwards [hiso _ s₀ (h.contMDiff_bandCore i s₀) hs₀.2 (hband i s₀ hs₀.2)] with s hs hmem
    exact hs hmem.2
  · have hcomp : IsCompact {s | s ∈ Icc (0 : ℝ) 1 ∧ (a j (s, 0)).1 ∈ D '' segment ℝ w w''} := by
      have h1 : ContinuousOn (fun s : ℝ => (a j (s, 0)).1) (Icc (0 : ℝ) 1) :=
        continuous_fst.comp_continuousOn (h.continuousOn_arcCore j)
      exact isCompact_Icc.of_isClosed_subset
        (h1.preimage_isClosed_of_isClosed isClosed_Icc hclosed) fun s hs => hs.1
    refine hcomp.finite (isDiscrete_iff_nhdsNE.2 fun s₀ hs₀ => Filter.inf_principal_eq_bot.2 ?_)
    filter_upwards [hiso _ s₀ (h.contMDiffAt_arcCore j (hIoo j s₀ hs₀.1 hs₀.2)) hs₀.2
      (harc j s₀ hs₀.1 hs₀.2)] with s hs hmem
    exact hs hmem.2

/-- The points `q` of the plane such that a compact subset of the thickened surface misses the
cocore over `D q` form an open set. -/
theorem isOpen_setOf_disjoint_cocore [T2Space F] (hD : Continuous D)
    {L : Set (F × unitInterval)} (hL : IsCompact L) :
    IsOpen {q : EuclideanSpace ℝ (Fin 2) | Disjoint L (cocore D q)} := by
  have hK : IsCompact (Prod.fst '' (L ∩ {x : F × unitInterval | 3 / 4 ≤ (x.2 : ℝ)})) :=
    (hL.inter_right (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))).image continuous_fst
  have heq : {q : EuclideanSpace ℝ (Fin 2) | Disjoint L (cocore D q)} =
      (D ⁻¹' (Prod.fst '' (L ∩ {x : F × unitInterval | 3 / 4 ≤ (x.2 : ℝ)})))ᶜ := by
    ext q
    simp only [cocore, mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_image, mem_inter_iff,
      Set.disjoint_left]
    constructor
    · rintro hq ⟨x, ⟨hxL, hx⟩, hxq⟩
      exact hq hxL ⟨hxq, hx⟩
    · intro hq x hxL hx
      exact hq ⟨x, ⟨hxL, hx.2⟩, hx.1⟩
  rw [heq]
  exact (hK.isClosed.preimage hD).isOpen_compl

/-- **General position between two cocores.**  Let `D` be a smooth embedding of the plane in a
surface `F`, and let `N` be a region of the dented thickened surface with framed points below
the height `3/4`.  Let a parametrised relative framed link of `N` miss the cocores
`{D w} × [3/4, 1]` and `{D w'} × [3/4, 1]` over two points `w ≠ w'` of the open unit disc.
Then there is a point `w''` of the open unit disc such that the link misses the cocore over
every point of the segment from `w''` to `w'`, and its centre lines pass over the segment from
`w` to `w''` for finitely many parameters only, none of them an end of a rectangle, and there
the velocity of the plane coordinate is not a multiple of `w'' - w`. -/
theorem exists_transverse_segment_of_disjoint [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {N : Set (F × unitInterval)} (hN : N ⊆ dented D) {k n m : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4)
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) N ξ b a) {w w' : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw' : w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hne : w ≠ w')
    (hdw : Disjoint (bandSet b ∪ arcSet a) (cocore D w))
    (hdw' : Disjoint (bandSet b ∪ arcSet a) (cocore D w')) :
    ∃ w'' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, w'' ≠ w ∧
      (∀ q ∈ segment ℝ w'' w', Disjoint (bandSet b ∪ arcSet a) (cocore D q)) ∧
      (∀ i, {s | s ∈ Icc (0 : ℝ) 1 ∧ (b i (s, 0)).1 ∈ D '' segment ℝ w w''}.Finite) ∧
      (∀ j, {s | s ∈ Icc (0 : ℝ) 1 ∧ (a j (s, 0)).1 ∈ D '' segment ℝ w w''}.Finite) ∧
      (∀ i s, (b i (s, 0)).1 ∈ D '' segment ℝ w w'' →
        ∀ c : ℝ, deriv (fun s => invFun D (b i (s, 0)).1) s ≠ c • (w'' - w)) ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ∈ D '' segment ℝ w w'' →
        s ∈ Ioo (0 : ℝ) 1 ∧
          ∀ c : ℝ, deriv (fun s => invFun D (a j (s, 0)).1) s ≠ c • (w'' - w) := by
  have hDc : Continuous D := hD.isImmersion.contMDiff.continuous
  have hsub : bandSet b ∪ arcSet a ⊆ N := h.subset
  replace hN : ∀ x ∈ N, x.1 ∈ D '' Metric.ball 0 1 → 3 / 4 ≤ (x.2 : ℝ) := fun x hx hb =>
    (mem_dent_iff.1 (hN hx)).resolve_left (not_not.2 hb)
  have hbw : ∀ i s, (b i (s, 0)).1 ≠ D w := by
    intro i s heq
    have hx : b i (s, 0) ∈ bandSet b ∪ arcSet a := Or.inl ⟨i, s, 0, by simp, rfl⟩
    exact Set.disjoint_left.1 hdw hx
      ⟨heq, hN _ (hsub hx) (by rw [heq]; exact mem_image_of_mem D hw)⟩
  have haw : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ≠ D w := by
    intro j s hs heq
    have hx : a j (s, 0) ∈ bandSet b ∪ arcSet a := Or.inr ⟨j, s, 0, hs.1, hs.2, by simp, rfl⟩
    exact Set.disjoint_left.1 hdw hx
      ⟨heq, hN _ (hsub hx) (by rw [heq]; exact mem_image_of_mem D hw)⟩
  have hends : ∀ j, (a j (0, 0)).1 ∉ D '' Metric.ball 0 1 ∧
      (a j (1, 0)).1 ∉ D '' Metric.ball 0 1 := by
    intro j
    obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
    have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hx0 : a j (0, 0) ∈ bandSet b ∪ arcSet a :=
      Or.inr ⟨j, 0, 0, le_rfl, zero_le_one, by simp, rfl⟩
    have hx1 : a j (1, 0) ∈ bandSet b ∪ arcSet a :=
      Or.inr ⟨j, 1, 0, zero_le_one, le_rfl, by simp, rfl⟩
    constructor
    · intro hmem
      have h1 := hN _ (hsub hx0) hmem
      rw [(hi 0 h00).1] at h1
      exact absurd h1 (not_le.2 (hc i (-0) (by simp)))
    · intro hmem
      have h1 := hN _ (hsub hx1) hmem
      rw [(hi 0 h00).2] at h1
      exact absurd h1 (not_le.2 (hc i' 0 h00))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (isOpen_setOf_disjoint_cocore hDc h.isCompact_union) w' hdw'
  obtain ⟨w'', hw''b, hdist, hne'', hfb, hfa, htb, hta⟩ :=
    exists_transverse_segment hJ hD h hw hw' hne hbw haw hends hr
  exact ⟨w'', hw''b, hne'', fun q hq => hball ((convex_ball w' r).segment_subset
    (Metric.mem_ball.2 hdist) (Metric.mem_ball_self hr) hq), hfb, hfa, htb, hta⟩

end Dent

end Skein
