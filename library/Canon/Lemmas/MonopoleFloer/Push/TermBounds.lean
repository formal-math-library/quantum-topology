/-
Bounds for the terms of points near shrinking hills.
-/
import Canon.Lemmas.MonopoleFloer.Push.TermLimits

/-!
# Bounds for the terms of points near shrinking hills

Let points of the blow-up converge while hills shrink.  Then their terms of order zero for the data
with hills are bounded on the sections of any order but one.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_norm_le_of_isScaleTerm`
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold Filter MonopoleFloer UniformSpace SemilinearFlow FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator (he := he) hn)}

/-- The spinors of points which converge are bounded in every order. -/
private theorem exists_norm_embed_spinor_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {c : BlownUp Y}
    (hc : IsConfiguration e c) {x : ℕ → BlownUp Y} (hx : ∀ᶠ n in atTop, IsConfiguration e (x n))
    (h : TendsToPair e x c) (m : ℕ) :
    ∃ M, ∀ᶠ n in atTop, ∀ f : FrameFields he SpinorPair, ⇑f = extendedSection (0, 0, (x n).spinor) →
      ‖hT.embed m f‖ ≤ M := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨δ, hδ, rfl, hδx, hp, -⟩ := exists_isTendingFamily hu hu0 hT hc hx h
  have h1 := (tendsto_map'_iff.1 (isTendingFamily_spinorField hu hu0 hδ hp m)).norm
  obtain ⟨M, hM⟩ := h1.isBoundedUnder_le
  refine ⟨M, ?_⟩
  filter_upwards [eventually_map.1 hM, hδx] with n h2 h3 f hf
  have h4 : f = spinorField e (hδ (some n)).1.2 := FrameFields.ext' (by rw [hf, ← h3]; rfl)
  rw [h4]
  exact h2

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum.Push

variable {D : SliceDatum} {k : ℝ → ℝ} {C K : ℝ} {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
  (P : D.Push p σ k) {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator (he := D.isLocalFrameOn) hn)} {m : ℕ}

/-- The terms of points off the boundary. -/
private theorem exists_norm_le_of_radius_ne (hk : IsHillProfile k C K) (hm : m ≠ 1)
    {c : BlownUp D.Slice} {c' : ℕ → BlownUp D.Slice} (h : TendsToPair D.frame c' c)
    (hc : IsConfiguration D.frame c)
    (hc' : ∀ᶠ n in atTop, IsConfiguration D.frame (c' n) ∧ (c' n).radius ≠ 0) :
    ∃ M, ∀ᶠ n in atTop, ∀ B, IsScaleTerm hT m (P.datum n).perturbation (c' n) B → ‖B‖ ≤ M := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq (n : ℕ) := isTame_add hu hu0 D.isTame (P.family.isTame (P.small n))
  have hL (n : ℕ) : ∃ L, IsConfiguration D.frame (c' n) →
      IsScaleTerm hT m (D.perturbation + P.family.map (P.small n)) (c' n) L := by
    by_cases h : IsConfiguration D.frame (c' n)
    · exact (exists_isScaleTerm hT hu hu0 (hq n) h hm).imp fun _ h _ => h
    · exact ⟨0, fun h' => absurd h' h⟩
  choose L hL using hL
  obtain ⟨L₀, hL₀⟩ := exists_isScaleTerm hT hu hu0 D.isTame hc hm
  obtain ⟨M₁, hM₁⟩ := (tendsto_of_isScaleTerm_family hu hu0 D.isTame P.family P.tendsto_small hm hc
    hc' h (hc'.mono fun n hn => hL n hn.1) hL₀).norm.bddAbove_range
  obtain ⟨M₂, hM₂⟩ := exists_norm_hillRate_le hk
  obtain ⟨M₃, hM₃⟩ := exists_norm_embed_spinor_le (hT := hT) hu hu0 hc
    (hc'.mono fun n hn => hn.1) h 0
  obtain ⟨M₄, hM₄⟩ := exists_norm_embed_spinor_le (hT := hT) hu hu0 hc
    (hc'.mono fun n hn => hn.1) h m
  let j : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair) := hT.inclusion ^ m
  refine ⟨M₁ + M₂ * (M₃ * ‖j‖) * M₄, ?_⟩
  filter_upwards [hc', hM₃, hM₄] with n h1 h3 h4 B hB
  let f : FrameFields D.isLocalFrameOn SpinorPair := .mk _ _
    (contMDiff_extendedSection (w := (0, 0, (c' n).spinor))
      ⟨contMDiff_const, contMDiff_const, h1.1.1.2⟩)
  obtain ⟨b, hb⟩ := MonopoleFloer.exists_isPointTerm hn hu hu0 (hq n) h1.1
  have h5 := hb.add_hill hu hu0 (hq n) hk (P.isPush.pos n) h1.1 h1.2 (φ := f) rfl rfl
  rw [← hill_add_eq] at h5
  set s := (c' n).radius ^ 2 / P.radius n ^ 2
  have h2 : ‖hillRate k s‖ ≤ M₂ := hM₂ s (by positivity)
  have h6 : ‖L n‖ ≤ M₁ := hM₁ ⟨n, rfl⟩
  replace h3 : ‖(f : Completion (FrameFields D.isLocalFrameOn SpinorPair))‖ ≤ M₃ := h3 f rfl
  replace h4 := h4 f rfl
  have h7 := (norm_nonneg _).trans h2
  have h8 := (norm_nonneg _).trans h3
  have h9 := (norm_nonneg _).trans h4
  have h10 := (norm_nonneg _).trans h6
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine (hT.denseRange_embed m).induction_on x (isClosed_le (by fun_prop) (by fun_prop))
    fun v => ?_
  obtain ⟨Q, -, hQ, -, hv⟩ := hb
  obtain ⟨Q', -, hQ', -, hv'⟩ := h5
  have h11 : Q' v = Q v + (hillRate k s * ⟪f, v⟫) • f := by
    refine Completion.coe_injective _ ?_
    rw [← hQ', lineTerm_apply, hQ, Completion.inner_coe, Completion.coe_add, Completion.coe_smul]
    rfl
  have h12 : ⟪f, v⟫ = ⟪(f : Completion (FrameFields D.isLocalFrameOn SpinorPair)),
      j (hT.embed m v)⟫ := by
    rw [inclusion_pow_embed_self, Completion.inner_coe]
  rw [hB v _ (hv' v).symm, sub_add_cancel, h11, map_add, map_smul,
    ← sub_add_cancel (Q v) (freeOperator hn v), ← hL n h1.1 v _ (hv v).symm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((L n).le_of_opNorm_le h6 _) ?_)
  rw [norm_smul, norm_mul, h12]
  calc ‖hillRate k s‖ * ‖⟪(f : Completion (FrameFields D.isLocalFrameOn SpinorPair)),
        j (hT.embed m v)⟫‖ * ‖hT.embed m f‖ ≤ M₂ * (M₃ * (‖j‖ * ‖hT.embed m v‖)) * M₄ := by
        gcongr
        exact (norm_inner_le_norm _ _).trans (mul_le_mul h3 (j.le_opNorm _) (norm_nonneg _) h8)
    _ = M₂ * (M₃ * ‖j‖) * M₄ * ‖hT.embed m v‖ := by ring

/-- **The terms of points near shrinking hills are bounded** in any order but one. -/
theorem exists_norm_le_of_isScaleTerm (hk : IsHillProfile k C K) (hm : m ≠ 1) {c : BlownUp D.Slice}
    {c' : ℕ → BlownUp D.Slice} (h : TendsToPair D.frame c' c) (hc : IsConfiguration D.frame c)
    (hc' : ∀ᶠ n in atTop, IsConfiguration D.frame (c' n)) :
    ∃ M, ∀ᶠ n in atTop, ∀ B, IsScaleTerm hT m (P.datum n).perturbation (c' n) B → ‖B‖ ≤ M := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hr (n : ℕ) : ∃ r, IsConfiguration D.frame (c' n) →
      IsConfiguration D.frame ⟨(c' n).form, r, (c' n).spinor⟩ ∧ r ≠ 0 ∧
        |r - (c' n).radius| < 1 / (n + 1) ∧ ∀ B B',
          IsScaleTerm hT m (P.datum n).perturbation (c' n) B →
          IsScaleTerm hT m (P.datum n).perturbation ⟨(c' n).form, r, (c' n).spinor⟩ B' →
            ‖B‖ ≤ ‖B'‖ + 1 := by
    by_cases h1 : IsConfiguration D.frame (c' n)
    · obtain ⟨r, hx, hr0, hr⟩ := exists_tendsToPair_radius D.isLocalFrameOn h1
      obtain ⟨B, hB⟩ := exists_isScaleTerm hT hu hu0 (P.isTame n) h1 hm
      choose b hb using fun j => exists_isScaleTerm hT hu hu0 (P.isTame n) (hx j) hm
      have h2 := tendsto_of_isScaleTerm hu hu0 (P.isTame n) h1 (.of_forall hx) hr hm
        (.of_forall hb) hB
      obtain ⟨j, h3, h4⟩ := ((Metric.tendsto_nhds.1 hr.tendsto_radius _
        (Nat.one_div_pos_of_nat (n := n))).and (Metric.tendsto_nhds.1 h2 1 one_pos)).exists
      refine ⟨r j, fun _ => ⟨hx j, hr0 j, h3, fun B₁ B' h5 h6 => ?_⟩⟩
      rw [h5.eq hu hu0 (P.isTame n) hB h1, h6.eq hu hu0 (P.isTame n) (hb j) (hx j)]
      rw [dist_eq_norm, norm_sub_rev] at h4
      exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right h4.le _)
    · exact ⟨0, fun h2 => absurd h2 h1⟩
  choose r hr using hr
  replace hr := hc'.mono hr
  have h1 := (squeeze_zero_norm' (hr.mono fun n hn => hn.2.2.1.le)
    tendsto_one_div_add_atTop_nhds_zero_nat).add h.tendsto_radius
  simp only [sub_add_cancel, zero_add] at h1
  obtain ⟨M, hM⟩ := P.exists_norm_le_of_radius_ne (hT := hT) hk hm
    (c' := fun n => ⟨(c' n).form, r n, (c' n).spinor⟩) ⟨h.tendsto_fieldNorm, h1⟩ hc
      (hr.mono fun n hn => ⟨hn.1, hn.2.1⟩)
  refine ⟨M + 1, ?_⟩
  filter_upwards [hr, hM] with n h2 h3 B hB
  obtain ⟨B', hB'⟩ := exists_isScaleTerm hT hu hu0 (P.isTame n) h2.1 hm
  exact (h2.2.2.2 B B' hB hB').trans (add_le_add_left (h3 B' hB') 1)

end FurtherProofs.MonopoleKnot.SliceDatum.Push
