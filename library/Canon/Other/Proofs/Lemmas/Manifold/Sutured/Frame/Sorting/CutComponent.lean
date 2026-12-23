import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.DiscCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SplittingCuts
import Canon.Other.Proofs.Lemmas.Topology.SuperlevelPush

/-!
# The cut off a disc system as a shrunk component of the open piece

At small widths the levels of `|φ - 1|² · height` are regular and transversal to the discs. So
what of the open piece lies off the sheet and the discs is pushed, off them, onto the cut: a
component of the cut off the discs is a component of this open set cut down, and its classes
extend over the compact sets of the latter.

## Main results

* `Canon.Sutured.Piece.IsDiscSystem.eventually_cutComponent`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece.IsDiscSystem

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {ψ φ : N → ℂ}

/-- At small widths a component of the cut off the discs is that of the open piece off the sheet
and the discs, cut down, and its classes extend over compact sets of the latter. -/
theorem eventually_cutComponent (hψ : P.IsDiscSystem ψ) (hφ : P.IsSheet φ)
    (hpos : IsTransversal P ψ φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ {y | 0 ≤ P.cutHeight φ ε y ∧ ψ y ≠ 1},
      let C := connectedComponentIn {y | 0 ≤ P.cutHeight φ ε y ∧ ψ y ≠ 1} x
      let E := connectedComponentIn {y | 0 < P.height y ∧ φ y ≠ 1 ∧ ψ y ≠ 1} x
      C = E ∩ {y | 0 ≤ P.cutHeight φ ε y} ∧
        ∀ c : N → Circle, ContinuousOn c C → ∀ T ⊆ E, IsCompact T →
          ∃ c' : N → Circle, ContinuousOn c' T ∧ EqOn c' c (T ∩ C) := by
  obtain ⟨ε₀, -, hε₀⟩ := hφ.exists_isAdmissibleWidth one_pos
  set w : N → ℝ := fun y => cutGauge φ y * P.height y
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w :=
    (contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff
  have hregular : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ P.side, w x = δ →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w x ≠ 0 := by
    filter_upwards [Ioc_mem_nhdsGT hε₀.1] with δ hδ x _ hxδ h0
    refine (hε₀.2 δ hδ).1.regular x (sub_eq_zero.2 hxδ) ?_
    have hd := ((hw x).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h0] at hd
    exact (hd.sub (hasMFDerivAt_const δ x)).mfderiv.trans (sub_zero _)
  filter_upwards [eventually_levelPush hφ.contMDiff hψ.contMDiff hψ.norm_eq_one
    (hregular.and (hψ.eventually_transverse_cut hφ hpos)), self_mem_nhdsWithin]
    with ε hflow (hε : 0 < ε) x hx
  intro C E
  set S : Set N := {y | ψ y ≠ 1}
  have hpos_iff : ∀ y, 0 < w y ↔ 0 < P.height y ∧ φ y ≠ 1 := fun y => by
    refine ⟨fun h => ⟨pos_of_mul_pos_right h (Complex.normSq_nonneg _), fun h1 => ?_⟩,
      fun h => mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 h.2)) h.1⟩
    simp [w, cutGauge, h1] at h
  have hSu : S ∩ {y | 0 < w y} = {y | 0 < P.height y ∧ φ y ≠ 1 ∧ ψ y ≠ 1} := by
    ext y
    exact ⟨fun ⟨h1, h2⟩ => ⟨((hpos_iff y).1 h2).1, ((hpos_iff y).1 h2).2, h1⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h3, (hpos_iff y).2 ⟨h1, h2⟩⟩⟩
  have hSε : S ∩ {y | ε ≤ w y} = {y | 0 ≤ P.cutHeight φ ε y ∧ ψ y ≠ 1} := by
    ext y
    exact ⟨fun ⟨h1, h2⟩ => ⟨sub_nonneg.2 h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, sub_nonneg.1 h1⟩⟩
  -- the push off the discs onto the cut
  have hpush : ∀ a ∈ Ioc 0 ε, ∃ H : ℝ × N → N, Continuous H ∧ (∀ y, H (0, y) = y) ∧
      (∀ y, ε ≤ w y → ∀ t, H (t, y) = y) ∧
      ∀ y ∈ S, a ≤ w y → ε ≤ w (H (1, y)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, H (t, y) ∈ S ∩ {z | 0 < w z} := fun a ha => by
    obtain ⟨Φ, hΦ, h0, -, hmove⟩ := hflow a ha
    have hfix : ∀ y, ε ≤ w y → ∀ t : ℝ, Φ (t * max 0 (ε - w y)) y = y := fun y hy t => by
      rw [max_eq_left (by linarith), mul_zero, h0]
    refine ⟨fun p => Φ (p.1 * max 0 (ε - w p.2)) p.2, hΦ.comp ((continuous_fst.mul
      (continuous_const.max (continuous_const.sub (hw.continuous.comp continuous_snd)))).prodMk
        continuous_snd), fun y => by simp [h0], hfix, fun y hyS hya => ?_⟩
    rcases le_or_gt ε (w y) with hy | hy
    · refine ⟨?_, fun t _ => ?_⟩
      · show ε ≤ w (Φ (1 * max 0 (ε - w y)) y)
        rw [hfix y hy]
        exact hy
      · show Φ (t * max 0 (ε - w y)) y ∈ _
        rw [hfix y hy]
        exact ⟨hyS, hε.trans_le hy⟩
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
        t * max 0 (ε - w y) ∈ Icc (a - w y) (ε - w y) ∧ 0 ≤ t * max 0 (ε - w y) := fun t ht => by
      rw [max_eq_right (by linarith)]
      exact ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, by nlinarith [ht.1]⟩
    have hm := fun t ht => hmove y ⟨hya, hy.le⟩ _ (hmem t ht).1
    refine ⟨?_, fun t ht => ⟨fun h => hyS ((hm t ht).2.1 h), ?_⟩⟩
    · show ε ≤ w (Φ (1 * max 0 (ε - w y)) y)
      rw [show w (Φ _ y) = _ from (hm 1 (right_mem_Icc.2 zero_le_one)).1,
        max_eq_right (by linarith)]
      linarith
    · show 0 < w (Φ _ y)
      rw [show w (Φ _ y) = _ from (hm t ht).1]
      linarith [ha.1, (hmem t ht).2]
  -- the component of the open piece
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hxS : x ∈ S ∩ {y | ε ≤ w y} := hSε.superset hx
  have hxu : x ∈ S ∩ {y | 0 < w y} := ⟨hxS.1, hε.trans_le hxS.2⟩
  have hopen : IsOpen (S ∩ {y | 0 < w y}) :=
    (isClosed_singleton.preimage hψ.contMDiff.continuous).isOpen_compl.inter
      (isOpen_lt continuous_const hw.continuous)
  have hEeq : E = connectedComponentIn (S ∩ {y | 0 < w y}) x := by rw [hSu]
  have hCeq : C = connectedComponentIn (S ∩ {y | ε ≤ w y}) x := by rw [hSε]
  have hCE : C = E ∩ {y | 0 ≤ P.cutHeight φ ε y} := by
    rw [show {y | 0 ≤ P.cutHeight φ ε y} = {y | ε ≤ w y} from
      Set.ext fun y => (sub_nonneg : 0 ≤ w y - ε ↔ ε ≤ w y), hEeq,
      hCeq]
    refine connectedComponentIn_inter_le_of_push hw.continuous hε (fun a ha => ?_) hxS
      (hopen.connectedComponentIn.isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 hxu))
    obtain ⟨H, hH, -, hfix, hmove⟩ := hpush a ha
    exact ⟨fun y => H (1, y), hH.comp (continuous_const.prodMk continuous_id),
      fun y hy => hfix y hy 1,
      fun y hy hya => ⟨((hmove y hy hya).2 1 (right_mem_Icc.2 zero_le_one)).1, (hmove y hy hya).1⟩⟩
  refine ⟨hCE, fun c hc T hT hTc => ?_⟩
  have hTE : T ⊆ connectedComponentIn (S ∩ {y | 0 < w y}) x := fun y hy => hEeq ▸ hT hy
  obtain ⟨m, hm, hmT⟩ := hTc.exists_forall_le' (a := (0 : ℝ)) hw.continuous.continuousOn
    fun y hy => (connectedComponentIn_subset _ _ (hTE hy)).2
  obtain ⟨H, hH, hH0, hfix, hmove⟩ := hpush (min ε m) ⟨lt_min hε hm, min_le_left _ _⟩
  have hr : MapsTo (fun y => H (1, y)) T C := fun y hy => by
    obtain ⟨h1, hpath⟩ := hmove y (connectedComponentIn_subset _ _ (hTE hy)).1
      ((min_le_right _ _).trans (hmT y hy))
    rw [hCE]
    refine ⟨?_, sub_nonneg.2 h1⟩
    rw [hEeq, connectedComponentIn_eq (hTE hy)]
    exact (isPreconnected_Icc.image (fun t => H (t, y))
      (hH.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
        ⟨0, left_mem_Icc.2 zero_le_one, hH0 y⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hpath t ht)
        (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
  refine ⟨fun y => c (H (1, y)),
    hc.comp (hH.comp (continuous_const.prodMk continuous_id)).continuousOn hr, fun y hy => ?_⟩
  show c (H (1, y)) = c y
  rw [hfix y (connectedComponentIn_subset _ _ (hCeq.subset hy.2)).2]

end Canon.Sutured.Piece.IsDiscSystem

end
