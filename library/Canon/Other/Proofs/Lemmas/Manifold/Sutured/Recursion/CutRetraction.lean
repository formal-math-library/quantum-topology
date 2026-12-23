import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath

/-!
# A cut retracts onto a cut of greater width

The cuts of the widths between two admissible ones differ by an isotopy, so the cut of the smaller
width retracts onto that of the greater one, and the film there onto the sutures of the latter.

## Main results

* `Canon.Sutured.Piece.IsAdmissibleWidth.exists_cut_retraction`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} {ε δ : ℝ}

/-- The cut of a width retracts onto that of a greater admissible width, the film in it onto the
sutures of that cut. -/
theorem IsAdmissibleWidth.exists_cut_retraction (h : P.IsAdmissibleWidth φ ε) (hφ : P.IsSheet φ)
    (hδ : δ ∈ Ioo 0 ε) :
    ∃ r : N → N, ContinuousOn r {x | 0 ≤ P.cutHeight φ δ x} ∧
      MapsTo r {x | 0 ≤ P.cutHeight φ δ x} {x | 0 ≤ P.cutHeight φ ε x} ∧
      (∀ x, 0 ≤ P.cutHeight φ ε x → r x = x) ∧
      ∀ x ∈ P.sutureFilm φ ε, 0 ≤ P.cutHeight φ δ x →
        P.cutHeight φ ε (r x) = 0 ∧ P.cutSign φ (r x) = 0 := by
  classical
  set w : ℝ → ℝ := fun s => δ + (ε - δ) * s
  have hlt : 0 < ε - δ := sub_pos.2 hδ.2
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ Ioc 0 ε := fun s hs => by
    constructor <;> simp only [w] <;> nlinarith [hs.1, hs.2, hδ.1]
  obtain ⟨e, he, he', -, -, heS⟩ := hφ.isSheetFamily.exists_cutMotion (W := univ) isOpen_univ
    (subset_univ _) (w := w) (contDiff_const.add (contDiff_const.mul contDiff_id))
    fun s hs => h.mono (hw s hs)
  set u : N → ℝ := fun z => cutGauge φ z * P.height z
  have hu : Continuous u := ((Complex.continuous_normSq.comp
    (hφ.contMDiff.continuous.sub continuous_const)).mul P.continuous_height)
  set τ : N → ℝ := fun z => (min ε (u z) - δ) / (ε - δ)
  set r : N → N := fun z => e 1 ((e (τ z)).symm z)
  have hτc : Continuous τ := ((continuous_const.min hu).sub continuous_const).div_const _
  have hrc : Continuous r := he.comp
    (continuous_const.prodMk (he'.comp (hτc.prodMk continuous_id)))
  have hmem : ∀ c z, 0 ≤ P.cutHeight φ c z ↔ c ≤ u z := fun c z => sub_nonneg
  -- below the width a point moves along its motion to the width
  have hlow : ∀ z, δ ≤ u z → u z ≤ ε →
      u (r z) = ε ∧ (P.cutSign φ (r z) = 0 ↔ P.cutSign φ z = 0) := by
    intro z hδz hzε
    have hτ : τ z ∈ Icc (0 : ℝ) 1 := by
      simp only [τ, min_eq_right hzε]
      exact ⟨div_nonneg (sub_nonneg.2 hδz) hlt.le, (div_le_one hlt).2 (by linarith)⟩
    have hwτ : w (τ z) = u z := by
      simp only [τ, w, min_eq_right hzε]
      field_simp
      ring
    set x := (e (τ z)).symm z
    obtain ⟨-, h2, h3⟩ := heS (τ z) hτ x
    rw [show e (τ z) x = z from (e (τ z)).apply_symm_apply z] at h2 h3
    have hx0 := h2.1 (show u z - w (τ z) = 0 by rw [hwτ, sub_self])
    obtain ⟨-, g2, g3⟩ := heS 1 (right_mem_Icc.2 zero_le_one) x
    refine ⟨(sub_eq_zero.1 (g2.2 hx0)).trans (by simp [w]), (g3 hx0).1.trans (h3 hx0).1.symm⟩
  have hfix : ∀ z, u z = ε → r z = z := fun z hz => by
    have hτ : τ z = 1 := by simp [τ, hz, div_self hlt.ne']
    show e 1 ((e (τ z)).symm z) = z
    rw [hτ]
    exact (e 1).apply_symm_apply z
  refine ⟨fun z => if ε ≤ u z then z else r z, ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz hzδ => ?_⟩
  · exact (Continuous.if
      (fun z hz => (hfix z (frontier_le_subset_eq continuous_const hu hz).symm).symm)
      continuous_id hrc).continuousOn
  · simp only [mem_ofPred_eq, hmem] at hz ⊢
    split_ifs with hle
    exacts [hle, (hlow z hz (le_of_not_ge hle)).1.ge]
  · exact if_pos ((hmem ε z).1 hz)
  · obtain ⟨h1, h2⟩ := hlow z ((hmem δ z).1 hzδ) hz.1.2
    simp only
    split_ifs with hle
    · exact ⟨sub_eq_zero.2 (le_antisymm hz.1.2 hle), hz.2⟩
    · exact ⟨sub_eq_zero.2 h1, h2.2 hz.2⟩

end Canon.Sutured.Piece

end
