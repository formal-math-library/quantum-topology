import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.FaceIndex
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Finite

/-!
# The index after a demotion

When fewer sutures are filled, more curves are trivial and more moves are allowed, so the index
only drops, provided that the curves that become trivial crossed at least twice.

## Main results

* `Canon.Sutured.Piece.levelIndex_le_of_filled_subset`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {P P' : Piece N} {z : N → ℝ} {r : ℝ} {c : Set N}

/-- A trivial curve stays trivial when fewer sutures are filled. -/
theorem IsTrivialCurve.of_filled_subset (h : P.IsTrivialCurve c) (hh : P'.height = P.height)
    (hf : P'.filled ⊆ P.filled) : P'.IsTrivialCurve c := by
  obtain ⟨f, hd, hm, hs⟩ := h
  have he : P'.pattern.edge = P.pattern.edge := by simp only [pattern, edge, hh]
  exact ⟨f, hd, fun w hw => ⟨he ▸ (hm hw).1, fun h' => (hm hw).2 (hf h')⟩, hs⟩

/-- A move stays a move when fewer sutures are filled. -/
theorem IsMovedCurve.of_filled_subset {γ : C(Circle, N)} (h : P.IsMovedCurve c γ)
    (hh : P'.height = P.height) (hf : P'.filled ⊆ P.filled) : P'.IsMovedCurve c γ := by
  obtain ⟨H, hi, hc, h1, hH⟩ := h
  have he : P'.pattern.edge = P.pattern.edge := by simp only [pattern, edge, hh]
  refine ⟨H, hi, hc, h1, fun t θ => ⟨he ▸ (hH t θ).1, ⟨fun h' => ?_, fun h' => ?_⟩,
    fun h' => (hH t θ).2.2 (hf h')⟩⟩
  · rwa [← (hH t θ).2.2 ((hH t θ).2.1.1 (hf h'))]
  · rwa [(hH t θ).2.2 (hf h')]

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- A demotion only lowers the index, if each curve that becomes trivial crossed at least twice. -/
theorem levelIndex_le_of_filled_subset (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hl : P.IsRegularLevel z r) (hh : P'.height = P.height) (hs : P'.sign = P.sign)
    (hf : P'.filled ⊆ P.filled)
    (hfin : ∀ c ∈ P.levelCurves z r, (c ∩ P.sutures).Finite)
    (htwo : ∀ c ∈ P.essentialCurves z r, P'.IsTrivialCurve c → 2 ≤ P.minCrossing c) :
    P'.levelIndex z r ≤ P.levelIndex z r := by
  classical
  have hlc : P'.levelCurves z r = P.levelCurves z r := by
    simp only [levelCurves, pattern, Pattern.curves, edge, hh]
  have hlf : P'.pattern.faces (z ⁻¹' {r}) = P.pattern.faces (z ⁻¹' {r}) := by
    simp only [pattern, Pattern.faces, side, hh]
  have hsut : P'.sutures = P.sutures := by simp only [sutures, hh, hs]
  have hE : P'.essentialCurves z r ⊆ P.essentialCurves z r := fun c hc =>
    ⟨hlc.subset hc.1, fun h => hc.2 (IsTrivialCurve.of_filled_subset h hh hf)⟩
  have hEf := hl.finite_essentialCurves hz
  have hKf := hl.finite_keptFaces hz
  have hK : P'.pattern.kept (z ⁻¹' {r}) ⊆ P.pattern.kept (z ⁻¹' {r}) := by
    rintro F ⟨hF, c, hc, hcF⟩
    exact ⟨hlf ▸ hF, c, hE hc, hcF⟩
  have hmin : ∀ c ∈ P.essentialCurves z r, P'.minCrossing c ≤ P.minCrossing c := fun c hc => by
    obtain ⟨γ, hγ, hγc⟩ := hl.exists_circle hz hc.1
    have h₀ := Pattern.isMoved_self hγ hγc fun x hx => (Pattern.subset_of_mem_curves _ hc.1 hx).1
    have hfin₀ : (γ ⁻¹' P.sutures).Finite := Finite.of_finite_image
      (by rw [image_preimage_eq_inter_range, hγc, inter_comm]; exact hfin c hc.1) hγ.injOn
    obtain ⟨δ, hδ, hδf, hδn⟩ := Pattern.exists_isMoved_minCrossing h₀ hfin₀
    rw [show P.minCrossing c = P.pattern.minCrossing c from rfl, ← hδn,
      show P.pattern.sutures = P'.pattern.sutures from hsut.symm]
    exact Pattern.minCrossing_le (IsMovedCurve.of_filled_subset hδ hh hf)
      (show (⇑δ ⁻¹' P'.sutures).Finite from hsut.symm ▸ hδf)
  -- the essential curves that become trivial
  set L : Finset (Set N) := hEf.toFinset \ (hEf.subset hE).toFinset
  have hlost :
    ((P.pattern.kept (z ⁻¹' {r})).ncard : ℤ) ≤ (P'.pattern.kept (z ⁻¹' {r})).ncard + L.card := by
    have hsub : ∀ F ∈ P.pattern.kept (z ⁻¹' {r}) \ P'.pattern.kept (z ⁻¹' {r}),
      ∃ c ∈ (L : Set (Set N)), c ⊆ F := by
      rintro F ⟨⟨hF, c, hc, hcF⟩, hF'⟩
      refine ⟨c, ?_, hcF⟩
      simp only [L, Finset.coe_sdiff, Finite.coe_toFinset]
      exact ⟨hc, fun hc' => hF' ⟨hlf.symm ▸ hF, c, hc', hcF⟩⟩
    choose! g hgL hgF using hsub
    have h1 : (P.pattern.kept (z ⁻¹' {r}) \ P'.pattern.kept (z ⁻¹' {r})).ncard ≤ L.card := by
      rw [← ncard_coe_finset L]
      refine ncard_le_ncard_of_injOn g hgL (fun F hF G hG hFG => ?_) L.finite_toSet
      obtain ⟨γ, -, hγ⟩ :=
        hl.exists_circle hz (hEf.mem_toFinset.1 (Finset.mem_sdiff.1 (hgL F hF)).1).1
      exact Pattern.eq_of_mem_faces _ hF.1.1 hG.1.1 (hgF F hF (hγ ▸ mem_range_self 1))
        (hgF G hG (hFG ▸ hγ ▸ mem_range_self 1))
    have h2 := ncard_sdiff_add_ncard_of_subset hK hKf
    omega
  rw [levelIndex, levelIndex, Pattern.index, Pattern.index, finsum_mem_eq_finite_toFinset_sum _ hEf,
    finsum_mem_eq_finite_toFinset_sum _ (hEf.subset hE),
    ← Finset.sum_sdiff
      ((Finite.toFinset_subset_toFinset (hs := hEf.subset hE) (ht := hEf)).2 hE)]
  have h3 : 4 * (L.card : ℤ) ≤ ∑ c ∈ L, ((P.minCrossing c : ℤ) + 2) := by
    have h4 : ∀ c ∈ L, (4 : ℤ) ≤ (P.minCrossing c : ℤ) + 2 := fun c hc => by
      obtain ⟨h, h'⟩ := Finset.mem_sdiff.1 hc
      have hc₁ := hEf.mem_toFinset.1 h
      have := htwo c hc₁ (not_not.1 fun ht =>
        h' ((hEf.subset hE).mem_toFinset.2 ⟨hlc.superset hc₁.1, ht⟩))
      omega
    simpa [mul_comm] using L.card_nsmul_le_sum _ 4 h4
  have h5 : ∑ c ∈ (hEf.subset hE).toFinset, ((P'.minCrossing c : ℤ) + 2) ≤
      ∑ c ∈ (hEf.subset hE).toFinset, ((P.minCrossing c : ℤ) + 2) :=
    Finset.sum_le_sum fun c hc => by
      have := hmin c (hE ((hEf.subset hE).mem_toFinset.1 hc))
      omega
  have hLdef : hEf.toFinset \ (hEf.subset hE).toFinset = L := rfl
  rw [hLdef]
  linarith

end Canon.Sutured.Piece

end
