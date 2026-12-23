import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpFromRound
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionUniversal
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionWindow
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.LinkRenormalized

/-!
# The window of the zigzag carries the integral of the hump

On one circle the integral of the limiting rates over levels in the band is the term of the
window, so the window has terms. For a zigzag on the round circle these terms make up the
integral of the curves with the zigzag, as the round circle has the trivial integral; those curves
are joined to the hump.
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType LevelSplit
open UnframedCircleSeries (connectSumAt mk component)

namespace InsertionData

variable {γ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3)} (D : InsertionData γ 0)

/-- For a knot the weighted integrand on levels of the band is that of the window. -/
lemma weightedIntegrand_eq_window {a b : ℝ} {m : ℕ} {t : Fin m → ℝ}
    (ht : t ∈ tuples (levels (D.zigzagCurves 1) ∩ D.band) m) :
    weightedIntegrand (D.zigzagCurves 1) (D.limitRate a b) m t =
      windowIntegrand (D.zigzagCurves 1) (D.limitRate a b) 0 a b m t := by
  classical
  have hs := (D.deformation_zigzagCurves (ε := 1) ⟨one_pos, le_rfl⟩).right.smooth
  have fP : (pairings (D.zigzagCurves 1) t).Finite := finite_pairings hs fun j => (ht.2 j).1
  have fW : (windowPairings (D.zigzagCurves 1) 0 a b t).Finite := fP.subset fun _ hP => hP.1
  rw [weightedIntegrand, windowIntegrand, finsum_mem_eq_finite_toFinset_sum _ fP,
    finsum_mem_eq_finite_toFinset_sum _ fW]
  symm
  refine (Finset.sum_congr rfl fun P _ => ?_).trans
    (Finset.sum_subset (fun P hP => ?_) fun P hP hP' => ?_)
  · rw [show onCircle ∘ P = P from funext fun j =>
      Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) (Prod.ext (Subsingleton.elim _ _) rfl)]
  · rw [Finite.mem_toFinset] at hP ⊢; exact hP.1
  · simp only [Finite.mem_toFinset] at hP hP'
    obtain ⟨j, hj⟩ : ∃ j, ¬((P j).1.2 ∈ Icc a b ∧ (P j).2.2 ∈ Icc a b) := by
      by_contra! hall
      refine hP' ⟨hP, fun j c => ⟨Subsingleton.elim _ _, ?_⟩⟩
      cases c
      exacts [(hall j).1, (hall j).2]
    rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_smul]
    rw [limitRate, if_pos ⟨(show height (D.zigzagCurves 1 (P j).1.1 (P j).1.2) = t j from
      (hP j).2.2.1).symm ▸ (ht.2 j).2, fun h => hj ⟨h.1.2, h.2.2⟩⟩]

variable (hD : ∀ γ₁ γ₂ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3), MorseDeformation γ₁ γ₂ →
  ∀ Z : ∀ m, ChordSpace ℂ Skeleton.circle m, HasIntegral γ₁ Z → HasIntegral γ₂ Z)

include hD in
/-- The window of a zigzag on a knot has terms. -/
theorem exists_isWindowTerm {a b : ℝ} (h : D.IsZigzagWindow a b) :
    ∃ X, D.IsWindowTerm a b X := by
  set L := levels (D.zigzagCurves 1) ∩ D.band
  have hMz := (D.deformation_zigzagCurves (ε := 1) ⟨one_pos, le_rfl⟩).right
  obtain ⟨Z', hZ'⟩ :=
    (D.deformation_zigzagCurves (ε := 1) ⟨one_pos, le_rfl⟩).left.exists_hasIntegral
  have hL : MeasurableSet L :=
    (measurableSet_levels hMz.smooth hMz.periodic).inter measurableSet_Ioo
  have hint : ∀ l (ψ : ChordSpace ℂ Skeleton.circle l →ₗ[ℂ] ℂ), IntegrableOn
      (fun u => ψ (windowIntegrand (D.zigzagCurves 1) (D.limitRate a b) 0 a b l u))
      (tuples L l) := fun l ψ =>
    ((D.hasTerm_limitRate hD h.left h.right (fun s hs => (h.char s hs).1) hZ' l ψ).1.mono_set
      fun t ht => ⟨ht.1, fun j => (ht.2 j).1⟩).congr_fun
        (fun t ht => congrArg ψ (D.weightedIntegrand_eq_window ht)) (measurableSet_tuples hL l)
  let e := fun l => Module.finBasis ℂ (ChordSpace ℂ Skeleton.circle l)
  let W := fun l u => windowIntegrand (D.zigzagCurves 1) (D.limitRate a b) 0 a b l u
  refine ⟨fun l => ∑ q, (prefactor l * ∫ u in tuples L l, (e l).coord q (W l u)) • e l q,
    fun l ψ => ⟨hint l ψ, ?_⟩⟩
  have hexp : ∀ u, ψ (W l u) = ∑ q, ψ (e l q) * (e l).coord q (W l u) := fun u => by
    conv_lhs => rw [← (e l).sum_repr (W l u)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_comm]
  show _ = prefactor l * ∫ u in tuples L l, ψ (W l u)
  simp only [hexp]
  rw [integral_finsetSum _ fun q _ => (hint l ((e l).coord q)).const_mul _, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, map_smul, smul_eq_mul]
  ring

end InsertionData

variable (hD : ∀ γ₁ γ₂ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3), MorseDeformation γ₁ γ₂ →
  ∀ Z : ∀ m, ChordSpace ℂ Skeleton.circle m, HasIntegral γ₁ Z → HasIntegral γ₂ Z)

include hD in
/-- For each sign of the slope there is a zigzag whose window has the terms of the hump. -/
theorem exists_hump_windowTerm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {H : ∀ m, ChordSpace ℂ Skeleton.circle m} (hH : hump.IsKontsevichIntegral H) :
    ∃ (D : InsertionData roundCurves 0) (a b : ℝ),
      D.σ = σ ∧ D.IsZigzagWindow a b ∧ D.IsWindowTerm a b H := by
  obtain ⟨A, B, hA, hAB, hB, hslope⟩ : ∃ A B, 1 / 100 < A ∧ A < B ∧ B < 49 / 100 ∧
      ∀ s ∈ Icc A B, 0 < σ * deriv (height ∘ roundCurves 0) s := by
    have hpi := Real.pi_pos
    rcases hσ with rfl | rfl
    · refine ⟨1 / 12, 1 / 6, by norm_num, by norm_num, by norm_num, fun s hs => ?_⟩
      rw [one_mul, deriv_height_roundCurves]
      exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
        (by positivity)
    · refine ⟨1 / 3, 5 / 12, by norm_num, by norm_num, by norm_num, fun s hs => ?_⟩
      rw [deriv_height_roundCurves, neg_one_mul, ← neg_mul]
      exact mul_pos (neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt
        (by nlinarith [hs.1]) (by nlinarith [hs.2]))) (by positivity)
  have hW := isWindow_round (show (0 : ℝ) < A by linarith) hAB (show B < 1 / 2 by linarith)
  have hne : ∀ s ∈ Icc A B, deriv (height ∘ roundCurves 0) s ≠ 0 := fun s hs h0 => by
    have := hslope s hs
    simp [h0] at this
  obtain ⟨D, k, hk1, hk2⟩ := exists_insertionData isMorseCurves_round hW hne
  have hρ := D.straight.pos.1
  obtain rfl : k = 0 := by
    have h1 : (k : ℝ) < 1 := by linarith [D.mem.2]
    have h2 : (-1 : ℝ) < k := by linarith [D.mem.1]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  simp only [Int.cast_zero, add_zero] at hk1 hk2
  have hsgn : D.σ = σ := by
    have h1 := D.slope D.s₀ (by simp [hρ.le])
    have h2 := hslope D.s₀ ⟨by linarith, by linarith⟩
    rcases hσ with rfl | rfl <;> rcases D.sign with e | e <;> rw [e] at h1 ⊢ <;> nlinarith
  obtain ⟨a, b, h⟩ := D.exists_isZigzagWindow
  obtain ⟨X, hX⟩ := D.exists_isWindowTerm hD h
  refine ⟨D, a, b, hsgn, h, ?_⟩
  -- the curves with the zigzag are joined to the hump
  obtain ⟨hG, hM, hcard⟩ := D.newHeight_in_window
    (isWindow_round (show (0 : ℝ) < 1 / 100 by norm_num)
      (show (1 / 100 : ℝ) < 49 / 100 by norm_num) (by norm_num)) (k := 0)
    (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨G₂, hG₂, hM₂, hcard₂, hdef⟩ := exists_humpHeight
  have hcrit : {s ∈ Icc (1 / 100 : ℝ) (49 / 100) |
      deriv (height ∘ roundCurves 0) s = 0}.ncard = 1 := by
    rw [ncard_eq_one]
    refine ⟨1 / 4, Set.ext fun s => ⟨fun hs => ?_, ?_⟩⟩
    · obtain ⟨hs, h0⟩ := hs
      rw [deriv_height_roundCurves] at h0
      obtain ⟨j, hj⟩ := Real.cos_eq_zero_iff.1
        ((mul_eq_zero.1 h0).resolve_right (by positivity))
      have hsj : s = (2 * (j : ℝ) + 1) / 4 := by field_simp at hj; linarith
      have h1 : (j : ℝ) < 1 := by linarith [hs.2]
      have h2 : (-1 : ℝ) < j := by linarith [hs.1]
      have h1' : j < 1 := by exact_mod_cast h1
      have h2' : -1 < j := by exact_mod_cast h2
      obtain rfl : j = 0 := by omega
      simp [hsj]
    · rintro rfl
      refine ⟨by norm_num, ?_⟩
      rw [deriv_height_roundCurves, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
        Real.cos_pi_div_two, zero_mul]
  have hWb := isWindow_round (show (0 : ℝ) < 1 / 100 by norm_num)
    (show (1 / 100 : ℝ) < 49 / 100 by norm_num) (by norm_num)
  have hpi := Real.pi_pos
  have hends : deriv (height ∘ roundCurves 0) (1 / 100) ≠ 0 ∧
      deriv (height ∘ roundCurves 0) (49 / 100) ≠ 0 := by
    constructor <;> rw [deriv_height_roundCurves] <;> refine mul_ne_zero ?_ (by positivity)
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)).ne
  obtain ⟨γ', d1, d2⟩ := exists_deformations_of_ncard_eq isMorseCurves_round hWb hends.1 hends.2
    hG hM hG₂ hM₂ (by rw [hcard, hcrit, hcard₂])
  have hH' : HasIntegral (replaceHeight roundCurves 0 D.newHeight) H :=
    hD _ _ d1.symm _ (hD _ _ d2.symm _ (hD _ _ hdef.symm _ hH.2))
  -- so the terms of the window are those of the hump
  have he := D.eq_connectSumAt hD h.left h.le h.right h.char
    isKontsevichIntegral_roundKnot.2 hH' hX
  have : H = X := funext fun m => by
    rw [he, UnframedCircleSeries.connectSumAt_circle, mk_trivialSeries, one_mul,
      UnframedCircleSeries.component_mk]
  rwa [this]

end Canon.Kontsevich
