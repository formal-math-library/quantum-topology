import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width

/-!
# A piece from a side and a transversal function

A connected compact side with a function that is transversal to the edge at its zeros there is a
piece once the function is multiplied by a large constant: then the band is transversal.

## Main results

* `Canon.Sutured.exists_piece_of_transverse`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A connected compact side and a function transversal to the edge at its zeros there make a
piece without filled sutures, the suture function being a positive multiple of the function. -/
theorem exists_piece_of_transverse {h s : N → ℝ} (hh : Chartwise.IsCompactSide h)
    (hconn : IsConnected {x | 0 ≤ h x}) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (htr : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x)) :
    ∃ (P : Piece N) (c : ℝ), 0 < c ∧ P.height = h ∧ P.sign = (fun x => c * s x) ∧
      P.filled = ∅ := by
  obtain ⟨W, hW, hzW, hWt⟩ : ∃ W : Set N, IsOpen W ∧ {y | h y = 0 ∧ s y = 0} ⊆ W ∧
      ∀ y ∈ W, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (h z, s z)) y) :=
    ⟨_, isOpen_interior, fun y hy => mem_interior_iff_mem_nhds.2
      (eventually_surjective_mfderiv_prod hh.contMDiff hs (htr y hy.1 hy.2)), interior_subset⟩
  obtain ⟨m, hm, hmle⟩ : ∃ m > (0 : ℝ), ∀ y, h y = 0 → y ∉ W → m ≤ |s y| := by
    rcases ({y | h y = 0} \ W).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun y hy hy' => absurd (h0.le ⟨hy, hy'⟩) (notMem_empty y)⟩
    obtain ⟨z, hz, hmin⟩ := (hh.isCompact_zeros.diff hW).exists_isMinOn hne
      hs.continuous.abs.continuousOn
    exact ⟨_, abs_pos.2 fun h0 => hz.2 (hzW ⟨hz.1, h0⟩), fun y hy hy' => hmin ⟨hy, hy'⟩⟩
  set c := 2 / m
  have hc : 0 < c := by positivity
  refine ⟨{
    height := h
    sign := fun y => c * s y
    filled := ∅
    isCompactSide := hh
    contMDiff_sign := contMDiff_const.mul hs
    transverse := fun y hy hys => ?_
    isConnected := hconn
    filled_subset := empty_subset _
    filled_components := fun y hy => absurd hy (notMem_empty y) }, c, hc, rfl, rfl, rfl⟩
  have hyW : y ∈ W := by
    by_contra hyW
    rw [abs_mul, abs_of_pos hc] at hys
    have h1 := mul_le_mul_of_nonneg_left (hmle y hy hyW) hc.le
    rw [div_mul_cancel₀ _ hm.ne'] at h1
    linarith
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [show (fun z => (h z, c * s z)) = L ∘ fun z => (h z, s z) from funext fun z => by simp [L],
    mfderiv_comp y L.differentiableAt.mdifferentiableAt
      ((hh.contMDiff.prodMk_space hs y).mdifferentiableAt (by simp)), L.mfderiv_eq]
  have hL : Surjective L := fun p => ⟨(p.1, p.2 / c), by simp [L, mul_div_cancel₀ _ hc.ne']⟩
  exact hL.comp (hWt y hyW)

end Canon.Sutured

end
