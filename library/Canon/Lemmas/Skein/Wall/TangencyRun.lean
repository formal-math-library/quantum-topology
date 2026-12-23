/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.HeightOpen
import Canon.Lemmas.Skein.Wall.HeightSwitch
import Canon.Lemmas.Skein.Wall.LocalFamilyTime
import Canon.Lemmas.Skein.Wall.TangencyWallPoints
import Canon.Lemmas.Skein.Wall.WallOpen

/-!
# The run of a family through a tangency with the wall

A family of germs of tangles which moves only over the unit disc of a wall chart, and whose cores
have a tangency point with the wall at the time `u₀`, is shifted vertically in the chart so that
the wall points have distinct heights at the time `u₀`.  The shifted family, run through over a
small interval around `u₀`, is then a wall step with one tangency.

## Main results

* `Skein.KRel.IsWallTangencyPoint.exists_isShiftDisp_isWallStep`: the vertical shift and the
  wall steps over the small intervals around the time of the tangency.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- A point off a finite set of real numbers has a neighbourhood which contains no other point
of the set. -/
theorem exists_pos_forall_mem_finset_le_abs_sub (T : Finset ℝ) (u₀ : ℝ) :
    ∃ δ > 0, ∀ u ∈ T, u ≠ u₀ → δ ≤ |u - u₀| := by
  have hcl : IsClosed ((T.erase u₀ : Finset ℝ) : Set ℝ) := (T.erase u₀).finite_toSet.isClosed
  have hmem : u₀ ∈ ((T.erase u₀ : Finset ℝ) : Set ℝ)ᶜ := by
    simp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl u₀ hmem
  refine ⟨δ, hδ, fun u hu hne => ?_⟩
  by_contra hlt
  have hub : u ∈ Metric.ball u₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact not_le.1 hlt
  exact hball hub (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hu⟩))

/-- **The run through a tangency.**  At a tangency point of a family local in a wall chart there
is a vertical shift for which the family, run through over every small interval around the time
of the tangency, is a wall step with one tangency, with distinct heights on the wall at the two
ends. -/
theorem IsWallTangencyPoint.exists_isShiftDisp_isWallStep [T2Space S]
    (hE : Module.finrank ℝ E = 2) (hW : IsWallCurve I W) (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (hloc : IsLocalTangleFamily e C A)
    (h0 : HasDistinctWallHeights W (C 0) (A 0)) {u₀ : ℝ} {k : Fin n ⊕ Fin m} {s₀ : ℝ}
    (h : IsWallTangencyPoint o W e C A u₀ k s₀) (T : Finset ℝ)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ T → IsCoreTransverse o W (C u) (A u)) :
    ∃ D, IsShiftDisp D ∧ ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      0 ≤ u₀ - δ ∧ u₀ + δ ≤ 1 ∧ (∀ u ∈ Icc (u₀ - δ) (u₀ + δ), u ∈ T → u = u₀) ∧
      HasDistinctWallHeights W (fun i q => vertShift ψ D (C (u₀ - δ) i q))
        (fun j q => vertShift ψ D (A (u₀ - δ) j q)) ∧
      HasDistinctWallHeights W (fun i q => vertShift ψ D (C (u₀ + δ) i q))
        (fun j q => vertShift ψ D (A (u₀ + δ) j q)) ∧
      IsWallStep o W X (fun u i q => vertShift ψ D (C (u₀ - δ + u * (2 * δ)) i q))
        (fun u j q => vertShift ψ D (A (u₀ - δ + u * (2 * δ)) j q)) := by
  have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h.mem
  have hg := hG.isTangleGerm hu₀
  -- the shift: distinct heights at the time of the tangency
  obtain ⟨D, hD, hdist, hconst⟩ := exists_isShiftDisp_hasDistinctWallHeights hψ hg
    (h.finite_wallParams hE hW hψ hG)
    (fun _ _ _ hs _ hs' hw hw' hsrc hsrc' hcomp hh =>
      hloc.sameParam_of_notMem_source hψ h0 hu₀ hs hs' hw hw' hsrc hsrc' hcomp hh)
  -- the shifted family has the tangency point
  obtain ⟨c₀, hc₀⟩ := hconst k s₀ (interior_subset h.mem_dom)
    ((hψ.mem_wall_iff _ h.mem_source).2 h.wall) h.mem_source
  have hG' : IsTangleGermFamily I X (fun u i q => vertShift ψ D (C u i q))
      fun u j q => vertShift ψ D (A u j q) := hG.comp_vertShift hψ hD
  have h' : IsWallTangencyPoint o W e (fun u i q => vertShift ψ D (C u i q))
      (fun u j q => vertShift ψ D (A u j q)) u₀ k s₀ := h.comp_vertShift hψ hG hc₀
  have hg' := hG'.isTangleGerm hu₀
  -- distinct heights at the times near the tangency
  obtain ⟨δ₁, hδ₁, hopen⟩ := exists_pos_forall_hasDistinctWallHeights hE o hW hG' hu₀ hdist
    (fun e' ψ' hψ' k' s hs hsrc hw hd => by
      have hsp := h'.unique e' ψ' hψ' k' s hs hsrc hw hd
      rw [← hsp.deriv_comp_core_eq hg' fun x : S × ℝ => x.2]
      exact h'.slope)
  -- no other time of `T` near the tangency
  obtain ⟨δ₂, hδ₂, hT⟩ := exists_pos_forall_mem_finset_le_abs_sub T u₀
  refine ⟨D, hD, min (δ₁ / 2) (min (δ₂ / 2) (min u₀ (1 - u₀))),
    lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) (lt_min h.mem.1 (sub_pos.2 h.mem.2))),
    fun δ hδ hδ₀ => ?_⟩
  have hδ1 : δ < δ₁ := lt_of_le_of_lt (hδ₀.trans (min_le_left _ _)) (half_lt_self hδ₁)
  have hδ2 : δ < δ₂ :=
    lt_of_le_of_lt (hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hδ₂)
  have hδ3 : δ ≤ u₀ :=
    hδ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ4 : δ ≤ 1 - u₀ :=
    hδ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ha : 0 ≤ u₀ - δ := sub_nonneg.2 hδ3
  have hb : u₀ + δ ≤ 1 := by linarith
  have hTδ : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), u ∈ T → u = u₀ := by
    intro u hu huT
    by_contra hne
    have h1 := hT u huT hne
    have h2 : |u - u₀| ≤ δ := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith
  have hnear : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), u ∈ Icc (0 : ℝ) 1 ∧ |u - u₀| < δ₁ := fun u hu =>
    ⟨⟨ha.trans hu.1, hu.2.trans hb⟩,
      lt_of_le_of_lt (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) hδ1⟩
  have hmaps : MapsTo (fun u : ℝ => u₀ - δ + u * (2 * δ)) (Icc 0 1) (Icc (u₀ - δ) (u₀ + δ)) := by
    intro u hu
    constructor
    · have := mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ 2 * δ)
      simp only
      linarith
    · have := mul_le_mul_of_nonneg_right hu.2 (by linarith : (0 : ℝ) ≤ 2 * δ)
      simp only
      linarith
  have hmaps' : MapsTo (fun u : ℝ => u₀ - δ + u * (2 * δ)) (Icc 0 1) (Icc 0 1) := fun u hu =>
    (hnear _ (hmaps hu)).1
  refine ⟨ha, hb, hTδ, ?_, ?_, ?_⟩
  · exact hopen _ (hnear _ ⟨le_rfl, by linarith⟩).1 (hnear _ ⟨le_rfl, by linarith⟩).2
  · exact hopen _ (hnear _ ⟨by linarith, le_rfl⟩).1 (hnear _ ⟨by linarith, le_rfl⟩).2
  · refine ⟨hG'.comp (by fun_prop) hmaps', Or.inr (Or.inl ⟨e, ψ, 1 / 2, k, s₀, hψ, ?_, ?_⟩)⟩
    · exact IsLocalTangleFamilyOn.comp (IsLocalTangleFamilyOn.comp_vertShift hloc ψ D) hmaps'
    · have htp := h'.comp_affine (a := u₀ - δ) (b := u₀ + δ) ⟨by linarith, by linarith⟩
      have e1 : u₀ + δ - (u₀ - δ) = 2 * δ := by ring
      have e2 : (u₀ - (u₀ - δ)) / (2 * δ) = 1 / 2 := by
        field_simp
        ring
      rw [e1, e2] at htp
      refine htp.isWallTangency (fun u hu hne => ⟨?_, ?_⟩) ?_
      · have ht := hmaps hu
        refine isCoreTransverse_vertShift_iff.2 (htr _ (hnear _ ht).1 fun hmem => hne ?_)
        have h3 := hTδ _ ht hmem
        have h4 : u * (2 * δ) = δ := by linarith
        field_simp at h4 ⊢
        linarith
      · exact hopen _ (hnear _ (hmaps hu)).1 (hnear _ (hmaps hu)).2
      · have e3 : u₀ - δ + 1 / 2 * (2 * δ) = u₀ := by ring
        simp only [e3]
        exact hdist

end Skein.KRel
