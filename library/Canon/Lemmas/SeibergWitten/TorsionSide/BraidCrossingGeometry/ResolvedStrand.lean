/-
Closed braids in which a pair of neighbours rests for one step.
-/
import Canon.Lemmas.Braid.GridPosition
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingStrand

/-!
# Resting steps of closed braids

The geometric braid of `u ++ v` may rest for one step between `u` and `v`.  Steps joined by
segments to these, the resting one along a loop at `1` of the punctured strip, still give
closures of the braid of `u ++ v`: such is the oriented smoothing of a crossing.

## Main definitions

* `SeibergWitten.TorsionSide.restStep`: the step in which a pair rests.
* `SeibergWitten.TorsionSide.pausedStrand`: the strands with the rest.

## Main results

* `SeibergWitten.TorsionSide.isClosure_stepLink_rest`: they close up to the braid of `u ++ v`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.TorsionSide

open Braid Braid.ClosedBraid

variable {n : ℕ}

/-- The step in which the pair rests. -/
@[simps]
def restStep (i : Fin (n - 1)) : BraidStep n :=
  ⟨i, false, fun _ => 1,
    ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl, fun _ => one_ne_zero, fun _ => by simp⟩⟩

variable (u : List (Fin (n - 1) × Bool))

/-- The strands of the geometric braid of `u ++ v` with a step of rest between `u` and `v`. -/
def pausedStrand (v : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) : ℂ :=
  if t ≤ u.length then strand u k t else strand v (strandPerm u k) (t - u.length - 1)

variable (i : Fin (n - 1)) (v : List (Fin (n - 1) × Bool))

/-- The steps of `u`, the rest and the steps of `v` permute as `u ++ v`. -/
theorem stepPerm_rest :
    stepPerm (u.map BraidStep.ofLetter ++ restStep i :: v.map BraidStep.ofLetter) =
      strandPerm (u ++ v) := by
  simp [stepPerm_append, strandPerm_append, stepPerm_map_ofLetter, BraidStep.perm]

/-- Their strands. -/
theorem stepStrand_rest :
    stepStrand (u.map BraidStep.ofLetter ++ restStep i :: v.map BraidStep.ofLetter) =
      pausedStrand u v := by
  funext k t
  unfold pausedStrand
  split_ifs with h
  · rw [stepStrand_append_of_le _ _ _ (by simpa using h), stepStrand_map_ofLetter]
  rw [stepStrand_append_of_ge _ _ _ (by simpa using (not_le.1 h).le), stepStrand,
    stepPerm_map_ofLetter, stepStrand_map_ofLetter, List.length_map]
  simp [slotPoint_one, BraidStep.perm]

include i in
/-- The paused strands are paths from the slots to their images under the braid. -/
theorem isBraidPath_pausedStrand :
    IsBraidPath (strandPerm (u ++ v)) (pausedStrand u v) (u.length + 1 + v.length : ℝ) := by
  have h := isBraidPath_stepStrand
    (u.map BraidStep.ofLetter ++ restStep i :: v.map BraidStep.ofLetter)
  rw [stepPerm_rest, stepStrand_rest] at h
  convert h using 1
  simp
  ring

/-- With a resting pair the loop reads the word `u ++ v`. -/
theorem readsOn_pausedStrand (i : Fin (n - 1)) :
    ReadsOn (pathLoopR (strandPerm (u ++ v)) (pausedStrand u v)
        (u.length + 1 + v.length : ℝ))
      (pathLoopZ (strandPerm (u ++ v)) (pausedStrand u v)
        (u.length + 1 + v.length : ℝ))
      (u ++ v) (Equiv.refl (Fin n)) 0 (2 * Real.pi) := by
  set Λ : ℝ := u.length + 1 + v.length with hΛ
  have hu : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  have hv : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
  have hΛ0 : 0 < Λ := by linarith
  have hp := isBraidPath_pausedStrand u i v
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set δ := 2 * Real.pi / Λ with hδdef
  have hδ : 0 < δ := div_pos hpi hΛ0
  have hδΛ : δ * Λ = 2 * Real.pi := div_mul_cancel₀ _ hΛ0.ne'
  have hdepth : ∀ θ, Λ * (θ / (2 * Real.pi)) = θ / δ := fun θ => by
    rw [hδdef]; field_simp
  have hpos : ∀ (k : Fin n) (θ : ℝ), pausedStrand u v k (Λ * (θ / (2 * Real.pi))) =
      if θ / δ ≤ u.length then strand u k (θ / δ)
      else strand v (strandPerm u k) ((θ - δ * (u.length + 1)) / δ) := fun k θ => by
    rw [pausedStrand, hdepth,
      show (θ - δ * (u.length + 1)) / δ = θ / δ - u.length - 1 by field_simp; ring]
  -- the word `u`, up to the middle of the rest
  have hA : δ * (u.length + 1 / 2) ≤ 2 * Real.pi := by
    rw [← hδΛ]; exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have hA0 : 0 < δ * ((u.length : ℝ) + 1 / 2) := mul_pos hδ (by linarith)
  have hu' : ∀ (k : Fin n) (θ : ℝ), θ ∈ Set.Icc 0 (δ * (u.length + 1 / 2)) →
      pausedStrand u v k (Λ * (θ / (2 * Real.pi))) = strand u k ((θ - 0) / δ) := by
    intro k θ hθ
    rw [hpos, sub_zero]
    split_ifs with h
    · rfl
    · have h' : θ / δ ≤ u.length + 1 / 2 := by rw [div_le_iff₀ hδ]; linarith [hθ.2]
      rw [strand_of_length_le u k (not_le.1 h).le, strand_of_nonpos v _]
      rw [show (θ - δ * (u.length + 1)) / δ = θ / δ - u.length - 1 by field_simp; ring]
      linarith
  have hreadu := readsOn_of_strand (r := pathLoopR _ (pausedStrand u v) Λ)
    (z := pathLoopZ _ (pausedStrand u v) Λ) (n : ℝ) hδ u (Equiv.refl (Fin n)) hA0
    (by linarith [mul_nonneg hδ.le (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      mul_add δ (u.length : ℝ) (1 / 2)])
    (fun θ hθ a => by
      rw [pathLoopR_of_mem_Icc hp a ⟨hθ.1, hθ.2.trans hA⟩, hu' a θ hθ, Equiv.refl_apply])
    (fun θ hθ a => by
      rw [pathLoopZ_of_mem_Icc hp a ⟨hθ.1, hθ.2.trans hA⟩, hu' a θ hθ, Equiv.refl_apply])
  refine hreadu.append ?_
  rw [GridPosition.slotsAfter_eq_trans_strandPerm, Equiv.refl_trans]
  -- from the middle of the rest on
  have hv' : ∀ (k : Fin n) (θ : ℝ), δ * (u.length + 1 / 2) ≤ θ →
      pausedStrand u v k (Λ * (θ / (2 * Real.pi))) =
        strand v (strandPerm u k) ((θ - δ * (u.length + 1)) / δ) := by
    intro k θ hθ
    rw [hpos, if_neg]
    rw [not_le, lt_div_iff₀ hδ]
    nlinarith
  have hmid : δ * ((u.length : ℝ) + 1 / 2) < δ * (u.length + 1) :=
    mul_lt_mul_of_pos_left (by linarith) hδ
  have hidle : IdleOn (pathLoopR (strandPerm (u ++ v)) (pausedStrand u v) Λ)
      (strandPerm u) (δ * (u.length + 1 / 2)) (δ * (u.length + 1)) := by
    intro θ hθ a b hab
    have hle : δ * ((u.length : ℝ) + 1) ≤ δ * Λ := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hA0.le.trans hθ.1, by linarith [hθ.2]⟩
    have h0 : (θ - δ * (u.length + 1)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.2]) hδ.le
    rw [pathLoopR_of_mem_Icc hp a hθ', pathLoopR_of_mem_Icc hp b hθ', hv' a θ hθ.1, hv' b θ hθ.1,
      strand_of_nonpos v _ h0, strand_of_nonpos v _ h0, Complex.natCast_re, Complex.natCast_re]
    have : ((strandPerm u a).val : ℝ) < (strandPerm u b).val := by exact_mod_cast hab
    linarith
  rcases eq_or_lt_of_le (show δ * ((u.length : ℝ) + 1) ≤ 2 * Real.pi by
    rw [← hδΛ]; exact mul_le_mul_of_nonneg_left (by linarith) hδ.le) with hlast | hlast
  · have hnil : v = [] := by
      rw [← List.length_eq_zero_iff]
      have h := mul_left_cancel₀ hδ.ne' (hlast.trans hδΛ.symm)
      have h0 : (v.length : ℝ) = 0 := by rw [hΛ] at h; linarith
      exact_mod_cast h0
    subst hnil
    exact ⟨by linarith, hlast ▸ hidle⟩
  refine ReadsOn.extend_left hmid.le hidle ?_
  refine readsOn_of_strand (n : ℝ) hδ v (strandPerm u) hlast ?_ (fun θ hθ a => ?_)
    (fun θ hθ a => ?_)
  · rw [← hδΛ, hΛ]; nlinarith
  · rw [pathLoopR_of_mem_Icc hp a ⟨by linarith [hθ.1], hθ.2⟩, hv' a θ (hmid.le.trans hθ.1)]
  · rw [pathLoopZ_of_mem_Icc hp a ⟨by linarith [hθ.1], hθ.2⟩, hv' a θ (hmid.le.trans hθ.1)]

/-- **Steps joined to a braid with a rest close up to the braid without the rest.** -/
theorem isClosure_stepLink_rest {w : List (BraidStep n)}
    (h : List.Forall₂ BraidStep.Joined
      (u.map BraidStep.ofLetter ++ restStep i :: v.map BraidStep.ofLetter) w)
    {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (stepPerm w).SameCycle (f c) k) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk u) * BraidGroup.mk n (FreeGroup.mk v))
      (stepLink w f hf) := by
  set w₁ := u.map BraidStep.ofLetter ++ restStep i :: v.map BraidStep.ofLetter with hw₁
  have hperm := (exists_stepStrand_segment h).1
  have hf₁ : ∀ k : Fin n, ∃! c : Fin m, (stepPerm w₁).SameCycle (f c) k := hperm ▸ hf
  have hf₂ : ∀ k : Fin n, ∃! c : Fin m, (strandPerm (u ++ v)).SameCycle (f c) k := by
    rwa [hw₁, stepPerm_rest] at hf₁
  have hlen : (w₁.length : ℝ) = u.length + 1 + v.length := by
    simp [hw₁]
    ring
  have hc₁ := isConfLoop_stepPos w₁
  simp only [stepPos, hw₁, stepPerm_rest, stepStrand_rest] at hc₁
  rw [← hw₁, hlen] at hc₁
  obtain ⟨Φ, hΦ, hΦs, H⟩ := ReadsOn.confHomotopic (isConfLoop_strandPos (u ++ v)) hc₁
    (readsOn_strandPos (u ++ v)) (readsOn_pausedStrand u v i)
  refine IsClosure.of_isotopic ⟨u ++ v, closedBraid (u ++ v) f hf₂, ?_,
    isClosedBraid_closedBraid _ _ _,
    isotopic_of_confHomotopic (H.trans (ConfHomotopic.comp_reparam hc₁ hΦ hΦs).symm) f hf₂ _
      (stepLink w₁ f hf₁) (fun c t => ?_) fun c t => ?_⟩ (stepLink_isotopic h f hf₁ hf)
  · rw [← map_mul, FreeGroup.mul_mk]
  · rw [closedBraid_apply]
  · rw [stepLink_apply, stepPos, hlen, hw₁, stepPerm_rest, stepStrand_rest]

end SeibergWitten.TorsionSide

end
