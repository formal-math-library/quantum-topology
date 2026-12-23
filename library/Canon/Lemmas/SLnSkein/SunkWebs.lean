/-
The webs into a sink in front of the wall, told apart and compared away from the wall.
-/
import Canon.Lemmas.SLnSkein.HalfEdges

/-!
# Webs into a sink in front of the wall

Two strands at the wall are determined by the states at their ends.  The webs of two parallel
strands, of two crossing ones and of two edges from a source are different, but outside the standard
half-ball they are the same, and there they do not meet the wall.

## Main results

* `Skein.WebPicture.wallStates_injective`: the end points of two strands determine their states.
* `Skein.WebPicture.sunkParallel_injective`, `Skein.WebPicture.sunkParallel_ne`: different webs.
* `Skein.WebPicture.sunk_outside`: the webs outside the standard half-ball.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.WebPicture

/-- The ends of two strands at the wall are in the standard half-ball. -/
theorem wallPoint_mem_halfBall (l : Fin 2) :
    wallPoint (strandPos 2 l) ∈ standardHalfBall := by
  have h : |strandPos 2 l| ≤ 3 := by fin_cases l <;> norm_num [strandPos, abs_le]
  refine ⟨fun k => ?_, abs_le.1 h⟩
  show |(halfPoint 0 (strandPos 2 l)).1 k| ≤ 3
  rw [coe_halfPoint le_rfl]
  fin_cases k
  · simp
  · simpa using h

/-- The end points with each state are in the standard half-ball. -/
theorem wallStates_inter (s : Fin 2 → Fin 2) (k : Fin 2) :
    wallStates s k ∩ standardHalfBall = wallStates s k :=
  inter_eq_left.2 <| by
    rintro p ⟨l, -, rfl⟩
    exact wallPoint_mem_halfBall l

/-- The end points of two strands determine their states. -/
theorem wallStates_injective :
    Function.Injective (wallStates : (Fin 2 → Fin 2) → Fin 2 → Set _) := fun s t h => by
  funext l
  obtain ⟨l', hl, he⟩ : wallPoint (strandPos 2 l) ∈ wallStates t (s l) := h ▸ ⟨l, rfl, rfl⟩
  have hz : strandPos 2 l = strandPos 2 l' := congrArg Prod.snd he
  rw [← hl, show l = l' by
    fin_cases l <;> fin_cases l' <;> simp [strandPos] at hz ⊢ <;> norm_num at hz]

/-- Pairs of parallel strands with different states are different. -/
theorem sunkParallel_injective : Function.Injective sunkParallel := fun s t h =>
  wallStates_injective <| by
    rw [← (sunk_vertices_states s).2.2.2.1, h, (sunk_vertices_states t).2.2.2.1]

/-- Parallel strands into the sink are neither two edges from a source nor a crossing. -/
theorem sunkParallel_ne (s : Fin 2 → Fin 2) :
    sunkParallel s ≠ sunkVertex ∧ ∀ t, sunkParallel s ≠ sunkCrossing t := by
  refine ⟨fun h => ?_, fun t h => ?_⟩
  · have hs := (sunk_vertices_states s).2.2.2.1
    rw [h, (sunk_vertices_states s).2.2.2.2.2] at hs
    exact (hs ▸ ⟨0, rfl, rfl⟩ : wallPoint (strandPos 2 0) ∈ (fun _ => ∅ : Fin 2 → Set _) (s 0))
  · have h1 := congrArg FramedWeb.frames h
    rw [sunkParallel, sunkCrossing, frames_halfWeb, frames_halfWeb] at h1
    obtain ⟨i, t, ht, a, b, c, -, -, he⟩ := h1.symm.subset
      ⟨0, 2, ⟨by norm_num, by norm_num⟩, 1, 1, 0, one_pos, one_pos, rfl⟩
    have h2 := congrArg (fun x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) =>
      (x.1.1.1, x.1.2)) he
    have h3 := smoothTransition.one_of_one_le (x := 2 - 1) (by norm_num)
    simp only [graphPair, coe_halfPoint zero_le_two, coe_halfPoint ht.1, Prod.mk.injEq] at h2
    obtain rfl : 2 = t := by simpa using congrFun (congrArg WithLp.ofLp h2.1) 0
    have h4 := congrFun (congrArg WithLp.ofLp h2.1) 1
    have h5 := h2.2
    fin_cases i <;>
      simp [wallPairY, wallPairZ, sunkStrand, h3, fan_eq_one (show (1 : ℝ) ≤ 6 - 2 by norm_num)]
        at h4 h5
    · norm_num at h4
    · norm_num at h5

/-- Webs into the sink are the same outside the standard half-ball, where only the sink is a vertex,
and they meet the wall only inside it. -/
theorem sunk_outside {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2}
    (hW : W = sunkVertex ∨ ∃ s, W = sunkParallel s ∨ W = sunkCrossing s) :
    W.frames \ pairsOver standardHalfBall = (sunkParallel 0).frames \ pairsOver standardHalfBall ∧
      W.vertices \ standardHalfBall = {(halfPoint 6 0, 0)} ∧
      (∀ k, W.states k \ standardHalfBall = ∅) ∧
      ∀ x ∈ W.frames, x.1.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) → x.1 ∈ standardHalfBall := by
  have h6 : ((halfPoint 6 0, 0) : EuclideanHalfSpace 2 × ℝ) ∉ standardHalfBall := fun h => by
    have h := h.1 0
    change |(halfPoint 6 0).1 0| ≤ 3 at h
    rw [coe_halfPoint (by norm_num)] at h
    norm_num at h
  have h1 : ((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall := by
    refine ⟨fun l => ?_, by norm_num⟩
    show |(halfPoint 1 0).1 l| ≤ 3
    rw [coe_halfPoint zero_le_one]
    fin_cases l <;> simp
  have hst : ∀ (s : Fin 2 → Fin 2) k, wallStates s k \ standardHalfBall = ∅ := fun s k =>
    sdiff_eq_empty.2 (inter_eq_left.1 (wallStates_inter s k))
  have hend : ∀ {lo : ℝ} {g k : Fin 2 → ℝ → ℝ}, 0 ≤ lo →
      (lo = 0 → ∀ i, |g i 0| ≤ 3 ∧ |k i 0| ≤ 3) → ∀ x ∈ sinkFrames lo g k,
      x.1.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) → x.1 ∈ standardHalfBall := by
    rintro lo g k hlo hsmall _ ⟨i, t, ht, a, b, c, -, -, rfl⟩ hb
    rw [mem_boundary_halfPlane] at hb
    change (halfPoint t (g i t)).1 0 = 0 at hb
    rw [coe_halfPoint (hlo.trans ht.1)] at hb
    obtain rfl : t = 0 := by simpa using hb
    obtain ⟨h₁, h₂⟩ := hsmall (le_antisymm ht.1 hlo) i
    refine ⟨fun l => ?_, abs_le.1 h₂⟩
    show |(halfPoint 0 (g i 0)).1 l| ≤ 3
    rw [coe_halfPoint le_rfl]
    fin_cases l
    · simp
    · simpa using h₁
  have hwall : ∀ {b : ℝ}, b = -1 / 2 ∨ b = 1 / 2 →
      ∀ i, |wallPairY b i 0| ≤ 3 ∧ |wallPairZ i 0| ≤ 3 := fun hb i =>
    ⟨(sinkPair_small hb i ⟨le_rfl, by norm_num⟩).1, (sinkPair_small hb i ⟨le_rfl, by norm_num⟩).2.1⟩
  obtain rfl | ⟨s, rfl | rfl⟩ := hW
  · obtain ⟨-, -, hv, -, -, hs⟩ := sunk_vertices_states 0
    refine ⟨(sunk_frames_sdiff 0 0).2, ?_, fun k => by rw [hs, empty_sdiff], ?_⟩
    · rw [hv, insert_sdiff_of_mem _ h1, sdiff_eq_left.2 (disjoint_singleton_left.2 h6)]
    · rw [sunkVertex, frames_halfWeb]
      exact hend zero_le_one fun h => absurd h one_ne_zero
  · obtain ⟨hv, -, -, hs, -⟩ := sunk_vertices_states s
    refine ⟨rfl, ?_, fun k => by rw [hs, hst], ?_⟩
    · rw [hv, sdiff_eq_left.2 (disjoint_singleton_left.2 h6)]
    · rw [sunkParallel, frames_halfWeb]
      exact hend le_rfl fun _ => hwall (Or.inl rfl)
  · obtain ⟨-, hv, -, -, hs, -⟩ := sunk_vertices_states s
    refine ⟨(sunk_frames_sdiff s 0).1, ?_, fun k => by rw [hs, hst], ?_⟩
    · rw [hv, sdiff_eq_left.2 (disjoint_singleton_left.2 h6)]
    · rw [sunkCrossing, frames_halfWeb]
      exact hend le_rfl fun _ => hwall (Or.inr rfl)

/-- A combination of pairs of parallel strands with two coefficients. -/
theorem sum_single_sunkParallel {R : Type} [CommRing R] (s t : Fin 2 → Fin 2) (a b : R) :
    ∑ r, Finsupp.single (sunkParallel r) ((if r = s then a else 0) + if r = t then b else 0) =
      Finsupp.single (sunkParallel s) a + Finsupp.single (sunkParallel t) b := by
  have h : ∀ s (a : R), ∑ r, Finsupp.single (sunkParallel r) (if r = s then a else 0) =
      Finsupp.single (sunkParallel s) a := fun s a => by
    rw [Finset.sum_eq_single s (fun r _ hr => by rw [if_neg hr, Finsupp.single_zero])
      fun h => absurd (Finset.mem_univ s) h, if_pos rfl]
  simp only [Finsupp.single_add, Finset.sum_add_distrib, h]

end Skein.WebPicture

end
