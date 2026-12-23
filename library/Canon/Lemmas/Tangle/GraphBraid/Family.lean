/-
A smooth path of braids of graphs over the height, with horizontal framings, is an isotopy with
free ends.
-/
import Canon.Lemmas.Tangle.GraphBraid.Basic
import Canon.Lemmas.Tangle.FramedBraid

/-!
# Paths of braids of graphs

A braid of graphs over the height with a horizontal framing is a framed tangle for every choice
of its strands `P` and of its framing angles `θ` that satisfies `TangleB.IsGraphBraid` and
`TangleB.IsGraphFraming`: a horizontal vector is never tangent to a graph over the height. So
a smooth path of such data is an isotopy with free ends
(`FramedTangleB.freeEndIsotopic_graphBraid`). Two braids of graphs with the blackboard framing,
with the same end points and the same order of depths at their crossings, are fixed-end isotopic
(`FramedTangleB.fixedEndIsotopic_graphBraid_of_depths`).
-/

open Set
open scoped ContDiff

namespace FramedTangleB

open TangleB

variable {n : ℕ} {W H : ℝ}

/-- **Paths of braids of graphs.** Let the strands `P u` and the framing angles `θ u` depend
smoothly on a parameter `u`, and give a framed braid of graphs for every `u` from `0` to `1`.
Then the framed braid of graphs at `u = 0` is isotopic with free ends to the one at `u = 1`, for
every choice of directions of the strands. -/
theorem freeEndIsotopic_graphBraid (P : ℝ → Fin n → ℝ → ℝ × ℝ) (θ : ℝ → Fin n → ℝ → ℝ)
    (hP : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 i q.2)
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsGraphBraid W H (P u))
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, IsGraphFraming H (θ u)) (d : Fin n → Bool)
    (h0 : IsGraphBraid W H (P 0)) (f0 : IsGraphFraming H (θ 0))
    (h1 : IsGraphBraid W H (P 1)) (f1 : IsGraphFraming H (θ 1)) :
    (graphBraid h0 f0 d).FreeEndIsotopic (graphBraid h1 f1 d) := by
  have hρ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hτ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => H * (if d i then 1 - p.2 else p.2) := by
    intro i
    cases d i
    · simp only [Bool.false_eq_true, if_false]
      exact contDiff_const.mul contDiff_snd
    · simp only [if_true]
      exact contDiff_const.mul (contDiff_const.sub contDiff_snd)
  have hg : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (Real.smoothTransition p.1, H * (if d i then 1 - p.2 else p.2)) := fun i =>
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (hτ i)
  refine ⟨graphBraid h0 f0 d, IsRescaling.refl _,
    fun s => graphBraid (h _ (hρ s)) (hf _ (hρ s)) d,
    ⟨⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun j => j.elim0⟩, fun i => ?_,
      fun j => j.elim0⟩, ?_, ?_⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        P (Real.smoothTransition p.1) i (H * (if d i then 1 - p.2 else p.2)) :=
      (hP i).comp (hg i)
    have e : (fun p : ℝ × ℝ => (graphBraid (h _ (hρ p.1)) (hf _ (hρ p.1)) d).arc i p.2) =
        fun p : ℝ × ℝ =>
          ((P (Real.smoothTransition p.1) i (H * (if d i then 1 - p.2 else p.2))).1,
            (P (Real.smoothTransition p.1) i (H * (if d i then 1 - p.2 else p.2))).2,
            H * (if d i then 1 - p.2 else p.2)) :=
      funext fun p => (h _ (hρ p.1)).arc_apply (d i) i p.2
    show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (graphBraid (h _ (hρ p.1)) (hf _ (hρ p.1)) d).arc i p.2
    rw [e]
    exact (contDiff_fst.comp hc).prodMk ((contDiff_snd.comp hc).prodMk (hτ i))
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        θ (Real.smoothTransition p.1) i (H * (if d i then 1 - p.2 else p.2)) :=
      (hθ i).comp (hg i)
    show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (Real.sin (θ (Real.smoothTransition p.1) i (H * (if d i then 1 - p.2 else p.2))),
        -Real.cos (θ (Real.smoothTransition p.1) i (H * (if d i then 1 - p.2 else p.2))),
        (0 : ℝ))
    exact (Real.contDiff_sin.comp hc).prodMk ((Real.contDiff_cos.comp hc).neg.prodMk contDiff_const)
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0) (fun i t _ => ?_)
      (fun j => j.elim0)
    · show (h _ (hρ 0)).arc (d i) i t = h0.arc (d i) i t
      rw [IsGraphBraid.arc_apply, IsGraphBraid.arc_apply, Real.smoothTransition.zero]
    · rw [graphBraid_arcFrame, graphBraid_arcFrame, Real.smoothTransition.zero]
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0) (fun i t _ => ?_)
      (fun j => j.elim0)
    · show h1.arc (d i) i t = (h _ (hρ 1)).arc (d i) i t
      rw [IsGraphBraid.arc_apply, IsGraphBraid.arc_apply, Real.smoothTransition.one]
    · rw [graphBraid_arcFrame, graphBraid_arcFrame, Real.smoothTransition.one]

/-- **Braids of graphs with the same layers.** Two braids of graphs with the blackboard
framing, with the same end points, all strands run upwards, are fixed-end isotopic when their
strands can be put in the same order of depths: the strands carry pairwise different levels
`e i`, and wherever two strands of one of the braids pass over the same point of the plane of
`x` and `z`, the strand with the greater level is behind. -/
theorem fixedEndIsotopic_graphBraid_of_depths {P P' : Fin n → ℝ → ℝ × ℝ}
    (h : IsGraphBraid W H P) (h' : IsGraphBraid W H P') (hbot : ∀ i, P i 0 = P' i 0)
    (htop : ∀ i, P i H = P' i H) (e : Fin n → ℝ) (he : ∀ i, |e i| ≤ 1)
    (hinj : Function.Injective e)
    (hT : ∀ i k, i ≠ k → ∀ z ∈ Ioo (0 : ℝ) H, (P i z).1 = (P k z).1 →
      0 < (e i - e k) * ((P i z).2 - (P k z).2))
    (hT' : ∀ i k, i ≠ k → ∀ z ∈ Ioo (0 : ℝ) H, (P' i z).1 = (P' k z).1 →
      0 < (e i - e k) * ((P' i z).2 - (P' k z).2)) :
    (graphBraid h (isGraphFraming_zero H) fun _ => false).FixedEndIsotopic
      (graphBraid h' (isGraphFraming_zero H) fun _ => false) := by
  have hH := h.height_pos
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, H * t ∈ Ioo (0 : ℝ) H := fun t ht =>
    ⟨mul_pos hH ht.1, by nlinarith [ht.2]⟩
  refine fixedEndIsotopic_of_depths (graphBraid_isBlackboard h _) (graphBraid_isBlackboard h' _)
    rfl rfl (fun i => ?_) (fun i => ?_) e he hinj (fun i t _ => ?_) (fun i t _ => ?_)
    (fun i k hik t ht hx => ?_) (fun i k hik t ht hx => ?_)
  · show h.arc false i 0 = h'.arc false i 0
    rw [h.arc_apply, h'.arc_apply]
    simp [hbot i]
  · show h.arc false i 1 = h'.arc false i 1
    rw [h.arc_apply, h'.arc_apply]
    simp [htop i]
  · exact h.arc_snd_snd false i t
  · exact h'.arc_snd_snd false i t
  · have hx' : (h.arc false i t).1 = (h.arc false k t).1 := hx
    rw [h.arc_apply, h.arc_apply] at hx'
    show 0 < (e i - e k) * ((h.arc false i t).2.1 - (h.arc false k t).2.1)
    rw [h.arc_apply, h.arc_apply]
    simp only [Bool.false_eq_true, if_false] at hx' ⊢
    exact hT i k hik _ (hmem t ht) hx'
  · have hx' : (h'.arc false i t).1 = (h'.arc false k t).1 := hx
    rw [h'.arc_apply, h'.arc_apply] at hx'
    show 0 < (e i - e k) * ((h'.arc false i t).2.1 - (h'.arc false k t).2.1)
    rw [h'.arc_apply, h'.arc_apply]
    simp only [Bool.false_eq_true, if_false] at hx' ⊢
    exact hT' i k hik _ (hmem t ht) hx'

end FramedTangleB
