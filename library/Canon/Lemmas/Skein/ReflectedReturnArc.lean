/-
The standard trivial arc of the thickened half-plane with its heights reversed.
-/
import Canon.Lemmas.Skein.ReturnArc

/-!
# The standard trivial arc with reversed heights

The standard trivial arc of the thickened half-plane stands over the arc of parabola
`4 x₀ = 1 - x₁²`; its end over the boundary point `(0, -1)` is at height `1` and its end over
`(0, 1)` at height `0`.  The ribbon over the same parabola whose middle line is at height
`(1 + x₁) / 2` is its image under the reflection `h ↦ 1 - h` of the heights: the end over
`(0, -1)` is now the lower one.  It is a stated tangle of the half-plane, and each end keeps
its label under the reflection.  The sets are written out, without the standard pictures of the
boundary relations of stated skein modules.

## Main definitions and statements

* `Skein.arcTangle_image_flip`: the bands and the ends of a tangle with one rectangle under a
  map of the thickened surface that reverses the direction across the rectangle.
* `Skein.reflectedReturnTangle μ ν`: the reflected arc as a stated tangle, with the label `μ` on
  its end over `(0, -1)`, the lower one, and the label `ν` on its end over `(0, 1)`.
* `Skein.reflectedReturnTangle_bands`, `Skein.reflectedReturnTangle_ends`: its bands and its
  ends are the images of those of `Skein.returnTangle μ ν` under `h ↦ 1 - h`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Flip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- Let two tangles with one rectangle have the same labels, the rectangle of the second being
the image of the rectangle of the first under a map `Φ` of the thickened surface, with the
direction across the rectangle reversed.  Then the bands of the second tangle are the image of
the bands of the first under `Φ`, and so are its ends with each label. -/
theorem arcTangle_image_flip {a a' : ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (h' : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a'))
    (Φ : S × ℝ → S × ℝ) (hΦ : ∀ t s, a' (t, s) = Φ (a (t, -s))) (ε₁ ε₂ : L) :
    (arcTangle h' ε₁ ε₂).1.1 = Φ '' (arcTangle h ε₁ ε₂).1.1 ∧
      ∀ l, (arcTangle h' ε₁ ε₂).1.2 l = Φ '' (arcTangle h ε₁ ε₂).1.2 l := by
  have hneg : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → -s ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨?_, fun l => ?_⟩
  · rw [arcTangle_bands, arcTangle_bands]
    ext p
    constructor
    · rintro ⟨⟨t, s⟩, hts, rfl⟩
      exact ⟨a (t, -s), ⟨(t, -s), ⟨hts.1, hneg s hts.2⟩, rfl⟩, (hΦ t s).symm⟩
    · rintro ⟨_, ⟨⟨t, s⟩, hts, rfl⟩, rfl⟩
      refine ⟨(t, -s), ⟨hts.1, hneg s hts.2⟩, ?_⟩
      rw [hΦ, neg_neg]
  · ext p
    rw [mem_arcTangle_ends]
    constructor
    · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
      · exact ⟨a (0, -s), (mem_arcTangle_ends h ε₁ ε₂ l _).2 ⟨-s, hneg s hs, Or.inl ⟨hl, rfl⟩⟩,
          (hΦ 0 s).symm⟩
      · exact ⟨a (1, -s), (mem_arcTangle_ends h ε₁ ε₂ l _).2 ⟨-s, hneg s hs, Or.inr ⟨hl, rfl⟩⟩,
          (hΦ 1 s).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩ := (mem_arcTangle_ends h ε₁ ε₂ l q).1 hq
      · refine ⟨-s, hneg s hs, Or.inl ⟨hl, ?_⟩⟩
        rw [hΦ, neg_neg]
      · refine ⟨-s, hneg s hs, Or.inr ⟨hl, ?_⟩⟩
        rw [hΦ, neg_neg]

end Flip

/-- The vertical band over the parabola `t ↦ (t (1 - t), 2 t - 1)`, with heights going from `0`
to `1` and half-width `1/4`, is a boundary tangle of the thickened half-plane. -/
theorem isTangleParam_reflectedReturnArc :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 =>
        verticalBand (arch fun t => 2 * t - 1) (fun t => 0 + (1 - 0) * t) (1 / 4)) := by
  refine isTangleParam_arch (g := fun t => 2 * t - 1) (by fun_prop) ?_ (by norm_num)
    (by norm_num) (fun t _ t' _ e => Or.inl ?_) _
  · have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) (2 * 1) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1
    rw [h1.deriv]
    norm_num
  · have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
    simp only [arch_val_one] at this
    linarith

variable {L : Type*}

/-- The standard trivial arc of the thickened half-plane with its heights reversed, as a stated
tangle: the vertical ribbon of half-width `1/4` over the arc of parabola `4 x₀ = 1 - x₁²` whose
middle line is at height `(1 + x₁) / 2`, with the label `μ` on its end over the boundary point
`(0, -1)`, at height `0`, and the label `ν` on its end over the boundary point `(0, 1)`, at
height `1`. -/
def reflectedReturnTangle (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle isTangleParam_reflectedReturnArc μ ν

/-- The reflected arc and the standard trivial arc with the same labels: the bands and the ends
of the first are the images of those of the second under the reflection `h ↦ 1 - h` of the
heights. -/
theorem reflectedReturnTangle_image (μ ν : L) :
    (reflectedReturnTangle μ ν).1.1 =
        Prod.map id (fun h : ℝ => 1 - h) '' (returnTangle μ ν).1.1 ∧
      ∀ l, (reflectedReturnTangle μ ν).1.2 l =
        Prod.map id (fun h : ℝ => 1 - h) '' (returnTangle μ ν).1.2 l := by
  refine arcTangle_image_flip isTangleParam_returnArc isTangleParam_reflectedReturnArc _
    (fun t s => ?_) μ ν
  simp only [verticalBand_apply, Prod.map_apply, id_eq]
  refine Prod.ext rfl ?_
  show 0 + (1 - 0) * t + 1 / 4 * s = 1 - (1 + (0 - 1) * t + 1 / 4 * -s)
  ring

/-- The bands of the reflected arc are the image of the bands of the standard trivial arc under
the reflection `h ↦ 1 - h` of the heights. -/
theorem reflectedReturnTangle_bands (μ ν : L) :
    (reflectedReturnTangle μ ν).1.1 =
      Prod.map id (fun h : ℝ => 1 - h) '' (returnTangle μ ν).1.1 :=
  (reflectedReturnTangle_image μ ν).1

/-- The ends of the reflected arc with a given label are the image of the ends of the standard
trivial arc with this label under the reflection `h ↦ 1 - h` of the heights. -/
theorem reflectedReturnTangle_ends (μ ν l : L) :
    (reflectedReturnTangle μ ν).1.2 l =
      Prod.map id (fun h : ℝ => 1 - h) '' (returnTangle μ ν).1.2 l :=
  (reflectedReturnTangle_image μ ν).2 l

/-- The ends of the reflected arc with a given label: the vertical segment of heights
`[-1/4, 1/4]` over the boundary point `(0, -1)` if the label is `μ`, and the vertical segment of
heights `[3/4, 5/4]` over the boundary point `(0, 1)` if the label is `ν`. -/
theorem mem_reflectedReturnTangle_ends (μ ν l : L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (reflectedReturnTangle μ ν).1.2 l ↔
      (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2| ≤ 1 / 4) ∧ μ = l ∨
        (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4) ∧ ν = l := by
  rw [reflectedReturnTangle_ends]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases (mem_returnTangle_ends μ ν l q).1 hq with ⟨⟨h0, h1, h2⟩, hl⟩ | ⟨⟨h0, h1, h2⟩, hl⟩
    · refine Or.inl ⟨⟨h0, h1, ?_⟩, hl⟩
      show |1 - q.2| ≤ 1 / 4
      rw [abs_sub_comm]
      exact h2
    · refine Or.inr ⟨⟨h0, h1, ?_⟩, hl⟩
      show |1 - q.2 - 1| ≤ 1 / 4
      have e : 1 - q.2 - 1 = -q.2 := by ring
      rw [e, abs_neg]
      exact h2
  · rintro (⟨⟨h0, h1, h2⟩, hl⟩ | ⟨⟨h0, h1, h2⟩, hl⟩)
    · refine ⟨(p.1, 1 - p.2), (mem_returnTangle_ends μ ν l _).2 (Or.inl ⟨⟨h0, h1, ?_⟩, hl⟩), ?_⟩
      · show |1 - p.2 - 1| ≤ 1 / 4
        have e : 1 - p.2 - 1 = -p.2 := by ring
        rw [e, abs_neg]
        exact h2
      · exact Prod.ext rfl (sub_sub_cancel 1 p.2)
    · refine ⟨(p.1, 1 - p.2), (mem_returnTangle_ends μ ν l _).2 (Or.inr ⟨⟨h0, h1, ?_⟩, hl⟩), ?_⟩
      · show |1 - p.2| ≤ 1 / 4
        rw [abs_sub_comm]
        exact h2
      · exact Prod.ext rfl (sub_sub_cancel 1 p.2)

end Skein
