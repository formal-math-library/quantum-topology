/-
The standard trivial arc of the thickened half-plane as a stated tangle.
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.TangleStack

/-!
# The standard trivial arc as a stated tangle

The vertical ribbon of half-width `1/4` over the arc of parabola `4 x₀ = 1 - x₁²` of the
half-plane, with middle line at height `(1 - x₁) / 2`, is a boundary tangle of the thickened
half-plane with one component.  It leaves the boundary over the point `(0, -1)` at height `1` and
returns to it over the point `(0, 1)` at height `0`.  The sets are written out, so that the
statements can be read against the standard pictures of the boundary relations of stated skein
modules without importing them.

## Main definitions and statements

* `Skein.returnTangle μ ν`: the arc as a stated tangle, with the label `μ` on its higher end and
  the label `ν` on its lower end.
* `Skein.returnTangle_bands`, `Skein.mem_returnTangle_ends`: its bands and its ends.
* `Skein.emptyHalfPlaneTangle`: the empty stated tangle of the thickened half-plane.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The vertical band over the parabola `t ↦ (t (1 - t), 2 t - 1)`, with heights going from `1`
to `0` and half-width `1/4`, is a boundary tangle of the thickened half-plane. -/
theorem isTangleParam_returnArc :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 =>
        verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4)) := by
  refine isTangleParam_arch (g := fun t => 2 * t - 1) (by fun_prop) ?_ (by norm_num)
    (by norm_num) (fun t _ t' _ e => Or.inl ?_) _
  · have h : deriv (fun t : ℝ => 2 * t - 1) (1 / 2) = 2 := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) (2 * 1) (1 / 2) :=
        ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1
      rw [mul_one] at h1
      exact h1.deriv
    rw [h]
    norm_num
  · have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
    simp only [arch_val_one] at this
    linarith

variable {L : Type*}

/-- The standard trivial arc of the thickened half-plane as a stated tangle: the vertical ribbon
of half-width `1/4` over the arc of parabola `4 x₀ = 1 - x₁²`, with the label `μ` on its end over
the boundary point `(0, -1)`, at height `1`, and the label `ν` on its end over the boundary point
`(0, 1)`, at height `0`. -/
def returnTangle (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle isTangleParam_returnArc μ ν

/-- The bands of the standard trivial arc: the points over the parabola `4 x₀ = 1 - x₁²` whose
height differs from `(1 - x₁) / 2` by at most `1/4`. -/
theorem returnTangle_bands (μ ν : L) :
    (returnTangle μ ν).1.1 =
      {p | 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 - p.1.1 1) / 2| ≤ 1 / 4} := by
  rw [returnTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  ext p
  constructor
  · rintro ⟨t, ht, e, hp⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have e0 : p.1.1 0 = t * (1 - t) := by
      rw [e, arch_val_zero, max_eq_left h0]
    have e1 : p.1.1 1 = 2 * t - 1 := by
      rw [e, arch_val_one]
    refine ⟨by rw [e0, e1]; ring, ?_⟩
    have e2 : (1 - p.1.1 1) / 2 = 1 + (0 - 1) * t := by
      rw [e1]
      ring
    rw [e2]
    exact hp
  · rintro ⟨h1, h2⟩
    have hx : 0 ≤ p.1.1 0 := p.1.2
    have hsq : p.1.1 1 ^ 2 ≤ 1 := by linarith
    have hb := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : p.1.1 1 * p.1.1 1 ≤ 1)
    rw [abs_le] at hb
    have ht : (p.1.1 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    refine ⟨(p.1.1 1 + 1) / 2, ht, ?_, ?_⟩
    · refine Subtype.ext ?_
      ext i
      fin_cases i
      · have h0 : 0 ≤ (p.1.1 1 + 1) / 2 * (1 - (p.1.1 1 + 1) / 2) :=
          mul_nonneg ht.1 (by linarith [ht.2])
        change p.1.1 0 = (arch (fun t => 2 * t - 1) ((p.1.1 1 + 1) / 2)).val 0
        rw [arch_val_zero, max_eq_left h0]
        linarith
      · change p.1.1 1 = (arch (fun t => 2 * t - 1) ((p.1.1 1 + 1) / 2)).val 1
        rw [arch_val_one]
        ring
    · have e2 : 1 + (0 - 1) * ((p.1.1 1 + 1) / 2) = (1 - p.1.1 1) / 2 := by ring
      rw [e2]
      exact h2

/-- The ends of the standard trivial arc with a given label: the vertical segment of heights
`[3/4, 5/4]` over the boundary point `(0, -1)` if the label is `μ`, and the vertical segment of
heights `[-1/4, 1/4]` over the boundary point `(0, 1)` if the label is `ν`. -/
theorem mem_returnTangle_ends (μ ν l : L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (returnTangle μ ν).1.2 l ↔
      (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 1| ≤ 1 / 4) ∧ μ = l ∨
        (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4) ∧ ν = l := by
  rw [returnTangle, mem_arcTangle_ends]
  have hpt : ∀ (q : EuclideanHalfSpace 2) (a b : ℝ), q.1 0 = a → q.1 1 = b →
      ∀ q' : EuclideanHalfSpace 2, q'.1 0 = a → q'.1 1 = b → q = q' := by
    intro q a b h0 h1 q' h0' h1'
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact h0.trans h0'.symm
    · exact h1.trans h1'.symm
  have a0 : (arch (fun t => 2 * t - 1) 0).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have a1 : (arch (fun t => 2 * t - 1) 0).val 1 = -1 := by
    rw [arch_val_one]
    norm_num
  have b0 : (arch (fun t => 2 * t - 1) 1).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have b1 : (arch (fun t => 2 * t - 1) 1).val 1 = 1 := by
    rw [arch_val_one]
    norm_num
  constructor
  · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · refine Or.inl ⟨⟨a0, a1, ?_⟩, hl⟩
      simp only [verticalBand_apply]
      rw [abs_le] at *
      constructor <;> linarith [hs.1, hs.2]
    · refine Or.inr ⟨⟨b0, b1, ?_⟩, hl⟩
      simp only [verticalBand_apply]
      rw [abs_le] at *
      constructor <;> linarith [hs.1, hs.2]
  · rintro (⟨⟨h0, h1, h2⟩, hl⟩ | ⟨⟨h0, h1, h2⟩, hl⟩)
    · rw [abs_le] at h2
      refine ⟨4 * (p.2 - 1), ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inl ⟨hl, ?_⟩⟩
      refine Prod.ext (hpt _ _ _ a0 a1 _ h0 h1) ?_
      simp only [verticalBand_apply]
      ring
    · rw [abs_le] at h2
      refine ⟨4 * p.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inr ⟨hl, ?_⟩⟩
      refine Prod.ext (hpt _ _ _ b0 b1 _ h0 h1) ?_
      simp only [verticalBand_apply]
      ring

/-- The empty stated tangle of the thickened half-plane. -/
def emptyHalfPlaneTangle (L : Type*) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  ⟨(∅, fun _ => ∅), TangleStack.isStatedTangle_empty⟩

end Skein
