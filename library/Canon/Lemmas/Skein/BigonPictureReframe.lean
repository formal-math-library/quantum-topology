/-
The framing of a framed tangle pushed towards the viewer in a slab of the box.
-/
import Canon.Lemmas.Skein.BigonPicture
import Canon.Lemmas.Tangle.Reframe
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# Reframing in a slab

A framed tangle whose framing vectors, at the heights strictly between `lo` and `hi`, are
positive multiples of the vector `(0, -1, 0)` which points to the viewer can be reframed there:
the framing vector at the height `z` is replaced by `(1 - β z) ν + β z (0, -1, 0)` for a smooth
cut-off `β` of the heights, supported between `lo` and `hi`.  Where `β = 1` the new framing is
the blackboard framing.

## Main definitions and results

* `Skein.Bigon.slabReframe`: the rule of the reframing, on pairs of a point and a vector.
* `Skein.Bigon.exists_slabCutoff`: a smooth cut-off which is `1` on `[p, q]` and `0` off
  `(lo, hi)`.
* `Skein.Bigon.exists_isMoveOf_slabReframe`: the rule moves every framed tangle whose framing
  points to the viewer between the heights `lo` and `hi`, without changing the underlying
  tangle.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.Bigon

variable {a c : ℕ}

/-- The rule of the reframing in a slab: the framing vector at the height `z` moves towards
`(0, -1, 0)` by the amount `β z`. -/
def slabReframe (β : ℝ → ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (x.1, (1 - β x.1.2.2) • x.2 + β x.1.2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ))

/-- **The cut-off of a slab.**  For `lo < p` and `q < hi` there is a smooth function of the line
with values in `[0, 1]` which is `1` on `[p, q]` and `0` off `(lo, hi)`. -/
theorem exists_slabCutoff {lo p q hi : ℝ} (h₁ : lo < p) (h₃ : q < hi) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ z, β z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ Icc p q, β z = 1) ∧
      ∀ z, z ∉ Ioo lo hi → β z = 0 := by
  refine ⟨fun z => MonotoneInterpolation.switch lo p z *
    (1 - MonotoneInterpolation.switch q hi z), ?_, fun z => ⟨?_, ?_⟩, fun z hz => ?_,
    fun z hz => ?_⟩
  · exact (MonotoneInterpolation.contDiff_switch lo p).mul
      (contDiff_const.sub (MonotoneInterpolation.contDiff_switch q hi))
  · exact mul_nonneg (MonotoneInterpolation.switch_nonneg lo p z)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one q hi z))
  · exact mul_le_one₀ (MonotoneInterpolation.switch_le_one lo p z)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one q hi z))
      (sub_le_self _ (MonotoneInterpolation.switch_nonneg q hi z))
  · simp only
    rw [MonotoneInterpolation.switch_of_ge h₁ hz.1, MonotoneInterpolation.switch_of_le h₃ hz.2,
      sub_zero, one_mul]
  · simp only
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with hz | hz
    · rw [MonotoneInterpolation.switch_of_le h₁ hz, zero_mul]
    · rw [MonotoneInterpolation.switch_of_ge h₃ hz, sub_self, mul_zero]

/-- **Reframing in a slab.**  A framed tangle whose framing vectors at the heights strictly
between `lo` and `hi` are positive multiples of `(0, -1, 0)` is moved by the rule of a cut-off
supported between these heights, and the result has the same underlying tangle: on the segment
from such a framing vector to `(0, -1, 0)` all vectors are positive multiples of the framing
vector, so none is tangent to the tangle. -/
theorem exists_isMoveOf_slabReframe (T : FramedTangleB a c) {β : ℝ → ℝ} {lo hi : ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ z, β z ∈ Icc (0 : ℝ) 1)
    (hβ0 : ∀ z, z ∉ Ioo lo hi → β z = 0) (hlo : 0 < lo) (hhi : hi < T.height)
    (hT : ∀ x ∈ T.framing, x.1.2.2 ∈ Ioo lo hi →
      ∃ l : ℝ, 0 < l ∧ x.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ)) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧ IsMoveOf (slabReframe β) T T' := by
  -- the vectors of the segment are positive multiples of the framing vector
  have key : ∀ x ∈ T.framing, β x.1.2.2 ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1, ∃ m : ℝ, 0 < m ∧
      (1 - u) • x.2 + u • ((0, -1, 0) : ℝ × ℝ × ℝ) = m • x.2 := by
    intro x hx hne u hu
    obtain ⟨l, hl, e⟩ := hT x hx (by_contra fun h => hne (hβ0 _ h))
    refine ⟨1 - u + u / l, ?_, ?_⟩
    · have h1 : 0 ≤ u / l := div_nonneg hu.1 hl.le
      rcases hu.2.lt_or_eq with h | rfl
      · linarith
      · simpa using hl
    · rw [e]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
        field_simp
        ring
      · simp
  obtain ⟨T', hT', harc, hcirc, hiso⟩ := T.exists_reframe (B := fun P => β P.2.2)
    (C := fun _ => ((0, -1, 0) : ℝ × ℝ × ℝ)) (hβ.comp (contDiff_snd.comp contDiff_snd))
    contDiff_const (fun P => hβ01 P.2.2)
    (fun P hP => hβ0 _ fun hmem => by
      rcases hP.2.2.2 with h0 | h1
      · rw [h0] at hmem
        exact absurd hmem.1 (not_lt.2 hlo.le)
      · rw [h1] at hmem
        exact absurd hmem.2 (not_lt.2 hhi.le))
    (fun i t ht hne u hu r hcon => by
      obtain ⟨m, hm, e⟩ := key (T.arc i t, T.arcFrame i t) (Or.inl ⟨i, t, ht, rfl⟩) hne u hu
      have e' : (1 - u) • T.arcFrame i t + u • ((0, -1, 0) : ℝ × ℝ × ℝ) = m • T.arcFrame i t :=
        e
      rw [e'] at hcon
      refine T.arcFrame_not_tangent i t ht (m⁻¹ * r) ?_
      rw [mul_smul, ← hcon, smul_smul, inv_mul_cancel₀ hm.ne', one_smul])
    (fun j t hne u hu r hcon => by
      obtain ⟨m, hm, e⟩ := key (T.circle j t, T.circleFrame j t) (Or.inr ⟨j, t, rfl⟩) hne u hu
      have e' : (1 - u) • T.circleFrame j t + u • ((0, -1, 0) : ℝ × ℝ × ℝ) =
          m • T.circleFrame j t := e
      rw [e'] at hcon
      refine T.circleFrame_not_tangent j t (m⁻¹ * r) ?_
      rw [mul_smul, ← hcon, smul_smul, inv_mul_cancel₀ hm.ne', one_smul])
  have harc' : ∀ i t, T'.arc i t = T.arc i t := fun i t => by
    show T'.toTangleB.arc i t = T.toTangleB.arc i t
    rw [hT']
  have hcirc' : ∀ j t, T'.circle j t = T.circle j t := fun j t => by
    show T'.toTangleB.circle j t = T.toTangleB.circle j t
    rw [hT']
  refine ⟨T', hT', hiso, Set.ext fun x' => ⟨?_, ?_⟩⟩
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨(T.arc i t, T.arcFrame i t), Or.inl ⟨i, t, ht, rfl⟩,
        Prod.ext (harc' i t).symm (harc i t).symm⟩
    · exact ⟨(T.circle j t, T.circleFrame j t), Or.inr ⟨j, t, rfl⟩,
        Prod.ext (hcirc' j t).symm (hcirc j t).symm⟩
  · rintro ⟨x, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, Prod.ext (harc' i t).symm (harc i t).symm⟩
    · exact Or.inr ⟨j, t, Prod.ext (hcirc' j t).symm (hcirc j t).symm⟩

end Skein.Bigon
