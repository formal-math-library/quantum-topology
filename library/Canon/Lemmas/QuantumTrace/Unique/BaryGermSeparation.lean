/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.BaryGerm
import Canon.Lemmas.Skein.Wall.EndOrder
import Canon.Lemmas.Skein.Wall.ThinWall

/-!
# The end points of a germ of arcs are isolated

The end points of the cores of a germ of the arcs of a tangle of the thickened ideal triangle
(`Skein.IsBaryGerm`) are finitely many points, pairwise different, off the closed set of the
closed cores, and each of them is met by the cores only at its own end.  Hence a small ball
around an end point contains no other end point, no point of the closed set, and only points of
its own core at parameters close to the end.

## Main results

* `Skein.IsBaryGerm.exists_end_separation`: the separation radius of the end points.
-/

open Set

namespace Skein

variable {m : ℕ} {Z : Set ((Fin 3 → ℝ) × ℝ)} {β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}

/-- **The end points of a germ of arcs are isolated from each other, from the closed cores and
from the rest of the cores.**  For every `η > 0` there is `d > 0` such that two end points at
distance less than `2 d` are the same end, no point of `Z` lies within `d` of an end point, and a
point of a core within `d` of the end point of the end `b` of the arc `j` is a point of the arc
`j` at a parameter within `η` of that end. -/
theorem IsBaryGerm.exists_end_separation (hZ : IsClosed Z) (hβ : IsBaryGerm Z β) {η : ℝ}
    (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧
      (∀ j b j' b', dist (β j (endParam b, 0)) (β j' (endParam b', 0)) < 2 * d →
        j = j' ∧ b = b') ∧
      (∀ j b, ∀ q ∈ Z, d ≤ dist q (β j (endParam b, 0))) ∧
      ∀ j b j', ∀ t' ∈ Icc (0 : ℝ) 1, dist (β j' (t', 0)) (β j (endParam b, 0)) < d →
        j' = j ∧ |t' - endParam b| < η := by
  -- a point off a closed set has a positive distance from all its points
  have hclosed : ∀ {C : Set ((Fin 3 → ℝ) × ℝ)}, IsClosed C → ∀ {x : (Fin 3 → ℝ) × ℝ}, x ∉ C →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ C, ε ≤ dist q x := fun {C} hC {x} hx => by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hC.isOpen_compl x hx
    exact ⟨ε, hε, fun q hq => not_lt.1 fun hlt => hsub (Metric.mem_ball.2 hlt) hq⟩
  -- different ends have different end points
  have hne : ∀ p : {p : (Fin m × Bool) × (Fin m × Bool) // p.1 ≠ p.2},
      0 < dist (β p.1.1.1 (endParam p.1.1.2, 0)) (β p.1.2.1 (endParam p.1.2.2, 0)) / 2 := by
    rintro ⟨⟨⟨j, b⟩, ⟨j', b'⟩⟩, hp⟩
    refine half_pos (dist_pos.2 fun h => hp ?_)
    obtain ⟨hj, hb⟩ := hβ.injective j j' _ (endParam_mem_Icc b) _ (endParam_mem_Icc b') h
    exact Prod.ext hj (endParam_injective hb)
  obtain ⟨d₁, hd₁, h₁⟩ := KRel.exists_pos_forall_le_of_finite hne
  -- the end points are off the closed set
  have hoff : ∀ e : Fin m × Bool, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Z, ε ≤ dist q (β e.1 (endParam e.2, 0)) :=
    fun e => hclosed hZ (hβ.notMem e.1 _ (endParam_mem_Icc e.2))
  choose ε₂ hε₂ h₂' using hoff
  obtain ⟨d₂, hd₂, h₂⟩ := KRel.exists_pos_forall_le_of_finite hε₂
  -- the rest of the cores is a compact set off the end point
  have hrest : ∀ e : (Fin m × Bool) × Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ t' ∈ Icc (0 : ℝ) 1,
      dist (β e.2 (t', 0)) (β e.1.1 (endParam e.1.2, 0)) < ε →
        e.2 = e.1.1 ∧ |t' - endParam e.1.2| < η := by
    rintro ⟨⟨j, b⟩, j'⟩
    have hcl : IsClosed {t' : ℝ | ¬ (j' = j ∧ |t' - endParam b| < η)} := by
      by_cases hj : j' = j
      · have : {t' : ℝ | ¬ (j' = j ∧ |t' - endParam b| < η)} =
            {t' : ℝ | η ≤ |t' - endParam b|} := by
          ext t'
          simp [hj]
        rw [this]
        exact isClosed_le continuous_const (by fun_prop)
      · have : {t' : ℝ | ¬ (j' = j ∧ |t' - endParam b| < η)} = univ := by
          ext t'
          simp [hj]
        rw [this]
        exact isClosed_univ
    have hcont : Continuous fun t' : ℝ => β j' (t', 0) :=
      (hβ.contDiff j').continuous.comp (by fun_prop)
    have hcomp : IsCompact ((fun t' : ℝ => β j' (t', 0)) ''
        (Icc (0 : ℝ) 1 ∩ {t' : ℝ | ¬ (j' = j ∧ |t' - endParam b| < η)})) :=
      (isCompact_Icc.inter_right hcl).image hcont
    have hnot : β j (endParam b, 0) ∉ (fun t' : ℝ => β j' (t', 0)) ''
        (Icc (0 : ℝ) 1 ∩ {t' : ℝ | ¬ (j' = j ∧ |t' - endParam b| < η)}) := by
      rintro ⟨t', ⟨ht', hnt'⟩, h⟩
      obtain ⟨hj, ht⟩ := hβ.injective j' j t' ht' _ (endParam_mem_Icc b) h
      refine hnt' ⟨hj, ?_⟩
      rw [ht, sub_self, abs_zero]
      exact hη
    obtain ⟨ε, hε, hle⟩ := hclosed hcomp.isClosed hnot
    refine ⟨ε, hε, fun t' ht' hlt => ?_⟩
    by_contra hneg
    exact absurd hlt (not_lt.2 (hle _ ⟨t', ⟨ht', hneg⟩, rfl⟩))
  choose ε₃ hε₃ h₃' using hrest
  obtain ⟨d₃, hd₃, h₃⟩ := KRel.exists_pos_forall_le_of_finite hε₃
  refine ⟨min d₁ (min d₂ d₃), lt_min hd₁ (lt_min hd₂ hd₃), fun j b j' b' hlt => ?_,
    fun j b q hq => ?_, fun j b j' t' ht' hlt => ?_⟩
  · by_contra hneg
    have hp : ((j, b), (j', b')).1 ≠ ((j, b), (j', b')).2 := fun h =>
      hneg ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have h := h₁ ⟨((j, b), (j', b')), hp⟩
    have hmin : min d₁ (min d₂ d₃) ≤ d₁ := min_le_left _ _
    simp only at h
    linarith
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans ((h₂ (j, b)).trans (h₂' (j, b) q hq))
  · exact h₃' ((j, b), j') t' ht'
      (hlt.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (h₃ ((j, b), j'))))

end Skein
