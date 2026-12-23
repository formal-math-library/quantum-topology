import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealTriangulation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The standard triangle

The standard triangle is compact and is the union of its interior, its open sides and its corners.
-/

noncomputable section

open Set

namespace Port

/-- A point of the standard triangle is inside, on an open side or at a corner. -/
lemma mem_stdTriangle_cases {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle) :
    z ∈ stdTriangleInterior ∨ (∃ k, z ∈ stdTriangleSide k) ∨ ∃ k, z = stdTriangleVertex k := by
  obtain ⟨h₀, h₁, h₂⟩ := hz
  have hext : ∀ w : EuclideanSpace ℝ (Fin 2), z 0 = w 0 → z 1 = w 1 → z = w := fun w e₀ e₁ => by
    ext i; fin_cases i <;> assumption
  rcases h₁.eq_or_lt with e₁ | p₁
  · rcases h₀.eq_or_lt with e₀ | p₀
    · exact .inr (.inr ⟨0, hext _ (by simp [stdTriangleVertex, ← e₀])
        (by simp [stdTriangleVertex, ← e₁])⟩)
    · rcases (show z 0 ≤ 1 by linarith).eq_or_lt with e | p
      · exact .inr (.inr ⟨1, hext _ (by simp [stdTriangleVertex, e])
          (by simp [stdTriangleVertex, ← e₁])⟩)
      · refine .inr (.inl ⟨0, 1 - z 0, z 0, by linarith, p₀, by ring, hext _ ?_ ?_ |>.symm⟩) <;>
          simp [stdTriangleVertex, ← e₁]
  · rcases h₀.eq_or_lt with e₀ | p₀
    · rcases (show z 1 ≤ 1 by linarith).eq_or_lt with e | p
      · exact .inr (.inr ⟨2, hext _ (by simp [stdTriangleVertex, ← e₀])
          (by simp [stdTriangleVertex, e])⟩)
      · refine .inr (.inl ⟨2, z 1, 1 - z 1, p₁, by linarith, by ring, hext _ ?_ ?_ |>.symm⟩) <;>
          simp [stdTriangleVertex, ← e₀]
    · rcases h₂.eq_or_lt with e | p
      · refine .inr (.inl ⟨1, z 0, z 1, p₀, p₁, e, hext _ ?_ ?_ |>.symm⟩) <;>
          simp [stdTriangleVertex]
      · exact .inl ⟨p₀, p₁, p⟩

/-- The standard triangle is compact. -/
lemma isCompact_stdTriangle : IsCompact stdTriangle := by
  have hc : IsClosed stdTriangle :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isClosed_le ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
          continuous_const))
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset hc ?_
  rintro z ⟨h₀, h₁, h₂⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  simp [Fin.sum_univ_two]
  nlinarith

end Port

end
