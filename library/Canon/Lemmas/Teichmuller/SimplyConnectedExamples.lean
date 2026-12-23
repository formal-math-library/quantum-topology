/-
The covering spaces of the examples of developed hyperbolic structures are simply connected.
-/
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected
import Canon.Lemmas.Teichmuller.IdealAnnulus
import Canon.Lemmas.Teichmuller.IdealSquare

/-!
# Simply connected covering spaces of the examples

The shear parameters of a hyperbolic structure are read on the universal covering space of the
surface.  This file shows that the covering spaces of two examples are simply connected, so
that they are universal covering spaces: the strip of triangles that covers the annulus cut into
two ideal triangles, and the square cut by a diagonal, which covers itself.  Both are glued from
ideal triangles that form a tree (`Surface.IdealRealization.simplyConnectedSpace_of_rank`).

## Main statements

* `Teichmuller.simplyConnectedSpace_annulusCover`: the strip of triangles is simply connected.
* `Teichmuller.simplyConnectedSpace_square`: the square is simply connected.
* `Teichmuller.simplyConnectedSpace_of_side_eq_square`: so is every surface cut into two ideal
  triangles in the same way.
-/

open Topology Surface Surface.IdealRealization

namespace Teichmuller

/-! ### The annulus -/

/-- The rank of a triangle of the strip: its distance to the triangle `(0, 0)`. -/
def annulusRank (p : ℤ × Fin 2) : ℕ := (2 * p.1 + ((p.2 : ℕ) : ℤ)).natAbs

/-- The strip of triangles that covers the annulus is simply connected: its triangles form a
chain. -/
instance simplyConnectedSpace_annulusCover : SimplyConnectedSpace AnnulusCover := by
  have key : ∀ (p q : ℤ × Fin 2) (k l : Fin 3), (p, k) ≠ (q, l) →
      cyclicSide annulusSide annulusShift p k = cyclicSide annulusSide annulusShift q l →
      (2 * q.1 + ((q.2 : ℕ) : ℤ) = 2 * p.1 + ((p.2 : ℕ) : ℤ) + 1 ∧
        ((p.2 = 0 ∧ k = 1) ∨ (p.2 = 1 ∧ k = 0))) ∨
      (2 * q.1 + ((q.2 : ℕ) : ℤ) = 2 * p.1 + ((p.2 : ℕ) : ℤ) - 1 ∧ k = 2) := by
    intro p q k l hne h
    obtain ⟨n, i⟩ := p
    rcases annulusCover_side_eq hne h with ⟨hi, rfl, rfl, rfl⟩ | ⟨hi, rfl, rfl, rfl⟩ |
      ⟨hi, rfl, rfl, rfl⟩ | ⟨hi, rfl, rfl, rfl⟩ <;> simp only at hi <;> subst hi
    · left
      exact ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
    · right
      exact ⟨by simp, rfl⟩
    · right
      exact ⟨by simp; ring, rfl⟩
    · left
      exact ⟨by simp; ring, Or.inr ⟨rfl, rfl⟩⟩
  refine simplyConnectedSpace_of_rank (sideLeTwo_cyclicSide annulusShift Fact.out) annulusRank
    (fun f g k l hne h => ?_) (fun f g g' k k' l l' h h' hd hd' => ?_) (fun f hf => ?_)
    (fun f g hf hg => ?_)
  · rcases key f g k l hne h with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only [annulusRank] <;> omega
  · have hne : (f, k) ≠ (g, l) := fun e => by
      rw [(Prod.mk.inj e).1] at hd
      omega
    have hne' : (f, k') ≠ (g', l') := fun e => by
      rw [(Prod.mk.inj e).1] at hd'
      omega
    simp only [annulusRank] at hd hd'
    rcases key f g k l hne h with ⟨e, hk⟩ | ⟨e, hk⟩ <;>
      rcases key f g' k' l' hne' h' with ⟨e', hk'⟩ | ⟨e', hk'⟩
    · rcases hk with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hk' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
      · rfl
      · rw [h1] at h2
        exact absurd h2 (by decide)
      · rw [h1] at h2
        exact absurd h2 (by decide)
      · rfl
    · omega
    · omega
    · rw [hk, hk']
  · obtain ⟨n, i⟩ := f
    simp only [annulusRank] at hf
    by_cases hpos : 0 < 2 * n + ((i : ℕ) : ℤ)
    · fin_cases i
      · refine ⟨(n - 1, 1), 2, 0, ?_, ?_⟩
        · simp [cyclicSide, annulusShift, annulusSide]
        · simp only [annulusRank]
          simp at hpos ⊢
          omega
      · refine ⟨(n, 0), 2, 1, ?_, ?_⟩
        · simp [cyclicSide, annulusShift, annulusSide]
        · simp only [annulusRank]
          simp at hpos ⊢
          omega
    · fin_cases i
      · refine ⟨(n, 1), 1, 2, ?_, ?_⟩
        · simp [cyclicSide, annulusShift, annulusSide]
        · simp only [annulusRank]
          simp at hpos hf ⊢
          omega
      · refine ⟨(n + 1, 0), 0, 2, ?_, ?_⟩
        · simp [cyclicSide, annulusShift, annulusSide]
        · simp only [annulusRank]
          simp at hpos hf ⊢
          omega
  · obtain ⟨n, i⟩ := f
    obtain ⟨m, j⟩ := g
    simp only [annulusRank, Int.natAbs_eq_zero] at hf hg
    have hi : (i : ℕ) < 2 := i.2
    have hj : (j : ℕ) < 2 := j.2
    have h1 : n = m := by omega
    have h2 : (i : ℕ) = j := by omega
    rw [h1, Fin.ext h2]

/-! ### The square -/

/-- The square cut by a diagonal is simply connected. -/
instance simplyConnectedSpace_square : SimplyConnectedSpace (IdealRealization squareSide) :=
  simplyConnectedSpace_of_rank Fact.out (fun f => (f : ℕ)) (by decide) (by decide) (by decide)
    (by decide)

/-- A surface cut into two ideal triangles by a diagonal, as the square is, is simply
connected. -/
theorem simplyConnectedSpace_of_side_eq_square {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S (Fin 2) (Fin 5)) (hT : T.side = ![![1, 2, 0], ![0, 3, 4]]) :
    SimplyConnectedSpace S := by
  have : SimplyConnectedSpace (IdealRealization T.side) := by
    rw [hT]
    exact simplyConnectedSpace_square
  exact T.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

end Teichmuller
