/-
Integral charges by their sums along simple closed curves.
-/
import Canon.Lemmas.FurtherNotions.SimpleNormalLoops
import Canon.QuantumHyperbolic.DTriangulation

/-!
# Integral charges and curves

The parity condition on an integral charge is a condition on simple closed curves in the space. A
curve in general position with respect to the triangulation that never leaves a tetrahedron through
the triangle by which it entered selects an edge of each tetrahedron that it passes, the one between
the two triangles; the charges of these edges have an even sum.

## Main results

* `QuantumHyperbolic.isIntegralCharge_iff_curves`
-/

open TuraevViro

namespace QuantumHyperbolic

variable {W : Type*} [TopologicalSpace W]

/-- Two faces of a tetrahedron are opposite to the last two vertices of some order. -/
theorem exists_perm_eq_and_eq :
    ∀ i j : Fin 4, i ≠ j → ∃ π : Equiv.Perm (Fin 4), π 2 = i ∧ π 3 = j := by
  decide

/-- The edge between two faces contains neither of the opposite vertices. -/
theorem eq_leadingEdge_of_notMem {π : Equiv.Perm (Fin 4)} {s : TetEdge} (h₂ : π 2 ∉ s.1)
    (h₃ : π 3 ∉ s.1) : s = leadingEdge π := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun l hl => ?_) ?_)
  · obtain ⟨i, rfl⟩ := π.surjective l
    fin_cases i
    · simp [leadingEdge]
    · simp [leadingEdge]
    · exact absurd hl h₂
    · exact absurd hl h₃
  · rw [s.2, (leadingEdge π).2]

open Classical in
/-- **Integral charges by curves.** A charge on each tetrahedron, with the sums `0` and `2` around
the edges, is an integral charge exactly when the charges of the edges that a simple closed curve
without back-tracking selects have an even sum. -/
theorem isIntegralCharge_iff_curves (T : GluedTetrahedra W) (H : Set T.Edge)
    (c : T.Tet → TetEdge → ℤ) :
    IsIntegralCharge T H c ↔
      (∀ (t : T.Tet) (s s' : TetEdge), Disjoint s.1 s'.1 → c t s = c t s') ∧
      (∀ (t : T.Tet) (a : Fin 4),
        ∑ s ∈ Finset.univ.filter (fun s : TetEdge => a ∈ s.1), c t s = 1) ∧
      (∀ e : T.Edge,
        ∑ x ∈ Finset.univ.filter (fun x : T.Tet × TetEdge => T.edge x.1 x.2 = e), c x.1 x.2 =
          if e ∈ H then 0 else 2) ∧
      ∀ (m : ℕ) (γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4))
        (p : C(AddCircle ((m + 1 : ℕ) : ℝ), W)), Function.Injective p →
        FurtherNotions.IsNormalLoop T γ p → Even (∑ k, c (γ k).1 (leadingEdge (γ k).2)) := by
  refine and_congr_right' (and_congr_right' (and_congr_right' ⟨fun h m γ p _ hp => ?_,
    fun h m _ tet enter leave s hN hs => ?_⟩))
  · have hγ := (FurtherNotions.isNormalPath_iff_exists_loop γ).2 ⟨p, hp⟩
    refine h (m + 1) (fun k => (γ k).1) (fun k => (γ k).2 2) (fun k => (γ k).2 3)
      (fun k => leadingEdge (γ k).2) (fun k => ⟨(γ k).2.injective.ne (by decide),
        (T.side.symm ((γ k).1, (γ k).2 3)).1, (T.side.symm ((γ k).1, (γ k).2 3)).2, ?_, ?_⟩)
      fun k => ?_
    · exact T.side.apply_symm_apply _
    · exact (hγ k).symm
    · simp [leadingEdge, (γ k).2.injective.eq_iff]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    choose π h₂ h₃ using fun k => exists_perm_eq_and_eq (enter k) (leave k) (hN k).1
    have hγ : FurtherNotions.IsNormalPath T fun k => (tet k, π k) := fun k => by
      obtain ⟨-, f, b, h₁, h₂'⟩ := hN k
      simp only [h₂, h₃, GluedTetrahedra.neighbourSide, ← h₁, Equiv.symm_apply_apply, h₂']
    obtain ⟨p, hp, hinj⟩ := (FurtherNotions.isNormalPath_iff_exists_simpleLoop _).1 hγ
    have he (k) : s k = leadingEdge (π k) :=
      eq_leadingEdge_of_notMem (h₂ k ▸ (hs k).1) (h₃ k ▸ (hs k).2)
    simpa only [he] using h m _ p hinj hp

end QuantumHyperbolic
