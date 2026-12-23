/-
The index sums of the two sides of a 0–2 move agree.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Coordinates
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Weights
import Canon.Lemmas.ThreeDIndex.OneEfficient
import Canon.Lemmas.ThreeDIndex.SummandTransport

/-!
# The state sums of the two sides of a 0–2 move

For turning numbers that go straight through the two new tetrahedra the rows and turning numbers
form `IsZeroTwoData`, so the sums over classes of edge weights are equal.
-/

noncomputable section

open Finset Equiv HahnSeries ThreeDIndex ThreeDIndex.Moves

namespace TuraevViro.GluedTetrahedra.ZeroTwoMove

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- The coordinate of the common edge comes first in both new tetrahedra. -/
theorem newCoord_first (p : Fin 2) : m.newCoord (Sum.inr p) 0 = m.pillowType p 0 := by
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · exact m.newCoord_zero 0
  · rw [m.newCoord_one, swap_apply_of_ne_of_ne (by decide) (by decide)]

open Classical in
/-- The rows and turning numbers of a 0–2 move, in the coordinates of the quadratic identity. -/
theorem isZeroTwoData {ω : T.Tet → Fin 3 → ℤ} {ω' : T'.Tet → Fin 3 → ℤ}
    (hkeep : ∀ t j, ω' (m.keep t).1 j = ω t j)
    (hfirst : ∀ p, ω' (m.pillow p) (m.pillowType p 0) = 0)
    (hexch : ∀ k, ω' (m.pillow 1) (m.pillowType 1 k) = ω' (m.pillow 0) (m.pillowType 0 k)) :
    IsZeroTwoData (fun e t j => (T.edgeCount (m.oldEdgeEquiv e) (Equiv.refl _ t)
        ((fun _ => (1 : Perm (Fin 3))) t j) : ℤ))
      (fun x t j => (T'.edgeCount (m.edgeEquiv x) (m.newTetEquiv t) (m.newCoord t j) : ℤ))
      (fun t j => ω (Equiv.refl _ t) ((fun _ => (1 : Perm (Fin 3))) t j))
      (fun t j => ω' (m.newTetEquiv t) (m.newCoord t j)) where
  old_row e t j := by
    simpa [newTetEquiv_inl, newCoord_inl, oldEdgeEquiv] using (m.edgeCount_keep t j).1 e
  split_row t j := by
    simpa [newTetEquiv_inl, newCoord_inl, oldEdgeEquiv] using (m.edgeCount_keep t j).2.1
  new_row t j := (m.edgeCount_keep t j).2.2
  new_row_pillow j hj := by
    rw [m.newTetEquiv_inr, m.newCoord_zero]
    exact m.edgeCount_none_pillow 0 hj
  first p x := by
    rw [m.newTetEquiv_inr, m.newCoord_first]
    exact m.edgeCount_pillow_zero p x
  exchange₁ x := by
    rw [m.newTetEquiv_inr, m.newTetEquiv_inr, m.newCoord_one, m.newCoord_zero, swap_apply_left]
    exact m.edgeCount_exchange _ (show (2 : Fin 3) ≠ 0 by decide)
  exchange₂ x := by
    rw [m.newTetEquiv_inr, m.newTetEquiv_inr, m.newCoord_one, m.newCoord_zero, swap_apply_right]
    exact m.edgeCount_exchange _ (show (1 : Fin 3) ≠ 0 by decide)
  turning t j := hkeep t j
  turning_first p := by
    rw [m.newTetEquiv_inr, m.newCoord_first]
    exact hfirst p
  turning_exchange₁ := by
    rw [m.newTetEquiv_inr, m.newTetEquiv_inr, m.newCoord_one, m.newCoord_zero, swap_apply_left]
    exact hexch 2
  turning_exchange₂ := by
    rw [m.newTetEquiv_inr, m.newTetEquiv_inr, m.newCoord_one, m.newCoord_zero, swap_apply_right]
    exact hexch 1

open Classical in
/-- The sums over classes of edge weights are equal at turning numbers that go straight through
the new tetrahedra. -/
theorem exists_isIndexSum (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (h : T.IsOneEfficient)
    (h' : T'.IsOneEfficient) {ω : T.Tet → Fin 3 → ℤ} {ω' : T'.Tet → Fin 3 → ℤ}
    (hkeep : ∀ t j, ω' (m.keep t).1 j = ω t j)
    (hfirst : ∀ p, ω' (m.pillow p) (m.pillowType p 0) = 0)
    (hexch : ∀ k, ω' (m.pillow 1) (m.pillowType 1 k) = ω' (m.pillow 0) (m.pillowType 0 k)) :
    ∃ I, T.IsIndexSum ω I ∧ T'.IsIndexSum ω' I := by
  obtain ⟨I, hI⟩ := hT.exists_isIndexSum (hT.isOneEfficient_iff.1 h) ω
  obtain ⟨I', hI'⟩ := hT'.exists_isIndexSum (hT'.isOneEfficient_iff.1 h') ω'
  suffices I' = I by exact ⟨I, hI, this ▸ hI'⟩
  obtain ⟨s, hs, rfl⟩ :=
    hI.exists_family_equiv (hT.indexSummand_add_of_mem_cuspLattice ω) m.oldEdgeEquiv (Equiv.refl _)
        fun _ => 1
  obtain ⟨s', hs', rfl⟩ :=
    hI'.exists_family_equiv (hT'.indexSummand_add_of_mem_cuspLattice ω') m.edgeEquiv m.newTetEquiv
        m.newCoord
  let res : (Option ({e // e ≠ m.splitEdge} ⊕ Fin 2) → ℤ) →+
      ({e // e ≠ m.splitEdge} ⊕ Fin 2 → ℤ) :=
    AddMonoidHom.mk' (fun W y => W (some y)) fun _ _ => rfl
  refine (m.isZeroTwoData hkeep hfirst hexch).hsum_eq
    (L'' := (T'.namedLattice m.edgeEquiv).map res) (fun W hW => ⟨W, hW, rfl⟩)
    (fun y hy => ?_) (fun w => ⟨?_, fun hw => ?_⟩) s' s hs' hs
  · obtain ⟨W, hW, rfl⟩ := hy
    refine ⟨W none, ?_, fun z hz => ?_⟩
    · show extendWeight (res W) (W none) ∈ T'.namedLattice m.edgeEquiv
      rwa [show extendWeight (res W) (W none) = W by funext x; cases x <;> rfl]
    · have hd : extendWeight (0 : {e // e ≠ m.splitEdge} ⊕ Fin 2 → ℤ) (z - W none) ∈
          T'.namedLattice m.edgeEquiv := by
        convert (T'.namedLattice m.edgeEquiv).sub_mem hz hW using 1
        funext x
        cases x <;> simp [extendWeight, res]
      have := m.eq_zero_of_extendWeight_mem hd
      omega
  · rintro ⟨W, hW, he⟩
    exact m.mem_cuspLattice_of_restrict W w (fun y => congrFun he y) hW
  · obtain ⟨z, hz⟩ := m.exists_extendWeight_mem hw
    exact ⟨extendWeight (duplicateWeight w) z, hz, rfl⟩

end TuraevViro.GluedTetrahedra.ZeroTwoMove

end
