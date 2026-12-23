import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Bigon

/-!
# The face left by a bigon

When the faces at the two free corners of a bigon differ, erasing the bigon makes one face of
them, and both freed edges lie on it.

## Main result

* `Canon.PairedPoints.IsBigonFace.sameCycle_erase`: the freed edges share a face.
-/

open Function

namespace Canon.PairedPoints.IsBigonFace

variable {P : Type*} {G : PairedPoints P} {τ : Equiv.Perm P} {X Y : P × Bool}
  (h : G.IsBigonFace τ X Y)

include h

/-- When the faces at the free corners differ, the two edges of an erased bigon lie on one
face. -/
theorem sameCycle_erase [Finite P]
    (hne : ¬ (G.face τ).SameCycle (G.turn (X.1, !X.2)) (G.turn (Y.1, !Y.2))) :
    ((G.eraseBigon X Y).face τ).SameCycle X Y := by
  classical
  set X₃ := G.turn (X.1, !X.2) with hX₃
  set f := G.face τ
  set e := (G.eraseBigon X Y).face τ
  have hX₃' := h.outer_ne.1 X₃ (by simp [X₃])
  have hpair : ∀ i, f^[i] X₃ ≠ G.turn X ∧ f^[i] X₃ ≠ G.turn Y := fun i => by
    induction i with
    | zero => exact ⟨hX₃'.2.2.1, hX₃'.2.2.2⟩
    | succ i ih =>
      rw [iterate_succ_apply']
      exact ⟨fun e => ih.2 (f.injective (e.trans h.symm.face_left.symm)),
        fun e => ih.1 (f.injective (e.trans h.face_left.symm))⟩
  let π : P × Bool → P × Bool := fun s => if s = X then G.turn X else if s = Y then G.turn Y else s
  have hπ : ∀ r, r ≠ X → r ≠ Y → π r = r := fun r a b => by simp [π, a, b]
  have hπX : π X = G.turn X := by simp [π]
  have hπY : π Y = G.turn Y := by simp [π, h.ne_left, Prod.ext_iff]
  obtain ⟨c₁, c₂, c₃, c₄⟩ := h.erase_face_corners
  obtain ⟨d₁, -, -, d₄⟩ := h.symm.erase_face_corners
  rw [G.eraseBigon_comm Y X] at d₁ d₄
  have key : ∀ i, e.SameCycle X₃ (π (f^[i] X₃)) := fun i => by
    induction i with
    | zero => rw [iterate_zero_apply, hπ _ hX₃'.1 hX₃'.2.1]
    | succ i ih =>
      set r := f^[i] X₃ with hr
      have hfr : f^[i + 1] X₃ = G.turn (edgeEnd τ r) := iterate_succ_apply' _ _ _
      rw [hfr]
      refine ih.trans ?_
      by_cases hp : G.IsBigonPoint X Y (edgeEnd τ r).1
      · rcases h.slot_cases hp with (hc | hc | hc | hc) | (hc | hc | hc | hc)
        · exact absurd ((edgeEnd τ).injective (hc.trans h.edge_right.symm)) (hpair i).2
        · have er : r = Y := (edgeEnd τ).injective (hc.trans h.edge_left'.symm)
          have hX₂ := h.outer_ne.1 (X.1, !X.2) (by simp)
          rw [er, hπY, show G.turn (edgeEnd τ Y) = (X.1, !X.2) from h.face_opposite,
            hπ _ hX₂.1 hX₂.2.1]
          exact ⟨1, by rw [zpow_one]; exact c₁⟩
        · rw [hc, hπ _ hX₃'.1 hX₃'.2.1]
          exact ih.symm
        · have er : r = edgeEnd τ (G.turn (X.1, !X.2)) := by rw [← hc, edgeEnd_edgeEnd]
          obtain ⟨a, b, -, -⟩ := h.outer_ne.2 (G.turn (X.1, !X.2)) (by simp)
          have h4 := G.turn_four h.mate_left
          rw [G.turn_turn_of_ne h.mate_left] at h4
          rw [hc, h4, hπX, hπ r (er ▸ a) (er ▸ b), er]
          exact ⟨1, by rw [zpow_one]; exact c₄⟩
        · exact absurd ((edgeEnd τ).injective (hc.trans h.symm.edge_right.symm)) (hpair i).1
        · have er : r = X := (edgeEnd τ).injective (hc.trans h.symm.edge_left'.symm)
          have hY₂ := h.symm.outer_ne.1 (Y.1, !Y.2) (by simp)
          rw [er, hπX, show G.turn (edgeEnd τ X) = (Y.1, !Y.2) from h.symm.face_opposite,
            hπ _ hY₂.2.1 hY₂.1]
          exact ⟨1, by rw [zpow_one]; exact d₁⟩
        · refine absurd ⟨(i + 1 : ℕ), ?_⟩ hne
          rw [zpow_natCast, Equiv.Perm.coe_pow, hfr, hc]
        · have er : r = edgeEnd τ (G.turn (Y.1, !Y.2)) := by rw [← hc, edgeEnd_edgeEnd]
          obtain ⟨a, b, -, -⟩ := h.symm.outer_ne.2 (G.turn (Y.1, !Y.2)) (by simp)
          have h4 := G.turn_four h.mate_right
          rw [G.turn_turn_of_ne h.mate_right] at h4
          rw [hc, h4, hπY, hπ r (er ▸ b) (er ▸ a), er]
          exact ⟨1, by rw [zpow_one]; exact d₄⟩
      · obtain ⟨⟨a, b, -, -⟩, hp'⟩ := h.not_corner hp
        rw [hπ r a b, ← face_apply, hπ _ (ne_of_point (Or.inl rfl) hp')
          (ne_of_point (Or.inr (Or.inr (Or.inl rfl))) hp')]
        exact ⟨1, by rw [zpow_one]; exact (h.erase_face r).1 hp⟩
  have hlast : f (edgeEnd τ (X.1, !X.2)) = X₃ := by
    simp [f, X₃]
  obtain ⟨n, hn⟩ := (show f.SameCycle X₃ (edgeEnd τ (X.1, !X.2)) from
    Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hlast⟩).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  obtain ⟨a, b, -, -⟩ := h.outer_ne.2 (X.1, !X.2) (by simp)
  have h₁ : e.SameCycle X₃ X := by
    have := key n
    rw [hn, hπ _ a b] at this
    exact this.trans ⟨1, by rw [zpow_one]; exact c₃⟩
  exact h₁.symm.trans (show e.SameCycle Y X₃ from ⟨1, by rw [zpow_one]; exact c₂⟩).symm

end Canon.PairedPoints.IsBigonFace
