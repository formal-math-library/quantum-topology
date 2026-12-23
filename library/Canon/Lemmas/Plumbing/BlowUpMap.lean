/-
The map of labels of spinᶜ structures at a blow-up.
-/
import Canon.Lemmas.Plumbing.BlowUpLabel

/-!
# Labels of spinᶜ structures under a blow-up

At a blow-up of an edge the label of the same spinᶜ structure is the old one, with the entry `0` at
the new vertex.  At a blow-up of a vertex it is the old one less one at this vertex, with the entry
`1` at the new vertex.

## Main results

* `Plumbing.Graph.isBlowUpLabel_blowUpEdge_iff`, `Plumbing.Graph.isBlowUpLabel_blowUpVertex_iff`.
-/

open Matrix

namespace Plumbing

namespace Graph

variable {s : ℕ} {Γ : Graph s} {Γ' : Graph (s + 1)} {b : Fin s → ℤ} {b' b'' : Fin (s + 1) → ℤ}

/-- A label that stands for the same structure as a corresponding one corresponds. -/
theorem IsBlowUpLabel.congr (h : Γ.IsBlowUpLabel Γ' b b') (h' : Γ'.SameSpinCLabel b' b'')
    (hb : Γ'.IsSpinCLabel b'') : Γ.IsBlowUpLabel Γ' b b'' := by
  obtain ⟨hΓ, hb₀, -, k', h₁, h₂⟩ := h
  refine ⟨hΓ, hb₀, hb, k', SameSpinCLabel.trans ?_ h₁, h₂⟩
  obtain ⟨n, hn⟩ := h'.symm
  exact ⟨n, by rw [← hn, characteristicVector, characteristicVector, add_sub_add_right_eq_sub]⟩

/-- At a blow-up of an edge the label stays, with the entry `0` at the new vertex. -/
theorem isBlowUpLabel_blowUpEdge_iff {u v : Fin s} (huv : Γ.graph.Adj u v) :
    Γ.IsBlowUpLabel (Γ.blowUpEdge u v) b b' ↔ Γ.IsSpinCLabel b ∧
      (Γ.blowUpEdge u v).IsSpinCLabel b' ∧
        (Γ.blowUpEdge u v).SameSpinCLabel (Fin.snoc b 0) b' := by
  obtain ⟨hold, hcol, hrow, hnew⟩ := linkingMatrix_blowUpEdge Γ huv
  obtain ⟨hd, hde⟩ := degree_of_blowUp_edge huv.ne hold hcol hrow hnew
  have h : Γ.IsSpinCLabel b → Γ.IsBlowUpLabel (Γ.blowUpEdge u v) b (Fin.snoc b 0) := fun hb =>
    isBlowUpLabel_of_sameSpinCLabel hold hcol hrow hnew (.inr ⟨u, v, huv, rfl⟩) hb (fun i => by
      refine Fin.lastCases ?_ (fun w => ?_) i
      · simp [hde, Int.ModEq]
      · simpa [hd w] using hb w) ⟨0, by simp⟩
  exact ⟨fun hb => ⟨hb.2.1, hb.2.2.1, (h hb.2.1).sameSpinCLabel hb⟩,
    fun ⟨hb, hb', hs⟩ => (h hb).congr hs hb'⟩

/-- At a blow-up of a vertex the label drops by one there and is `1` at the new vertex. -/
theorem isBlowUpLabel_blowUpVertex_iff {v : Fin s} :
    Γ.IsBlowUpLabel (Γ.blowUpVertex v) b b' ↔ Γ.IsSpinCLabel b ∧
      (Γ.blowUpVertex v).IsSpinCLabel b' ∧
        (Γ.blowUpVertex v).SameSpinCLabel (Fin.snoc (b - Pi.single v 1) 1) b' := by
  obtain ⟨hold, hcol, hrow, hnew⟩ := linkingMatrix_blowUpVertex Γ v
  obtain ⟨hd, hdv, hde⟩ := degree_of_blowUp_leaf hold hcol hrow hnew
  have h : Γ.IsSpinCLabel b →
      Γ.IsBlowUpLabel (Γ.blowUpVertex v) b (Fin.snoc (b - Pi.single v 1) 1) := fun hb =>
    isBlowUpLabel_of_sameSpinCLabel hold hcol hrow hnew (.inl ⟨v, rfl⟩) hb (fun i => by
      refine Fin.lastCases (by simp [hde]) (fun w => ?_) i
      have h := hb w
      rcases eq_or_ne w v with rfl | hw
      · simp only [Int.ModEq, Fin.snoc_castSucc, Pi.sub_apply, Pi.single_eq_same, hdv] at h ⊢
        push_cast
        omega
      · simpa [hw, hd w hw] using h) ⟨0, by simp⟩
  exact ⟨fun hb => ⟨hb.2.1, hb.2.2.1, (h hb.2.1).sameSpinCLabel hb⟩,
    fun ⟨hb, hb', hs⟩ => (h hb).congr hs hb'⟩

end Graph

end Plumbing
