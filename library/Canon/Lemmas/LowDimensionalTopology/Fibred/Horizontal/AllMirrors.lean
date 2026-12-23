/-
Horizontal vertices list all their mirrors.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Model
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.AllMirrors

/-!
# All mirrors of a horizontal vertex

An involution of a horizontal vertex lies over the neutral element of the base, so the odd ones
are the reflections of the dihedral group, conjugate to the one or two mirrors of the model.

## Main results

* `LowDimensionalTopology.Fibred.IsHorizontalVertex.hasAllMirrors`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology.Fibred

variable {ε : Bool} {g n : ℕ} {G : Type} [Group G] {X : MarkedVertex G} {es ms : List ℕ}
  {e : G ≃* HorizontalGroup ε g n}

/-- **A horizontal vertex has all mirrors.** -/
theorem IsHorizontalVertex.hasAllMirrors (h : IsHorizontalVertex X ε g n es ms e) (hn : 0 < n)
    (hg : ε = false → 0 < g) : HasAllMirrors X := by
  intro x hx hodd
  have hr := right_eq_one_of_sq hn (x := e x) (by rw [← map_mul, hx, map_one])
  rw [h.parity, horizontalParity_apply] at hodd
  rcases hl : (e x).left with i | i <;> rw [hl] at hodd
  · exact absurd rfl hodd
  obtain ⟨k, hk, hconj⟩ := exists_isConj_sr i
  have h1 : IsConj (e x) (horizontalMirror k) := by
    rw [show e x = SemidirectProduct.inl (sr i) from SemidirectProduct.ext hl hr]
    exact (SemidirectProduct.inl (φ := baseAction ε g n)).map_isConj hconj
  obtain ⟨k', hk', h2⟩ : ∃ k' < numMirrors ε, IsConj (e x) (horizontalMirror k') := by
    cases ε
    · exact ⟨0, one_pos, h1.trans (isConj_horizontalMirror (hg rfl) k hk).symm⟩
    · exact ⟨k, hk, h1⟩
  have hlt : k' < ms.length := by rwa [h.length_mirrors]
  refine Or.inl ⟨ms.getD k' 0, ?_, ?_⟩
  · rw [h.mirrors, List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem _
  · simpa using e.symm.toMonoidHom.map_isConj (h2.trans (h.mirror k' hk').symm)

end LowDimensionalTopology.Fibred
