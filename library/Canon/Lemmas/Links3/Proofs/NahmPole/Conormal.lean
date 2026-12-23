import Canon.Lemmas.Links3.NahmPole.Conormal
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Conormal

/-!
# Conormal functions on open sets of coordinates

`KapustinWitten.IsConormalUpTo` bounds the conormal derivatives of a function on the compact
subsets of an open set `W` of coordinates.  Only the part of `W` in the half space `y ≥ 0` matters,
and there the bounds are those of `Published3.IsConormalOn`.
-/

open Set KapustinWitten
open scoped ContDiff

namespace Published3.Links.Conormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {a : ℝ} {W : Set Coord}
  {f : Coord → E}

/-- A function is conormal on an open set of coordinates, with at most `n` derivatives, exactly when
it is so on the part of the set in the half space. -/
theorem isConormalUpTo_iff (hW : IsOpen W) :
    IsConormalUpTo n a W f ↔ IsConormalOn n a (W ∩ {z | 0 ≤ z 3}) f := by
  have hS := isOpen_inter_pos ⟨W, hW, rfl⟩
  rw [isConormalOn_iff_isCompact ⟨W, hW, rfl⟩, IsConormalUpTo, hS.contDiffOn_iff]
  have hpos : ∀ z ∈ W ∩ upperPart, z ∈ W ∩ {z | 0 ≤ z 3} ∩ {z | 0 < z 3} := fun z hz =>
    ⟨⟨hz.1, le_of_lt (show 0 < z 3 from hz.2)⟩, hz.2⟩
  refine and_congr ⟨fun h z hz => h z ⟨hz.1.1, hz.2⟩, fun h z hz => h (hpos z hz)⟩
    ⟨fun h l hl K hK hKc => ?_, fun h l hl K hK hKW => ?_⟩
  · obtain ⟨C, hC⟩ := h l (by exact_mod_cast hl) K hKc fun z hz => (hK hz).1
    exact ⟨C, fun z hz hy => hC z ⟨hz, hy⟩⟩
  · obtain ⟨C, hC⟩ := h l (by exact_mod_cast hl) (K ∩ {z | 0 ≤ z 3}) (inter_subset_inter_left _ hKW)
      (hK.inter_right (isClosed_le continuous_const (continuous_apply 3)))
    exact ⟨C, fun z hz => hC z ⟨hz.1, le_of_lt (show 0 < z 3 from hz.2)⟩ hz.2⟩

/-- A function is conormal on an open set of coordinates exactly when it is so, with all
derivatives, on the part of the set in the half space. -/
theorem isConormal_iff (hW : IsOpen W) :
    IsConormal a W f ↔ IsConormalOn ⊤ a (W ∩ {z | 0 ≤ z 3}) f := by
  simp only [IsConormal, isConormalUpTo_iff hW]
  exact ⟨fun h => ⟨(h 0).1, (h 0).2.1, fun l _ => (h l.length).2.2 l le_rfl⟩,
    fun h n => ⟨h.1, h.2.1, fun l _ => h.2.2 l le_top⟩⟩

end Published3.Links.Conormal
