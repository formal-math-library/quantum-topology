/-
The product of an upward strand with the interval, with its orientation written out.
-/
import Canon.Models.FurtherTheorems.TangleMovie.StrandMovie

/-!
# The oriented product of a strand

The product of an upward strand with the interval is oriented by the form `dz ∧ dt`.
-/

open Set

namespace FurtherTheorems.TangleMovie

/-- The velocity of the strand. -/
theorem deriv_strandTangle_arc {l : ℕ} {hl : l ≤ 1} (i : Fin 1) (s : ℝ) :
    deriv ((strandTangle l hl).arc i) s = (0, 0, 1) := by
  show deriv (TangleB.Curve.strand 1 1 false) s = _
  rw [TangleB.Curve.deriv_strand]
  simp

/-- The product of the strand with the interval, with the constant orientation `dz ∧ dt`. -/
noncomputable def upProduct :
    TangleCobordism (strandTangle 0 zero_le_one) (strandTangle 0 zero_le_one) :=
  let S := TangleCobordism.product (hasStraightEnds_strandTangle (hl := zero_le_one))
  have hc : ∀ p ∈ S.carrier, velocityCoframe (0, 0, 1) = S.coframe p := by
    intro p hp
    obtain ⟨i | j, s, hs⟩ := mem_iUnion.1 hp
    · show _ = velocityCoframe (velocityAt _ p.1)
      rw [← hs, velocityAt_curve hasStraightEnds_strandTangle]
      exact congrArg _ (deriv_strandTangle_arc i s).symm
    · exact j.elim0
  have hl : ∀ {t : ℝ}, S.HasLevel (strandTangle 0 zero_le_one) t → IsLevel
      (strandTangle 0 zero_le_one).width (strandTangle 0 zero_le_one).height S.carrier
      (fun _ => velocityCoframe (0, 0, 1)) (strandTangle 0 zero_le_one) t := fun {t} h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i s => by
      rw [hc _ ((h.2.2.2.1 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩))]
      exact h.2.2.2.2 i s⟩
  { S with
    coframe := fun _ => velocityCoframe (0, 0, 1)
    exists_chart' := fun p hp => by
      obtain ⟨V, φ, hφ, h⟩ := S.exists_chart' p hp
      exact ⟨V, φ, hφ.of_inter_eq isOpen_univ rfl (fun _ _ => mem_univ _)
        fun q hq => hc _ (hφ.mapsTo hq), h⟩
    bottom' := S.bottom'.imp fun _ h => ⟨h.1, fun t ht => hl (h.2 t ht)⟩
    top' := S.top'.imp fun _ h => ⟨h.1, fun t ht => hl (h.2 t ht)⟩ }

end FurtherTheorems.TangleMovie
