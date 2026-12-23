import Canon.Lemmas.Supplements.CobordismAction.FlatTuple
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutRegionModel

/-!
# The cut region over flat bordisms

The strata of a flat bordism with a straight picture to a standard cell, whose strands and beads are
cut out, in terms of those of the cut region.

## Main results

* `Supplements.FlatTuple.mem_cutGraph_iff`: the points and vectors of the strata.
-/

open Bundle CobordismSingularities HigherBord HigherFusion
open CobordismSingularities.Collar (push)

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ} {m l l' r : ℕ} {k : Fin 3 → ℕ}

/-- The strata of the cut region do not depend on the parameter. -/
theorem mem_cutGraphs_of_mem {j : Fin 4} {y : (gapDatum len).toShape.Graph j l}
    (h : y ∈ cutGraphs len l j) (s : ExtSimplex l') :
    (((y.1.1.1, (y.1.1.2.1, s)), y.1.2), y.2) ∈ cutGraphs len l' j := by
  match j with
  | 0 => exact mem_cutGraphs_zero_iff.2 ((mem_cutGraphs_zero_iff (z := y)).1 h)
  | 1 => exact h.elim
  | 2 => exact mem_cutGraphs_two_iff.2 ((mem_cutGraphs_two_iff (z := y)).1 h)
  | 3 => exact mem_cutGraphs_three_iff.2 ((mem_cutGraphs_three_iff (z := y)).1 h)

/-- The points over the image of a point of a flat bordism with a straight picture. -/
theorem FlatTuple.isImageOutside_iff {J : Cell} (T : FlatTuple J m k l r) {β : Fin m}
    {q : SpacePoint l} (hq : q ∈ timeDomain T.I T.time (T.part β)) (C : Set (Fin 3 → ℝ))
    (p : Fin 3 → ℝ) : IsImageOutside (T.toTuple.1.2.2 β) C (flatPlace T.time T.place q) p ↔
      q ∈ T.tube ∧ coordinateMap T.coord (q.1, q.2.1) = p ∨ q ∉ T.tube ∧ p ∉ C := by
  have key (u) (h : (flatPlace T.time T.place q, u) ∈ T.toTuple.1.2.2 β) :
      q ∈ T.tube ∧ u.1 = coordinateMap T.coord (q.1, q.2.1) := by
    obtain ⟨q', hq', h⟩ := h
    obtain rfl := injOn_flatPlace (T.isPositionMap_part β) hq'.1 hq (Prod.mk.inj h).1
    exact ⟨hq'.2, congrArg Prod.fst (Prod.mk.inj h).2.symm⟩
  constructor
  · rintro (⟨B, hB⟩ | ⟨h, hp⟩)
    · exact Or.inl ((key _ hB).imp_right Eq.symm)
    · exact Or.inr ⟨fun hU => h _ ⟨q, ⟨hq, hU⟩, rfl⟩, hp⟩
  · rintro (⟨hU, rfl⟩ | ⟨hU, hp⟩)
    · exact Or.inl ⟨_, q, ⟨hq, hU⟩, rfl⟩
    · exact Or.inr ⟨fun u hu => hU (key u hu).1, hp⟩

/-- The points and vectors of the strata that are cut out of a flat bordism with a straight picture,
if the framing already follows the picture. -/
theorem FlatTuple.mem_cutGraph_iff (T : FlatTuple (Cell.standard len) m k l r)
    (hT : (cutModel len).follow T.toTuple = T.toTuple) {j : Fin 4} {β : Fin m}
    {z : (gapDatum len).toShape.Graph j l} :
    z ∈ (cutModel len).cutGraph T.toTuple j β ↔
      ∃ q ∈ timeDomain T.I T.time (T.part β), ∃ y ∈ cutGraphs len l j,
        (q ∈ T.tube ∧ coordinateMap T.coord (q.1, q.2.1) = y.1.1.2.1 ∨
          q ∉ T.tube ∧ y.1.1.2.1 ∉ cutCore) ∧
        z.1 = ((push (cutModel len).place (extendZero r (T.place (q.1, q.2.1))) + y.1.1.1,
            flatTime T.time q),
          (push (cutModel len).place
              (extendZero r (fderiv ℝ T.place (q.1, q.2.1) (y.1.2.2, 0))) + y.1.2.1,
            fderiv ℝ T.time (q.1, q.2.1) (y.1.2.2, 0))) ∧
        z.2 = y.2 := by
  rw [RegionModel.cutGraph, hT]
  constructor
  · rintro ⟨zM, hM, zU, hU, h₁, h₂, h₃, h₄, h₅, h₆⟩
    change zM ∈ (T.bordism β).graphInf at hM
    rw [bordism, StrSimplex.graphInf_flat] at hM
    obtain ⟨q, hq, w, rfl⟩ := hM
    change zU.1.2.2 = w at h₃
    subst h₃
    exact ⟨q, hq, zU, mem_cutGraphs_of_mem hU zU.1.1.2.2, (T.isImageOutside_iff hq _ _).1 h₁,
      Prod.ext h₄ h₅, h₆⟩
  · rintro ⟨q, hq, y, hy, h₁, h₂, h₃⟩
    refine ⟨flatPoint T.time T.place q y.1.2.2, ?_, (((y.1.1.1, (y.1.1.2.1, q.2)), y.1.2), y.2),
      mem_cutGraphs_of_mem hy _, ?_, rfl, rfl, congrArg Prod.fst h₂, congrArg Prod.snd h₂, h₃⟩
    · change _ ∈ (T.bordism β).graphInf
      rw [bordism, StrSimplex.graphInf_flat]
      exact ⟨q, hq, _, rfl⟩
    · exact (T.isImageOutside_iff hq _ _).2 h₁

end Supplements

end
