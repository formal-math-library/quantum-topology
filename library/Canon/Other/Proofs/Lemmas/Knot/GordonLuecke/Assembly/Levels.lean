import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Faces.Regions
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.CycleFace
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.Maps
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.NoMonogon
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.Cycle

/-!
# A surgery pair has no good levels

The faces on the level of the dual knot do not represent all periodic types, so on the level of
the knot a face is bounded by a Scharlemann cycle. As no face has a single corner, the cycle has
two vertices at least, all of one sign. But there is no Scharlemann cycle on a level, so there are
no good levels.

## Main results

* `Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.exists_scharlemannCycle`
* `Canon.GordonLuecke.SurgeryPair.isEmpty_goodLevels`
-/

noncomputable section

open Set Function
open scoped Manifold

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing

variable {S : SurgeryPair} {L : S.GoodLevels} (D : L.Drawing)

/-- **The graph on the level of the knot has a Scharlemann cycle** of two or more vertices of one
sign, which is all the boundary of a face. -/
theorem exists_scharlemannCycle :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → ZMod L.level.points.card)
      (i : ZMod (S.framing.natAbs * L.dualLevel.points.card)), 1 < p ∧ Injective v ∧
      (∀ k, D.knotMap.sign (v k) = D.knotMap.sign (v 0)) ∧
      (∀ k, D.knotMap.edge (v k, i + 1) = (v (k + 1), i)) ∧
      ∀ c, D.knotDraw.cornerRegion D.knotMap c = D.knotDraw.cornerRegion D.knotMap (v 0, i) ↔
        ∃ k, c = (v k, i) := by
  classical
  have : Fintype (range D.dualDraw.sector) := Fintype.ofFinite _
  obtain ⟨R, hR, hcompl⟩ := D.dualDraw.exists_regions (Γ := D.dualMap) D.before_rotation_dualDraw
    D.base_dualDraw fun _ => rfl
  obtain ⟨τ, hτ, hfail⟩ := D.exists_periodic_type_not_uniform_region R hR hcompl fun x _ => by
    obtain ⟨d, hd⟩ := x.2
    have hx : R.region (D.dualMap.after d) = x := by
      rw [hR]; exact Subtype.ext ((D.dualDraw.cornerRegion_after d).trans hd)
    obtain ⟨c', hne, he⟩ := D.exists_ne_cornerRegion_eq_dual (D.dualMap.after d)
    exact ⟨_, c', hne.symm, hx, by rw [hR] at hx ⊢; exact he.trans hx⟩
  have hreg : ∀ d, D.knotDraw.cornerRegion D.knotMap (D.knotMap.after d) =
      D.knotDraw.cornerRegion D.knotMap (D.knotMap.before (D.knotMap.edge d)) := fun d =>
    Subtype.ext <| by
      rw [D.knotDraw.cornerRegion_after, D.knotDraw.cornerRegion_before D.before_rotation_knotDraw]
      exact D.knotDraw.sector_side d
  obtain ⟨p, hp, v, i, hv, hedge, hface⟩ :=
    D.paired.exists_scharlemann_cycle_of_not_uniform (card_dual_le (L := L)) R hτ hfail
      (D.knotDraw.cyclesSeparate D.before_rotation_knotDraw D.base_knotDraw fun _ => rfl) hreg
      (D.knotDraw.reflTransGen_cross D.before_rotation_knotDraw D.base_knotDraw)
  refine ⟨p, hp, v, i, lt_of_le_of_ne (Nat.pos_of_neZero p) fun h => ?_, hv,
    LabelledGraph.sign_eq_of_cycle (one_lt_knot_positions (L := L)) hreg hedge hface, hedge, hface⟩
  subst h
  obtain ⟨c', hne, he⟩ := D.exists_ne_cornerRegion_eq_knot (v 0, i)
  obtain ⟨k, rfl⟩ := (hface c').1 he
  exact hne (by rw [Subsingleton.elim k 0])

end Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing

namespace Canon.GordonLuecke.SurgeryPair

/-- **A surgery pair has no good levels.** -/
theorem isEmpty_goodLevels (S : SurgeryPair) : IsEmpty S.GoodLevels := by
  refine ⟨fun L => ?_⟩
  obtain ⟨D⟩ := L.nonempty_drawing
  obtain ⟨p, _, v, i, hp, hv, hsign, hedge, hface⟩ := D.exists_scharlemannCycle
  obtain ⟨C⟩ := D.nonempty_scharlemannCycle hp hv hsign hedge hface
  exact (isEmpty_scharlemannCycle L.level L.dualLevel).false C

end Canon.GordonLuecke.SurgeryPair

end
