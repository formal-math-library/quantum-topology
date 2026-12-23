import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Compare
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.Systems

/-!
# Systems dual to the upper system of a setting

A system dual to the upper system of a setting is reached from the lower one by a good word which
keeps the upper handlebody.

## Main results

* `Canon.LayeredSetting.exists_dualWord`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A system dual to the upper system is reached from the lower system by a good word which keeps
the upper handlebody, as `LayeredSetting.isKirbyEquivalent_of_presents` asks. -/
theorem LayeredSetting.exists_dualWord (g : ℕ) (s : LayeredSetting g)
    (x : CutVertex g s.surface.carrier) (hx : ∀ i, (x.curve i).MeetsOnce (s.high.curve i))
    (hxd : ∀ i j, i ≠ j → Disjoint (x.curve i).range (s.high.curve j).range) :
    ∃ u : List (SignedBand s.surface.carrier), s.IsGoodWord u ∧
      (s.low.map (TwistWord.toDiffeomorph u)).IsNeutralChain x ∧
      (s.high.map (TwistWord.toDiffeomorph u)).IsNeutralChain s.high := by
  have := s.connectedSpace
  obtain ⟨u, hu, huy, hstep⟩ :=
    CutVertex.exists_dualWord s.surface.orientation s.meetsOnce s.disjoint hx hxd
  exact ⟨u, fun b hb => ⟨(hu b hb).1, (hu b hb).2.1⟩, .single hstep,
    .of_range_eq fun i => by rw [CutVertex.range_map_curve, huy]⟩

end Canon
