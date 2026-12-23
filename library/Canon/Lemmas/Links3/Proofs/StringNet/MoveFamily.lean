/-
Families of moves of a surface are homotopies through moves.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Position.Moves
import Mathlib.Topology.Homotopy.Basic

/-!
# Families of moves of a surface

The proofs move coloured graphs in an oriented surface by families of maps, indexed by the real
numbers, that start at the identity (`Canon.StringNet.IsMoveFamily`).  Between the times `0` and
`1` these families are exactly the homotopies from the identity through such maps, in the sense of
`ContinuousMap.HomotopyWith`.

## Main result

* `Published3.Links.exists_isMoveFamily_iff_homotopyWith`
-/

open Function Set Canon Canon.StringNet
open scoped unitInterval

namespace Published3.Links

variable {S : Type*} [TopologicalSpace S] {o : SurfaceOrientation S} {U Q : Set S}

/-- **Families of moves are homotopies through moves.**  A family of maps of a surface indexed by
the unit interval is part of a family of moves exactly when it is a homotopy from the identity
every stage of which is a move. -/
theorem exists_isMoveFamily_iff_homotopyWith (F : I → S → S) :
    (∃ H : ℝ → S → S, IsMoveFamily o U Q H ∧ ∀ t : I, H t = F t) ↔
      ∃ (Φ : C(S, S)) (K : ContinuousMap.HomotopyWith (ContinuousMap.id S) Φ
        fun g => IsMove o U Q g), ∀ t x, K (t, x) = F t x := by
  constructor
  · rintro ⟨H, hH, hF⟩
    have hc : Continuous fun p : I × S => H p.1 p.2 :=
      hH.continuous.comp (continuous_subtype_val.prodMap continuous_id)
    exact ⟨⟨H 1, (hH.isMove 1).continuous⟩, ⟨⟨⟨_, hc⟩, fun x => hH.zero x, fun _ => rfl⟩,
      fun t => hH.isMove t⟩, fun t x => congrFun (hF t) x⟩
  · rintro ⟨Φ, K, hF⟩
    refine ⟨fun t x => K (projIcc 0 1 zero_le_one t, x), ⟨?_, fun t => K.prop _, fun x => ?_⟩,
      fun t => funext fun x => ?_⟩
    · exact K.continuous.comp (continuous_projIcc.prodMap continuous_id)
    · rw [projIcc_left]
      exact K.apply_zero x
    · simp only [projIcc_val, hF]

end Published3.Links
