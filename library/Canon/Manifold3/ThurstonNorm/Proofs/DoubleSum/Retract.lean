/-
The Euler characteristic of a retract.
-/
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity

/-!
# A retract of a space with an Euler characteristic has one

The homology of a retract is a summand of that of the space, so its ranks are finite and vanish
where those of the space do.

## Main results

* `Canon.HasEulerChar.exists_of_retract`
-/

noncomputable section

open Cardinal

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A retract of a space with an Euler characteristic has an Euler characteristic. -/
theorem HasEulerChar.exists_of_retract {χ : ℤ} (h : HasEulerChar X χ) (i : C(Y, X)) (r : C(X, Y))
    (hri : ∀ y, r (i y) = y) : ∃ a, HasEulerChar Y a := by
  obtain ⟨d, N, hd, hN, -⟩ := h
  let i' : C(Y ⊕ Unit, X ⊕ Unit) := ⟨Sum.map i id, i.continuous.sumMap continuous_id⟩
  let r' : C(X ⊕ Unit, Y ⊕ Unit) := ⟨Sum.map r id, r.continuous.sumMap continuous_id⟩
  have hri' : r'.comp i' = ContinuousMap.id _ :=
    ContinuousMap.ext fun p => by
      rcases p with y | u
      · exact congrArg Sum.inl (hri y)
      · rfl
  have hle : ∀ n, Module.rank ℤ (ReducedHomology (Y ⊕ Unit) n) ≤ d n := fun n => by
    rw [← hd n]
    refine LinearMap.rank_le_of_injective (reducedMap i' n).toIntLinearMap fun a b hab => ?_
    have := congrArg (reducedMap r' n) hab
    simpa only [AddMonoidHom.coe_toIntLinearMap, ← reducedMap_comp, hri', reducedMap_id] using this
  choose e he using fun n => Cardinal.lt_aleph0.1 ((hle n).trans_lt Cardinal.natCast_lt_aleph0)
  refine ⟨_, e, N, he, fun n hn => ?_, rfl⟩
  have := hle n
  rw [he n, hN n hn, Nat.cast_le] at this
  omega

end Canon

end
