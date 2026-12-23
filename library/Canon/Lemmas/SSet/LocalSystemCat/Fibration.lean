import Canon.Lemmas.SSet.LocalSystemCat
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# The projection of the ∞-category of local systems

The projection `SSet.LocalSystemCat.proj C` is an inner fibration, and an edge with invertible
comparison edge is Cartesian for it.

## Main results

* `SSet.LocalSystemCat.innerFibration_proj`.
* `SSet.LocalSystemCat.isCartesianEdge_proj`.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory CoherentNerve

namespace SSet.LocalSystemCat

/-- The projection from the ∞-category of local systems to spaces is an inner fibration. -/
theorem innerFibration_proj (C : QCat.{u + 1}) : InnerFibration (proj C) where
  mem := fun A B _ h => by
    obtain @⟨n, i, h0, hn⟩ := h
    constructor
    intro σ τ sq
    obtain ⟨l, h₁, h₂⟩ := exists_lift_horn i h0 σ τ sq.w fun h => absurd h hn.ne
    exact CommSq.HasLift.mk' ⟨l, h₁, h₂⟩

/-- An edge of local systems with invertible comparison edge is Cartesian over spaces. -/
theorem isCartesianEdge_proj {C : QCat.{u + 1}} (e : (LocalSystemCat C) _⦋1⦌)
    (he : Nonempty (Edge.mk' (comparison e)).InvStruct) : IsCartesianEdge (proj C) e := by
  intro n σ τ hσ sq
  obtain ⟨l, h₁, h₂⟩ := exists_lift_horn (Fin.last (n + 2)) Fin.last_pos σ τ sq.w
    fun _ e' h0 h1 => by
      rw [show e' = horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
          (Fin.last (n + 2)) (Fin.le_last _) (by
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
            exact Finset.card_le_two.trans (by omega)) from
        Subtype.ext (stdSimplex.ext _ _ fun j => Fin.ext (by fin_cases j <;> assumption)), hσ]
      exact he
  exact CommSq.HasLift.mk' ⟨l, h₁, h₂⟩

end SSet.LocalSystemCat
