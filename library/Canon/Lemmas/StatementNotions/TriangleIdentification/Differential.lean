/-
The identification of chains in the third Reidemeister move commutes with the differentials over the
1-smoothing of the last crossing.
-/
import Canon.Khovanov.Resolution
import Canon.Lemmas.Khovanov.Resolution
import Canon.Lemmas.KhovanovR3.LeeSplitting
import Canon.Lemmas.StatementNotions.TriangleIdentification

/-!
# The identification of chains and the differentials

Let `a`, `b`, `c` be the last three crossings of `D`, and let `D'` have its crossings in the same
order except that `a` and `b` are exchanged.  With the 1-smoothing at `c` the strand slides along,
and its two crossings keep their places.  So the identification of chains is an isomorphism of the
complexes of the two diagrams with the 1-smoothing at the last crossing.

## Main results

* `StatementNotions.triangleIdentification_differential`: the identification commutes with the
  differentials on the chains over the 1-smoothing of `c`.
-/

namespace StatementNotions

open Diagram KhovanovB KhovanovR3

universe u

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {a' b' c' : D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart}

/-- The identification of chains commutes with the differentials on the chains over the 1-smoothing
of the last crossing. -/
theorem triangleIdentification_differential (R : Type u) [CommRing R]
    (ha : (a : ℕ) + 3 = D.numCrossings) (hb : (b : ℕ) + 2 = D.numCrossings)
    (hc : (c : ℕ) + 1 = D.numCrossings)
    (he : ∀ k, (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    (hx : x.1 = b) (hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a) (hxo : D.isOver x = true)
    (hyo : D.isOver y = false) (hzo : D.isOver z = false) (ha' : a' = e b) (hb' : b' = e a)
    (hc' : c' = e c) (hmove : D.IsOmega3At D' x y z e r Ψ)
    {v : EnhancedState D → R} (hv : v ∈ LinearMap.range (resolveIncl R D c true)) :
    triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove (differential R D v) =
      differential R D' (triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove v) := by
  obtain ⟨hL, rfl⟩ := isLeePosition_of_isOmega3At ha hb hc he hx hyz hxo hyo hzo hmove
  have hpi {D : PD} (p : EnhancedState D → Prop) (f : EnhancedState D → R) :
      f ∈ Submodule.pi {S | ¬ p S} (fun _ => (⊥ : Submodule R R)) ↔ ∀ S, f S ≠ 0 → p S := by
    simp only [Submodule.mem_pi, Set.mem_ofPred_eq, Submodule.mem_bot]
    exact forall_congr' fun S => not_imp_comm
  obtain ⟨X, Y, J, ρ, hX₀, -, -, -, -, -, -, -, -, -, hJ, hρ, -, -, -, hd⟩ :=
    hL.exists_splitting (R := R) _ _ _ _ (hpi _) (hpi _) (hpi _) (hpi _) _ _ _ rfl rfl rfl _ _ _
      rfl rfl rfl
  have hJ' : ∀ w ∈ LinearMap.range (resolveIncl R D c true),
      triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove w = J w := fun w hw =>
    triangleIdentification_apply_eq hx hyz hxo hyo hzo ha' hb' hc' hmove
      (fun S hS => (hJ S hS).imp fun S' h => ⟨h.1,
        (isCarriedTo_iff (ne_of_isOmega3At hx hyz hmove) ha' hb' hc' S S').2 ⟨hS, h.2⟩⟩)
      fun S hS => Or.inl ((mem_range_resolveIncl R).1 hw S hS)
  have hρ' : ∀ w ∈ LinearMap.range (resolveIncl R D c true), w ∈ X 0 ∧ ρ w = J w := by
    intro w hw
    have hw' := (hpi (fun S => S.state c = true) w).2 ((mem_range_resolveIncl R).1 hw)
    refine ⟨hX₀ ▸ Submodule.mem_sup_right hw', ?_⟩
    simpa using hρ 0 (zero_mem _) w hw'
  have hdv : differential R D v ∈ LinearMap.range (resolveIncl R D c true) := by
    obtain ⟨y, rfl⟩ := hv
    refine (mem_range_resolveIncl R).2 fun S hS => ?_
    by_contra hS'
    exact hS (differential_resolveIncl_true_apply R y (Bool.eq_false_iff.2 hS'))
  rw [hJ' _ hdv, hJ' _ hv, ← (hρ' _ hdv).2, ← (hρ' _ hv).2, hd v (hρ' _ hv).1]

end StatementNotions
