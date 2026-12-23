import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalEdges

/-!
# Local states with the same circles

If two local states match with no further circles, the circles of their extensions correspond and
product cobordisms join the extensions.
-/

namespace Canon.UnorientedVirtualTangleDiagram.LocalMatch

open Sum BarNatan

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [DecidableEq O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {σ : Finset (Fin D.numCrossings)} {σ' : Finset (Fin D'.numCrossings)}
  (hD : D.IsPlanar) (hD' : D'.IsPlanar)

variable (N : LocalMatch D D' o o' σ σ' Empty)

/-- The circles of matched states with no further circles correspond. -/
noncomputable def circleEquiv₀ (B : Finset O) :
    (stateSmoothing hD (D.joinState o σ B)).Circle ≃
      (stateSmoothing hD' (D'.joinState o' σ' B)).Circle :=
  (N.circleEquiv hD hD' B).trans (Equiv.sumEmpty _ _)

theorem circleEquiv₀_outer (B : Finset O) (q : OuterCircle (D'.outerRel o' σ') B) :
    N.circleEquiv₀ hD hD' B (D.circleMap o σ hD N.outer N.outerRel_eq B (inl q)) =
      D'.circleMap o' σ' hD' N.outer' rfl B (inl q) := by
  simp [circleEquiv₀, N.circleEquiv_outer]

theorem circleEquiv₀_local (B : Finset O) (z : D.LocalCircle o σ) :
    N.circleEquiv₀ hD hD' B (D.circleMap o σ hD N.outer N.outerRel_eq B (inr z)) =
      D'.circleMap o' σ' hD' N.outer' rfl B (inr (Equiv.sumEmpty _ _ (N.circles z))) := by
  rcases h : N.circles z with z' | e
  · simp [circleEquiv₀, N.circleEquiv_local, h]
  · exact e.elim

/-- The product cobordism between matched states with no further circles. -/
noncomputable def relabel₀ (B : Finset O) :
    Cobordism (stateSmoothing hD (D.joinState o σ B))
      (stateSmoothing hD' (D'.joinState o' σ' B)) :=
  Cobordism.relabel (N.circleEquiv₀ hD hD' B) (N.matching_eq hD hD' B)

end Canon.UnorientedVirtualTangleDiagram.LocalMatch
