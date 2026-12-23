/-
The number of points of a regluing of least developing coordinates.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.ChordSides
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.LiftConnected
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.NodeColour
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegionSheet
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingExact
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingInfinite
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingState
import Canon.Lemmas.NormalSurfaces.Haken.LeastCoordinates
import Canon.Lemmas.NormalSurfaces.Haken.SummandChoice

/-!
# Regluings are not lighter

The points of the layers of a regluing with its pairing are the crossings of a state.  When the
lifted regluing is tight the state develops, and without a sheet on the points it is no union of
spheres: so it has at least as many crossings as least developing coordinates have flags, and
more when a chord returns to the edge where it starts.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.card_le_node_of_no_sheet`: the bound without a sheet.
* `NormalSurfaces.Haken.Naming.Regluing.card_le_node`: the bound.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming.Regluing

variable {n : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {x : Fin n × Fin 10 → ℕ}

/-- **A regluing with a tight lift and no sheet on its points is not lighter**, and heavier when a
chord has both ends on one edge. -/
theorem card_le_node_of_no_sheet (hx : IsLeastDeveloping g κ x) (hκ : IsEdgePlaced g κ)
    (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    {N : Naming g hx.matching} {u : Fin n → Fin 4 → ZMod 2} (hu : IsVertexColour g x u)
    (R : N.Regluing u) {e : Perm R.Node} (he : R.IsPairing e)
    (hT : (R.lift hκ.mul_partner).IsTight)
    (hsheet : ¬ ∃ V : R.Node → G, (∀ m, V (e m) = V m) ∧ (∀ m, V (R.sidePerm m) = V m) ∧
      ∀ m, V (R.sheetPerm m) = V m * κ (m.1.2.tetrahedron, m.1.2.face)) :
    Nat.card (CellFlag x) ≤ Nat.card R.Node ∧
      ((∃ m, R.InColumn (flagColumn m.1.2) (e m)) → Nat.card (CellFlag x) < Nat.card R.Node) := by
  obtain ⟨m, σ, hm, hrev, hmap, hσ, hparity⟩ := R.exists_nodeColour hu hint he
  obtain ⟨M, Q, E, hplace, hside, hsheet', hend, hnot⟩ :=
    R.exists_state hu he hm hrev hparity hmap hσ fun k l ht hf hne hne' _ hβ =>
      IsPairing.endsBelow_add_eq R hu he hβ ht hf hne hne'
  obtain ⟨e', he', hover, -⟩ := he.exists_lift hκ.mul_partner
  have hD : Q.Develops κ := R.develops_state hκ.mul_partner E hplace hside hsheet' hend
    (fun k => (IsPairing.face_eq (R.lift hκ.mul_partner) he' k).1) hover
    ((R.lift hκ.mul_partner).isExactSurface hT he'
      (isExactSurface_lift hκ.mul_partner hx.matching hx.develops))
  have hns : ¬ Q.IsSpherical := fun hs => by
    obtain ⟨V, h₀, h₁, h₂⟩ := Q.exists_sheet_of_isSpherical hκ hs
    refine hsheet ⟨fun k => V (E k), fun k => ?_, fun k => ?_, fun k => ?_⟩
    · show V (E (e k)) = V (E k)
      rw [← hend, h₀]
    · show V (E (R.sidePerm k)) = V (E k)
      rw [← hside, h₁]
    · show V (E (R.sheetPerm k)) = V (E k) * κ (k.1.2.tetrahedron, k.1.2.face)
      rw [← hsheet', h₂, (hplace k).1, (hplace k).2]
  rw [Nat.card_congr E]
  exact ⟨hx.le_weight Q hD hns, fun h => hx.lt_weight Q hD hns (hnot h)⟩

/-- **Regluings of connected least developing coordinates are not lighter**, and heavier when a
chord has both ends on one edge. -/
theorem card_le_node (hx : IsLeastDeveloping g κ x) (hκ : IsEdgePlaced g κ)
    (hcon : g.IsConnectedCoordinates x) (hG : ∀ a : G, a * a = 1 → a = 1)
    (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    {N : Naming g hx.matching} {u : Fin n → Fin 4 → ZMod 2} (hu : IsVertexColour g x u)
    (R : N.Regluing u) {e : Perm R.Node} (he : R.IsPairing e)
    (hT : (R.lift hκ.mul_partner).IsTight)
    (hkept : ∃ r, N.IsRegion r.1 r.2 ∧ R.mem false r = true) :
    Nat.card (CellFlag x) ≤ Nat.card R.Node ∧
      ((∃ m, R.InColumn (flagColumn m.1.2) (e m)) → Nat.card (CellFlag x) < Nat.card R.Node) :=
  card_le_node_of_no_sheet hx hκ hint hu R he hT
    (R.not_exists_sheet hκ.mul_partner
      (isExactSurface_lift hκ.mul_partner hx.matching hx.develops)
      (hx.infinite_class_lift hκ hG hcon) (isFlipSimplyConnected_lift hκ hx.develops) he hT hkept)

end NormalSurfaces.Haken.Naming.Regluing
