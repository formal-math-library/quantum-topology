/-
A closed Haken manifold has a candidate with an injective surface.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Bridge.Injective
import Canon.Lemmas.NormalSurfaces.Haken.IntegerExact
import Canon.Lemmas.NormalSurfaces.Haken.LeastConnected
import Canon.Lemmas.NormalSurfaces.Haken.Realise
import Canon.Lemmas.NormalSurfaces.Haken.SummandChoice
import Canon.Lemmas.NormalSurfaces.Haken.Trace.LiftExact
import Canon.Manifold3.TopologicalHaken.Proofs.InputInvolutions
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Coordinates

/-!
# The candidate of a Haken manifold

A Haken manifold has least developing coordinates.  Connected ones have summands of every size
that develop, hence a candidate that develops, and its surface is injective.

## Main results

* `NormalSurfaces.Haken.exists_injective_candidate_of`: the candidate and its surface.
-/

open Set Topology FlagSurface NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {d : ℕ × List (List ℕ)} {g : TetrahedralGluing (Fin (tetraList d).length)}

/-- **A candidate with an injective surface**, from connected least developing coordinates whose
namings of least defect have, in the lift, no closed trace and no twins in one component. -/
theorem exists_injective_candidate_of (hd : Manifold3.IsTriangulatedClosedManifold d)
    (hg : g.numberList = listedGluing d) (hin : IsHakenInput g)
    (hH : Manifold3.IsPi1Haken g.space) {p : ℕ} (hp : 2 ≤ p)
    (hex : hasExactCocyclesList g.numberList p = true) [PathConnectedSpace g.space]
    (hA2 : ∀ (x₀ : g.space) (x : Fin (tetraList d).length × Fin 10 → ℕ)
      (hx : IsLeastDeveloping g (faceTranslation x₀) x), g.IsConnectedCoordinates x →
      (∀ k : FundamentalGroup g.space x₀, k * k = 1 → k = 1) →
      (∀ c : Fin (tetraList d).length → Fin 4 → Fin 4 → ℤ,
        IsEdgeCocycle g c → IsExactCocycle g c) →
      ∀ (N : Naming g hx.matching) (z : Fin (tetraList d).length × Fin 10 → ℕ), N.IsSummand z →
      (∀ (M : Naming g hx.matching) (w : Fin (tetraList d).length × Fin 10 → ℕ), M.IsSummand w →
        Nat.card (CellFlag w) = Nat.card (CellFlag z) → N.defect ≤ M.defect) →
      (∀ q : CellFlag (liftCoordinates (FundamentalGroup g.space x₀) x) × ℕ,
        (N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).IsTrace q.1 q.2 →
        ¬flagSetoid (endPerm (liftCoordinates (FundamentalGroup g.space x₀) x))
          (sidePerm (liftCoordinates (FundamentalGroup g.space x₀) x))
          ((liftGluing g (faceTranslation x₀) (isEdgePlaced_faceTranslation x₀).mul_partner
            ).sheetPerm (lift_matching (isEdgePlaced_faceTranslation x₀).mul_partner hx.matching))
          ((N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).twin q).1 q.1) ∧
      ∀ q : CellFlag (liftCoordinates (FundamentalGroup g.space x₀) x) × ℕ,
        (N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).IsTrace q.1 q.2 →
        {r | (N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).traceSetoid q r}.Infinite) :
    ∃ y, IsFlatCoordinates g y ∧ coordinateList y ∈ candidateList g.numberList ∧
      g.IsConnectedCoordinates y ∧ g.IsCoorientable y ∧ ¬ g.HasEulerCharacteristic y 2 ∧
        ∃ S, g.HasPieceCoordinates S y ∧ Manifold3.IsPi1Injective S := by
  have : NeZero p := ⟨by omega⟩
  have hM := TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hin.closed
  have hrev := g.hasNoReversedEdge_of_isClosedManifold hin.closed
  have hint : ∀ c : Fin (tetraList d).length → Fin 4 → Fin 4 → ℤ,
      IsEdgeCocycle g c → IsExactCocycle g c :=
    fun c hc => isExactCocycle_int_of_modulus hp ((hasExactCocyclesList_iff p).1 hex) hc
  obtain ⟨x₀⟩ := hin.connected.toNonempty
  have hG : ∀ k : FundamentalGroup g.space x₀, k * k = 1 → k = 1 :=
    fun k hk => hin.eq_one_of_mul_self hH hk
  obtain ⟨x, hx⟩ := exists_isLeastDeveloping_of_isPi1Haken g hd hg hin hH x₀
  obtain ⟨q, hq, hqcon⟩ := exists_isLeastDeveloping_connected hint hx
  have hq0 : q ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := hqcon.1
    simp [e] at hi
  have hκ := isEdgePlaced_faceTranslation (g := g) x₀
  obtain ⟨z, hz, hzl, hzcon, hzco, hzχ, hD⟩ := exists_developing_candidate hrev hκ
    ⟨hq.matching, hq.compatible, hq.octagonFree⟩ hq0 fun y hyx _ hy =>
      hq.exists_summand_infinite hκ hrev hG hqcon
        (fun _ hc => isExactCocycle_liftGluing (x₀ := x₀) hM.1.semilocallySimplyConnected hrev hc)
        (hA2 x₀ q hq hqcon hG hint) y hyx hy
  obtain ⟨S, hS, -⟩ := exists_surface_of_candidate hM.2.2 hz hzcon hzco
  exact ⟨z, hz, hzl, hzcon, hzco, hzχ, S, hS, isPi1Injective_of_develops x₀ hS hzcon
    (fun t => by simp [hz.octagon]) hz.matching hD⟩

end NormalSurfaces.Haken
