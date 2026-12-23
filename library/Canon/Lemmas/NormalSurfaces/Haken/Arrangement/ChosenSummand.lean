/-
A developing summand of given size.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.LeastNaming
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandLift
import Canon.Lemmas.NormalSurfaces.Haken.LeastCoordinates

/-!
# A developing summand of given size

Of the summands of least developing coordinates with as many flags as a given one, that of a
naming of least defect develops, as in the lift of this naming no trace closes up and twins lie in
different components.

## Main results

* `NormalSurfaces.Haken.IsLeastDeveloping.exists_develops_summand`: it develops.
-/

open NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

/-- **A summand of given size develops**, when namings of least defect have no closed trace and
no twins in one component of the lift. -/
theorem IsLeastDeveloping.exists_develops_summand {n : ℕ} {G : Type} [Group G]
    {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G} {x y : Fin n × Fin 10 → ℕ}
    (hκ : ∀ f, κ f * κ (g.partner f) = 1) (hrev : g.HasNoReversedEdge)
    (hx : IsLeastDeveloping g κ x)
    (hexact : ∀ c : Fin n × G → Fin 4 → Fin 4 → ZMod 2,
      IsEdgeCocycle (liftGluing g κ hκ) c → IsExactCocycle (liftGluing g κ hκ) c)
    (hA2 : ∀ (N : Naming g hx.matching) (z : Fin n × Fin 10 → ℕ), N.IsSummand z →
      (∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
        Nat.card (CellFlag w) = Nat.card (CellFlag z) → N.defect ≤ M.defect) →
      (∀ p : CellFlag (liftCoordinates G x) × ℕ, (N.lift hκ).IsTrace p.1 p.2 →
        ¬flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
          ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx.matching))
          ((N.lift hκ).twin p).1 p.1) ∧
      ∀ p : CellFlag (liftCoordinates G x) × ℕ, (N.lift hκ).IsTrace p.1 p.2 →
        {q | (N.lift hκ).traceSetoid p q}.Infinite)
    (hy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)) (hle : y ≤ x) :
    ∃ (N : Naming g hx.matching) (z : Fin n × Fin 10 → ℕ),
      z ≤ x ∧ N.IsSummand z ∧ Nat.card (CellFlag z) = Nat.card (CellFlag y) ∧
        (∀ p : CellFlag (liftCoordinates G x) × ℕ, (N.lift hκ).IsTrace p.1 p.2 →
          {q | (N.lift hκ).traceSetoid p q}.Infinite) ∧
        ∃ hgz : ∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b),
          FlagMove.Develops (endPerm z) (sidePerm z) (g.sheetPerm hgz)
            fun φ => κ (φ.tetrahedron, φ.face) := by
  obtain ⟨N, z, hzx, hz, hgz, hcard, hleast⟩ := exists_leastNaming hrev hx.compatible
    (fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one) hx.matching hy hle
  obtain ⟨hne, hinf⟩ := hA2 N z hz fun M w hw hwc => hleast M w hw (hwc.trans hcard)
  exact ⟨N, z, hzx, hz, hcard, hinf, hgz,
    Naming.develops_summand hκ hz hgz hexact hx.develops hne hinf⟩

end NormalSurfaces.Haken
