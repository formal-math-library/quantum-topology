/-
Developing summands with infinite lifted classes.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.ChosenSummand
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandInfinite
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.FiniteLift
import Canon.Lemmas.NormalSurfaces.Haken.SummandCandidate

/-!
# Summands of every size

Connected least developing coordinates have infinite lifted classes when the group has no
involution, and of every size of a proper summand some summand develops with infinite lifted
classes, when the namings of least defect have no closed trace.

## Main results

* `NormalSurfaces.Haken.IsLeastDeveloping.infinite_class_lift`: the lifted classes of the whole.
* `NormalSurfaces.Haken.IsLeastDeveloping.exists_summand_infinite`: the chosen summands.
-/

open FlagSurface NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {n : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {x : Fin n × Fin 10 → ℕ}

/-- **The lifted classes of connected least developing coordinates are infinite.** -/
theorem IsLeastDeveloping.infinite_class_lift (hx : IsLeastDeveloping g κ x)
    (hκ : IsEdgePlaced g κ) (hG : ∀ a : G, a * a = 1 → a = 1)
    (hcon : g.IsConnectedCoordinates x) (ψ : CellFlag (liftCoordinates G x)) :
    {ψ' | flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hx.matching))
        ψ ψ'}.Infinite := by
  intro hfin
  obtain ⟨U, hUs, hU⟩ := hκ
  let π : CellFlag (liftCoordinates G x) ≃ CellFlag x × G :=
    Equiv.ofBijective flagAndCopy ⟨flagAndCopy_injective,
      fun q => ⟨liftFlag q.1 q.2, flagAndCopy_liftFlag q.1 q.2⟩⟩
  have hπ : ∀ χ, π χ = flagAndCopy χ := fun _ => rfl
  have hside : ∀ φ, U (sidePerm x φ).tetrahedron (sidePerm x φ).corner (sidePerm x φ).far =
      U φ.tetrahedron φ.corner φ.far := fun φ => by
    rw [sidePerm_apply]
    unfold CellFlag.sideFlip flagAt
    split_ifs
    exacts [rfl, hUs _ _ _]
  refine hx.not_spherical (FlagMove.isSpherical_of_finite_liftClass (g.isFlagSurface hx.matching)
    (hcon.isConnected hx.compatible
      (fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one) hx.matching)
    (shift := fun φ => κ (φ.tetrahedron, φ.face))
    (U := fun φ => U φ.tetrahedron φ.corner φ.far)
    (fun φ => hU (φ.tetrahedron, φ.face) φ.corner φ.far φ.corner_ne_far φ.face_ne_corner
      φ.face_ne_far)
    hside (fun φ => rfl) hG π (fun χ => ?_) (fun χ => ?_) (fun χ => ?_)
    (isExactSurface_lift _ hx.matching hx.develops) hfin)
  · obtain ⟨φ, h, rfl⟩ := exists_liftFlag χ
    rw [endPerm_liftFlag, hπ, hπ, flagAndCopy_liftFlag, flagAndCopy_liftFlag]
  · obtain ⟨φ, h, rfl⟩ := exists_liftFlag χ
    rw [sidePerm_liftFlag, hπ, hπ, flagAndCopy_liftFlag, flagAndCopy_liftFlag]
  · obtain ⟨φ, h, rfl⟩ := exists_liftFlag χ
    rw [sheetPerm_liftFlag _ hx.matching, hπ, hπ, flagAndCopy_liftFlag, flagAndCopy_liftFlag]

/-- **Of every size of a summand one develops with infinite lifted classes.** -/
theorem IsLeastDeveloping.exists_summand_infinite (hx : IsLeastDeveloping g κ x)
    (hκ : IsEdgePlaced g κ) (hrev : g.HasNoReversedEdge) (hG : ∀ a : G, a * a = 1 → a = 1)
    (hcon : g.IsConnectedCoordinates x)
    (hexact : ∀ c : Fin n × G → Fin 4 → Fin 4 → ZMod 2,
      IsEdgeCocycle (liftGluing g κ hκ.mul_partner) c →
        IsExactCocycle (liftGluing g κ hκ.mul_partner) c)
    (hA2 : ∀ (N : Naming g hx.matching) (z : Fin n × Fin 10 → ℕ), N.IsSummand z →
      (∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
        Nat.card (CellFlag w) = Nat.card (CellFlag z) → N.defect ≤ M.defect) →
      (∀ p : CellFlag (liftCoordinates G x) × ℕ, (N.lift hκ.mul_partner).IsTrace p.1 p.2 →
        ¬flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
          ((liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hx.matching))
          ((N.lift hκ.mul_partner).twin p).1 p.1) ∧
      ∀ p : CellFlag (liftCoordinates G x) × ℕ, (N.lift hκ.mul_partner).IsTrace p.1 p.2 →
        {q | (N.lift hκ.mul_partner).traceSetoid p q}.Infinite)
    (y : Fin n × Fin 10 → ℕ) (hyx : y ≤ x)
    (hy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)) :
    ∃ (h : Fin n × Fin 10 → ℕ) (hm : ∀ f b, arcSum h f b = arcSum h (g.partner f)
        (g.vertexMap f b)), h ≤ x ∧ Nat.card (CellFlag h) = Nat.card (CellFlag y) ∧
      FlagMove.Develops (endPerm h) (sidePerm h) (g.sheetPerm hm)
        (fun φ => κ (φ.tetrahedron, φ.face)) ∧
      ∀ ψ, {ψ' | flagSetoid (endPerm (liftCoordinates G h)) (sidePerm (liftCoordinates G h))
        ((liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hm))
          ψ ψ'}.Infinite := by
  by_cases hwhole : Nat.card (CellFlag y) = Nat.card (CellFlag x)
  · exact ⟨x, hx.matching, le_rfl, hwhole.symm, hx.develops,
      hx.infinite_class_lift hκ hG hcon⟩
  obtain ⟨N, z, hzx, hz, hcard, hinf, hgz, hD⟩ :=
    hx.exists_develops_summand hκ.mul_partner hrev hexact hA2 hy hyx
  have hrest : z + (x - z) = x := funext fun i => Nat.add_sub_cancel' (hzx i)
  have hr0 : x - z ≠ 0 := fun e => hwhole (by
    rw [e, add_zero] at hrest
    rw [← hcard, hrest])
  exact ⟨z, hgz, hzx, hcard, hD, fun ψ => Naming.infinite_class_lift_summand hz hgz hκ.mul_partner
    (hcon.isConnected hx.compatible
      (fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one) hx.matching)
    (hz.exists_piece_eq_false hrest hr0) hinf ψ⟩

end NormalSurfaces.Haken
