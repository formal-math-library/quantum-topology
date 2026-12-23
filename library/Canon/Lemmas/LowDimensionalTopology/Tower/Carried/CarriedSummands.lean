/-
Summands of least coordinates of a class.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.CarriedSides
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.OppositeNaming
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.ChosenSummand
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandInfinite
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.NoClosedTrace
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.NoTwins

/-!
# Summands of least coordinates of a class

In a naming of connected least coordinates of a class, of least defect among those with as many
named points, all lifted trace curves are infinite and twins lie in two components of the lift.
So both summands of such a naming, when neither is zero, develop and have infinite lifted classes.

## Main results

* `LowDimensionalTopology.Tower.IsLeastAmong.infinite_traceSetoid`: no closed trace.
* `LowDimensionalTopology.Tower.IsLeastAmong.not_flagSetoid_twin`: no twins in one component.
* `LowDimensionalTopology.Tower.IsLeastAmong.develops_summand`: a summand of least defect develops, with
  infinite lifted classes.
* `LowDimensionalTopology.Tower.IsLeastAmong.develops_summands`: so do both parts of a proper split of
  least defect.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.IsLeastAmong

variable {n : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {x : Fin n × Fin 10 → ℕ} {C : ∀ M : ℕ, State g M → Prop}
  (hx : IsLeastAmong g κ C x) (hκ : IsEdgePlaced g κ)
  (hstable : IsRegluingStable hκ C hx.matching)
  (hcon : g.IsConnectedCoordinates x) (hG : ∀ a : G, a * a = 1 → a = 1)
  (hexact : ∀ c : Fin n × G → Fin 4 → Fin 4 → ZMod 2,
    IsEdgeCocycle (liftGluing g κ hκ.mul_partner) c →
      IsExactCocycle (liftGluing g κ hκ.mul_partner) c)
  (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
include hx hκ hstable hcon hG hexact hint

/-- **No trace closes up in the lift of a naming of least defect.** -/
theorem infinite_traceSetoid {N : Naming g hx.matching} {z : Fin n × Fin 10 → ℕ}
    (hz : N.IsSummand z)
    (hleast : ∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
      Nat.card (CellFlag w) = Nat.card (CellFlag z) → N.defect ≤ M.defect)
    {p : CellFlag (liftCoordinates G x) × ℕ} (hp : (N.lift hκ.mul_partner).IsTrace p.1 p.2) :
    {q | (N.lift hκ.mul_partner).traceSetoid p q}.Infinite :=
  Naming.infinite_traceSetoid_of_same hκ.mul_partner
    (isExactSurface_lift hκ.mul_partner hx.matching hx.develops)
    (isFlipSimplyConnected_lift hκ hx.develops) (hx.infinite_class_lift hκ hG hcon) hexact
    (fun _ _ _ hf hin hf₂ =>
      hx.sameSides_of_isLeastSide hκ hstable hcon hG hexact hint hin hf₂ hf)
    hx.compatible (fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one) hz hleast hp

/-- **Twins lie in two components of the lift**, when all lifted trace curves are infinite. -/
theorem not_flagSetoid_twin (N : Naming g hx.matching)
    (hinf : ∀ p, (N.lift hκ.mul_partner).IsTrace p.1 p.2 →
      {q | (N.lift hκ.mul_partner).traceSetoid p q}.Infinite)
    (p : CellFlag (liftCoordinates G x) × ℕ) (hp : (N.lift hκ.mul_partner).IsTrace p.1 p.2) :
    ¬flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hx.matching))
      ((N.lift hκ.mul_partner).twin p).1 p.1 := fun hflag => by
  obtain ⟨u, hu⟩ := hx.exists_isVertexColour
  obtain ⟨V, hV⟩ := N.exists_traceBand hκ hG hu hexact
    (isExactSurface_lift hκ.mul_partner hx.matching hx.develops)
    (isFlipSimplyConnected_lift hκ hx.develops) hinf hp hflag
  obtain ⟨U, hpatch, hjump, hfold, hboundary, htwins⟩ := hV.exists_below hp
  have hp₀ : N.IsTrace (flagBelow p.1) p.2 := (N.isTrace_lift hκ.mul_partner _ _).1 hp
  obtain ⟨R, hcopy, hmem, hT, hsum⟩ := N.exists_regluing_of_band hκ.mul_partner hu hinf
    (p₀ := (flagBelow p.1, p.2)) hp₀ hpatch hjump hfold hboundary htwins
  have hkept : ∃ r, N.IsRegion r.1 r.2 ∧ R.mem false r = true := by
    obtain ⟨i, hi⟩ : ∃ i, U (traceSide (flagBelow p.1, p.2) i) = false := by
      have h := (jumpsIn_iff U (flagBelow p.1, p.2) true).1
        ((hjump (flagBelow p.1, p.2) hp₀).2 (Or.inl (Setoid.refl' _ _)))
      cases e : U (traceSide (flagBelow p.1, p.2) true)
      · exact ⟨true, e⟩
      · exact ⟨false, by simpa [e] using h.symm⟩
    exact ⟨_, N.isRegion_traceSide (p := (flagBelow p.1, p.2)) hp₀ i, by rw [hmem, hi]; rfl⟩
  obtain ⟨e, he⟩ := Naming.Regluing.exists_isPairing R
  obtain ⟨hle, hlt⟩ := hx.card_le_node hκ hstable hcon hG hint hu R he hT hkept
  have hnone : ∀ φ, R.mem false (φ, flagHeight N.point φ) = true := fun φ => by
    rw [hmem]
    by_contra hU
    have hpos : 0 < Nat.card {φ : CellFlag x // U (φ, flagHeight N.point φ) = true} :=
      Nat.card_pos_iff.2 ⟨⟨φ, by simpa using hU⟩, inferInstance⟩
    omega
  obtain ⟨q, hq, hqc⟩ := Naming.exists_crossesSide_of_infinite (N := N.lift hκ.mul_partner) hp
    (hinf p hp)
  have hq' : N.traceSetoid (flagBelow p.1, p.2) (flagBelow q.1, q.2) :=
    Naming.traceSetoid_below hq
  have hc' : CrossesSide (flagBelow q.1) N.arc N.point q.2 :=
    (N.crossesSide_lift hκ.mul_partner 1 2 q.1 q.2).1 hqc
  have hjq : jumpsIn (R.mem false) (flagBelow q.1, q.2) := by
    have h := (hjump (flagBelow q.1, q.2) (Naming.isTrace_of_crossesSide (a := 1) (b := 2) hc')).2
      (Or.inl hq')
    intro e
    rw [hmem, hmem] at e
    exact h (Bool.not_inj e)
  obtain ⟨m, hm⟩ := Naming.Regluing.exists_inColumn_of_jump (q := (flagBelow q.1, q.2)) R hcopy
    hnone hc' hjq he
  have := hlt ⟨m, hm⟩
  omega

/-- **A summand of least defect among those of its size develops**, and when it is not the whole
all its lifted classes are infinite. -/
theorem develops_summand {N : Naming g hx.matching} {z : Fin n × Fin 10 → ℕ} (hz : N.IsSummand z)
    (hgz : ∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b))
    (hleast : ∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
      Nat.card (CellFlag w) = Nat.card (CellFlag z) → N.defect ≤ M.defect) :
    FlagMove.Develops (endPerm z) (sidePerm z) (g.sheetPerm hgz)
        (fun φ => κ (φ.tetrahedron, φ.face)) ∧
      (z ≤ x → z ≠ x → ∀ ψ, {ψ' | flagSetoid (endPerm (liftCoordinates G z))
        (sidePerm (liftCoordinates G z))
        ((liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hgz))
          ψ ψ'}.Infinite) := by
  have hinf := fun p hp =>
    hx.infinite_traceSetoid hκ hstable hcon hG hexact hint hz hleast (p := p) hp
  refine ⟨Naming.develops_summand hκ.mul_partner hz hgz hexact hx.develops
    (hx.not_flagSetoid_twin hκ hstable hcon hG hexact hint N hinf) hinf, fun hzx hne ψ => ?_⟩
  have hrest : z + (x - z) = x := funext fun i => Nat.add_sub_cancel' (hzx i)
  exact Naming.infinite_class_lift_summand hz hgz hκ.mul_partner
    (hcon.isConnected hx.compatible
      (fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one) hx.matching)
    (hz.exists_piece_eq_false hrest fun e => hne (by rw [e, add_zero] at hrest; exact hrest))
    hinf ψ

/-- **Both parts of a proper split of least defect develop with infinite lifted classes.** -/
theorem develops_summands {N : Naming g hx.matching} {z : Fin n × Fin 10 → ℕ} (hz : N.IsSummand z)
    (hzx : z ≤ x) (hz0 : z ≠ 0) (hne : z ≠ x)
    (hgz : ∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b))
    (hleast : ∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
      0 < Nat.card (CellFlag w) → Nat.card (CellFlag w) < Nat.card (CellFlag x) →
        N.defect ≤ M.defect) :
    ∀ y, y = z ∨ y = x - z →
      ∃ hgy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b),
        FlagMove.Develops (endPerm y) (sidePerm y) (g.sheetPerm hgy)
            (fun φ => κ (φ.tetrahedron, φ.face)) ∧
          ∀ ψ, {ψ' | flagSetoid (endPerm (liftCoordinates G y)) (sidePerm (liftCoordinates G y))
            ((liftGluing g κ hκ.mul_partner).sheetPerm (lift_matching hκ.mul_partner hgy))
              ψ ψ'}.Infinite := by
  have hrest : z + (x - z) = x := funext fun i => Nat.add_sub_cancel' (hzx i)
  have hr0 : x - z ≠ 0 := fun e => hne (by rw [e, add_zero] at hrest; exact hrest)
  have hsum := card_cellFlag_add z (x - z)
  rw [hrest] at hsum
  have hpos : ∀ {y}, y ≤ x → y ≠ 0 → 0 < Nat.card (CellFlag y) := fun hy hy0 =>
    Nat.card_pos_iff.2 ⟨nonempty_cellFlag (hx.compatible.mono hy) hy0, inferInstance⟩
  have hz' := hpos hzx hz0
  have hr' := hpos (y := x - z) (fun i => Nat.sub_le (x i) (z i)) hr0
  have hgr : ∀ f b, arcSum (x - z) f b = arcSum (x - z) (g.partner f) (g.vertexMap f b) :=
    fun f b => by
      have h := hx.matching f b
      rw [← hrest, arcSum_add, arcSum_add, hgz f b] at h
      omega
  rintro y (rfl | rfl)
  · have h := hx.develops_summand hκ hstable hcon hG hexact hint hz hgz fun M w hw e =>
      hleast M w hw (by omega) (by omega)
    exact ⟨hgz, h.1, h.2 hzx hne⟩
  · have h := hx.develops_summand hκ hstable hcon hG hexact hint
      (isSummand_oppositeNaming hz hzx) hgr fun M w hw e => by
        rw [defect_oppositeNaming]
        exact hleast M w hw (by omega) (by omega)
    refine ⟨hgr, h.1, h.2 (fun i => Nat.sub_le (x i) (z i)) fun e => hz0 (funext fun i => ?_)⟩
    rw [e] at hrest
    exact Nat.add_eq_right.1 (congrFun hrest i)

end LowDimensionalTopology.Tower.IsLeastAmong
