/-
A least split of least coordinates has no returning colour.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.CarriedSummands
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.PeriodicExchange

/-!
# No returning colour in a least split

In a proper split of least defect of connected least coordinates of a class the lifted trace
curves are infinite and twins lie apart, so when the translations that keep a lifted component
commute the lift has periodic walls.  Then no sheet has a returning colour, as the exchange along
it would give a proper split of smaller defect.

## Main results

* `LowDimensionalTopology.Tower.IsLeastAmong.not_isReturning`: **no sheet of a least split returns**.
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

/-- **No sheet of a least split has a returning colour.** -/
theorem not_isReturning {N : Naming g hx.matching} {z : Fin n × Fin 10 → ℕ} (hz : N.IsSummand z)
    (hzx : z ≤ x) (hz0 : z ≠ 0) (hne : z ≠ x)
    (hleast : ∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
      0 < Nat.card (CellFlag w) → Nat.card (CellFlag w) < Nat.card (CellFlag x) →
        N.defect ≤ M.defect)
    (hcomm : ∀ (ψ : CellFlag (liftCoordinates G x)) (a b : G),
      Carried.wallSetoid hx.matching hκ.mul_partner ψ (translate a ψ) →
      Carried.wallSetoid hx.matching hκ.mul_partner ψ (translate b ψ) → Commute a b)
    {p : CellFlag (liftCoordinates G x) × ℕ} (hp : (N.lift hκ.mul_partner).IsTrace p.1 p.2)
    {col : Quotient (N.lift hκ.mul_partner).cellSetoid → ZMod 2} {h : ZMod 2} :
    ¬ Carried.IsReturning N hκ.mul_partner (traceSide p true) col h := fun hR => by
  have hrest : z + (x - z) = x := funext fun i => Nat.add_sub_cancel' (hzx i)
  have hr0 : x - z ≠ 0 := fun e => hne (by rw [e, add_zero] at hrest; exact hrest)
  have hpos : ∀ {y}, y ≤ x → y ≠ 0 → 0 < Nat.card (CellFlag y) := fun hy hy0 =>
    Nat.card_pos_iff.2 ⟨nonempty_cellFlag (hx.compatible.mono hy) hy0, inferInstance⟩
  have hz' := hpos hzx hz0
  have hr' := hpos (y := x - z) (fun i => Nat.sub_le (x i) (z i)) hr0
  have hsum := card_cellFlag_add z (x - z)
  rw [hrest] at hsum
  have hinf := fun q hq => hx.infinite_traceSetoid hκ hstable hcon hG hexact hint hz
    (fun M w hw e => hleast M w hw (by omega) (by omega)) (p := q) hq
  have hP : Carried.IsPeriodicWalls N hκ.mul_partner :=
    { placed := hκ
      noInvolution := hG
      surface := isExactSurface_lift hκ.mul_partner hx.matching hx.develops
      simplyConnected := isFlipSimplyConnected_lift hκ hx.develops
      infinite := hinf
      twins := hx.not_flagSetoid_twin hκ hstable hcon hG hexact hint N hinf
      commute := hcomm }
  obtain ⟨M, hM, ⟨φ, hφ⟩, χ, hχ⟩ := Carried.exists_exchange_of_returning hP hexact hp hR
  obtain ⟨w, -, hw, -⟩ := M.exists_isSummand hx.compatible
    fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one
  have hcard : Nat.card {φ : CellFlag x // M.point φ = true} = Nat.card (CellFlag w) :=
    hw.card_names 2
  refine absurd hM (not_lt.2 (hleast M w hw ?_ ?_))
  · exact hcard ▸ Nat.card_pos_iff.2 ⟨⟨⟨φ, hφ⟩⟩, inferInstance⟩
  · exact hcard ▸ Finite.card_subtype_lt (x := χ) (by simp [hχ])

end LowDimensionalTopology.Tower.IsLeastAmong
