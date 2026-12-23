/-
No twins in one component.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Band
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.BandRegluing
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.LeastColour
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Pairing
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SideHeights
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Turn
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.LiftConnected
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.BandBelow
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingBound
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingInfinite
import Canon.Lemmas.NormalSurfaces.Haken.SummandChoice

/-!
# No twins in one component

When all trace curves of the lift are infinite and a trace shares a component with its twin, a
regluing keeps what lies outside the band between them.  It has as many points as there are flags,
less those inside, so none is inside; then a curve of the band turns back, and a state with as
many crossings is not closed and open, which least coordinates exclude.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.exists_inColumn_of_jump`: kept points force a turn.
* `NormalSurfaces.Haken.IsLeastDeveloping.not_flagSetoid_twin`: twins lie in two components.

This file contains auxiliary lemmas only.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2}

/-- **When every point is kept and a layer ends between arc and point, a chord turns back.** -/
theorem Regluing.exists_inColumn_of_jump (R : N.Regluing u)
    (hcopy : ∀ r, R.mem true r = false)
    (hpoint : ∀ φ, R.mem false (φ, flagHeight N.point φ) = true) {q : CellFlag x × ℕ}
    (hc : CrossesSide q.1 N.arc N.point q.2) (hj : jumpsIn (R.mem false) q) {e : Perm R.Node}
    (he : R.IsPairing e) : ∃ m : R.Node, R.InColumn (flagColumn m.1.2) (e m) := by
  obtain ⟨p, hp, hp'⟩ := R.exists_lastEnds hc hj
  have hkept : ∀ {p : CellFlag x × ℕ}, R.IsLastEnd p → ∃ _ : jumpsIn (R.mem false) p,
      N.IsToward 2 p (presentSide (R.mem false) p) := fun {p} hp => by
    obtain ⟨-, ⟨ℓ, hℓ⟩, -⟩ := id hp
    cases ℓ
    · exact ⟨hℓ, (hp.isToward_presentSide hℓ).2 (hpoint p.1)⟩
    · exact absurd ((hcopy _).trans (hcopy _).symm) hℓ
  obtain ⟨h₁, hs₁⟩ := hkept hp
  obtain ⟨h₂, hs₂⟩ := hkept hp'
  obtain ⟨n, -, -, hn⟩ := he.exists_turn hp hp' h₁ h₂ hs₁ hs₂
  exact ⟨n, hn⟩

end NormalSurfaces.Haken.Naming

namespace NormalSurfaces.Haken

/-- **Twins lie in two components of the lift**, when all lifted trace curves are infinite. -/
theorem IsLeastDeveloping.not_flagSetoid_twin {n : ℕ} {G : Type} [Group G]
    {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G} {x : Fin n × Fin 10 → ℕ}
    (hx : IsLeastDeveloping g κ x) (hκ : IsEdgePlaced g κ) (hcon : g.IsConnectedCoordinates x)
    (hG : ∀ a : G, a * a = 1 → a = 1)
    (hexact : ∀ c : Fin n × G → Fin 4 → Fin 4 → ZMod 2,
      IsEdgeCocycle (liftGluing g κ hκ.mul_partner) c →
        IsExactCocycle (liftGluing g κ hκ.mul_partner) c)
    (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    (N : Naming g hx.matching)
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
  obtain ⟨hle, hlt⟩ := R.card_le_node hx hκ hcon hG hint hu he hT hkept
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

end NormalSurfaces.Haken
