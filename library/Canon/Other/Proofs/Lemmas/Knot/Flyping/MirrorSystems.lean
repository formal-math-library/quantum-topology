import Canon.Other.Proofs.Lemmas.Knot.Flyping.ChainExchange
import Canon.Other.Proofs.Lemmas.Knot.Flyping.SystemCode

/-!
# One system of arcs read from both surfaces

A system without bands that has potentials and two endpoints for each crossing has every arc
with ends in its code. So when two such systems on the two surfaces have chains that correspond
but for the sides of their arcs, their codes are mirror images up to flypes.

## Main results

* `Canon.Flyping.ArcSystem.halfLabel_eq_true`
* `Canon.Flyping.ArcSystem.IsCodeFrame.flypeEquiv_mirror`
-/

open Function

namespace Canon.Flyping

namespace ArcChain

variable {H : Type} [Finite H] (c : ArcChain H) {t : H → Bool} (ht : c.IsLabel t)

/-- The link between marked halves is the link, when every half is marked. -/
theorem restrict_link_val (hall : ∀ x, t x = true) (x : {h // t h = true}) :
    ((c.restrict t ht).link x : H) = c.link x.1 := by
  rw [restrict_link]
  exact congrArg Subtype.val (passLink_eq_of_iterate _ _ _ _ _ _ (x := x)
    (y := ⟨c.link x.1, hall _⟩) (n := 1) rfl Nat.one_pos fun j h₁ h₂ => by omega)

end ArcChain

namespace ArcSystem

variable {C C' : Type} [Fintype C] [Fintype C'] {F : Frame C} {F' : Frame C'}
  {S : ArcSystem F} {S' : ArcSystem F'}

/-- Without bands and with two endpoints for each crossing every half is in the code. -/
theorem halfLabel_eq_true {P : Type*} [Fintype P] (V : S.PiecePotential P) (hF : F.IsReduced)
    (hb : ∀ c, S.band c = false) (hn : Nat.card S.Endpoint = 2 * Fintype.card C)
    (x : {h // S.IsSystemHalf h = true}) : halfLabel S.systemArc S.band x.1 = true := by
  classical
  have hend : Nat.card {h // S.IsSystemHalf h = true} = 4 * Fintype.card C := by
    rw [Nat.card_congr (Equiv.subtypeSum (p := fun h => S.IsSystemHalf h = true))]
    simp only [Marks.Endpoint, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin] at hn
    simp [IsSystemHalf, hb]
    omega
  have hmark : Nat.card (S.Marked S.systemArc S.band) = 4 * Fintype.card C := by
    let := Fintype.ofFinite (C × Bool → ZMod 2)
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fun x : S.Marked S.systemArc S.band =>
      S.halfRow x.1.1), Nat.card_sigma]
    simp only [card_halfRow_eq V hF]
    rw [← Finset.mul_sum, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _),
      Nat.card_eq_fintype_card]
  obtain ⟨y, hy⟩ := ((Nat.bijective_iff_injective_and_card
    (Subtype.val : S.Marked S.systemArc S.band → _)).2
    ⟨Subtype.val_injective, hmark.trans hend.symm⟩).2 x
  rw [← hy]
  exact y.2

/-- **Mirrored systems.** When the chains of two systems correspond but for the sides of the
arcs, every arc of both being in the codes, their codes are mirror images up to flypes. -/
theorem IsCodeFrame.flypeEquiv_mirror {A A' : Type} [Fintype A] [Fintype A'] {G : Frame A}
    {G' : Frame A'} (hG : S.IsCodeFrame G) (hG' : S'.IsCodeFrame G')
    (hall : ∀ x : {h // S.IsSystemHalf h = true}, halfLabel S.systemArc S.band x.1 = true)
    (hall' : ∀ x : {h // S'.IsSystemHalf h = true}, halfLabel S'.systemArc S'.band x.1 = true)
    (ψ : {h // S.IsSystemHalf h = true} ≃ {h // S'.IsSystemHalf h = true})
    (hturn : ∀ x, ψ (S.chain.turn x) = S'.chain.turn (ψ x))
    (hlink : ∀ x, ψ (S.chain.link x) = S'.chain.link (ψ x))
    (hacross : ∀ x, ψ (S.chain.turn (S.chain.across x)) = S'.chain.across (ψ x))
    (hp : G'.code.IsPlanar) (hc : G'.code.IsConnected) :
    G'.code.FlypeEquiv G.mirror.code := by
  obtain ⟨e, he⟩ := hG
  obtain ⟨e', he'⟩ := hG'
  let Ψ : S.Marked S.systemArc S.band ≃ S'.Marked S'.systemArc S'.band :=
    (Equiv.subtypeUnivEquiv hall).trans (ψ.trans (Equiv.subtypeUnivEquiv hall').symm)
  obtain ⟨e'', he''⟩ := he.mirror
    (c' := S'.chain.restrict _ (isLabel_halfLabel S'.isArcLabel_systemArc S'.band)) Ψ
    (fun x => Subtype.ext (hturn x.1))
    (fun x => Subtype.ext <|
      (congrArg ψ (S.chain.restrict_link_val (isLabel_halfLabel S.isArcLabel_systemArc S.band)
        hall x)).trans <| (hlink x.1).trans (S'.chain.restrict_link_val _ hall' (Ψ x)).symm)
    fun x => Subtype.ext (hacross x.1)
  exact he'.flypeEquiv he'' hp hc

end ArcSystem

end Canon.Flyping
