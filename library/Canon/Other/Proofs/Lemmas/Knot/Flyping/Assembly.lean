import Canon.Other.Proofs.Lemmas.Knot.Flyping.MirrorCode
import Canon.Other.Proofs.Lemmas.Knot.Flyping.MirrorSystems
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Phase0
import Canon.Other.Proofs.Lemmas.Knot.Flyping.StateCode
import Canon.Other.Proofs.Lemmas.Knot.Flyping.TheoremP
import Canon.Other.Proofs.Lemmas.Knot.FlypeInvariance

/-!
# Two states of maximal excess that are mirror images

A state of the frame of one code and a state of the mirrored frame of another, both without
bands, with two endpoints for each crossing and of maximal excess, show that the codes are
flype-related when their chains correspond but for the sides of the arcs.

## Main results

* `Canon.Flyping.flypeEquiv_of_mirroredStates`
-/

namespace Canon.Flyping

open UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- **Mirrored states.** Two codes are flype-related when a state of the first and a state of the
mirrored second, both of maximal excess, without bands and with two endpoints for each crossing,
have chains that correspond but for the sides of the arcs. -/
theorem flypeEquiv_of_mirroredStates (h : D.IsAlternating) (h' : D'.IsAlternating)
    (hp : D.IsPlanar) (hp' : D'.IsPlanar) (hc : D.IsConnected) (hc' : D'.IsConnected)
    (h₀ : D.numFreeCircles = 0) (h₀' : D'.numFreeCircles = 0) (hn : 0 < D.numCrossings)
    (hn' : 0 < D'.numCrossings) (hr : D.IsReduced) (hr' : D'.IsReduced)
    (S : State (Frame.ofDiagram h)) (S' : State (Frame.ofDiagram h').mirror)
    (hS : S.IsNonCrossing) (hS' : S'.IsNonCrossing) (hb : ∀ c, S.band c = false)
    (hb' : ∀ c, S'.band c = false)
    (he : ((Frame.ofDiagram h).numBlack : ℤ) - 1 ≤ S.excess)
    (he' : ((Frame.ofDiagram h').numWhite : ℤ) - 1 ≤ S'.excess)
    (hk : Nat.card S.Endpoint = 2 * D.numCrossings)
    (hk' : Nat.card S'.Endpoint = 2 * D'.numCrossings)
    (ψ : {x // S.IsSystemHalf x = true} ≃ {x // S'.IsSystemHalf x = true})
    (hturn : ∀ x, ψ (S.toArcSystem.chain.turn x) = S'.toArcSystem.chain.turn (ψ x))
    (hlink : ∀ x, ψ (S.toArcSystem.chain.link x) = S'.toArcSystem.chain.link (ψ x))
    (hacross : ∀ x, ψ (S.toArcSystem.chain.turn (S.toArcSystem.chain.across x)) =
      S'.toArcSystem.chain.across (ψ x)) : D.FlypeEquiv D' := by
  have hF : (Frame.ofDiagram h).IsSpherical := isSpherical_ofDiagram h hp hc hn
  have hF' : (Frame.ofDiagram h').mirror.IsSpherical :=
    (isSpherical_ofDiagram h' hp' hc' hn').mirror
  have hFr : (Frame.ofDiagram h).IsReduced := isReduced_ofDiagram h hp hr
  have hFr' : (Frame.ofDiagram h').mirror.IsReduced := (isReduced_ofDiagram h' hp' hr').mirror
  have hiso : D.IsIso (Frame.ofDiagram h).code := isIso_code_ofDiagram h h₀
  have hiso' : D'.mirror.IsIso (Frame.ofDiagram h').mirror.code :=
    (isIso_code_ofDiagram h' h₀').mirror.trans (Frame.isIso_code_mirror _).symm
  obtain ⟨-, -, -, hPl, hRd, -⟩ := FlypeEquiv.invariants (.rel _ _ (.inl hiso))
  obtain ⟨-, -, -, hPl', hRd', -⟩ := FlypeEquiv.invariants (.rel _ _ (.inl hiso'))
  have hCn := FlypeEquiv.isConnected_iff (.rel _ _ (.inl hiso))
  have hCn' := FlypeEquiv.isConnected_iff (.rel _ _ (.inl hiso'))
  rw [← Frame.numBlack_mirror] at he'
  obtain ⟨A, _, G, hG⟩ := S.exists_isCodeFrame hF hFr hS he
  obtain ⟨A', _, G', hG'⟩ := S'.exists_isCodeFrame hF' hFr' hS' he'
  have e₁ : D.FlypeEquiv G.code := .trans _ _ _ (.rel _ _ (.inl hiso)) (.symm _ _
    (S.flypeEquiv_code hF (hPl.1 hp) (hCn.1 hc) (hRd.1 hr) hS he hG))
  have e₂ : D'.mirror.FlypeEquiv G'.code := .trans _ _ _ (.rel _ _ (.inl hiso')) (.symm _ _
    (S'.flypeEquiv_code hF' (hPl'.1 ((D'.isPlanar_rotate_iff _).2 hp'))
      (hCn'.1 (isConnected_mirror_iff.2 hc')) (hRd'.1 (isReduced_mirror_iff.2 hr')) hS' he' hG'))
  obtain ⟨P, _, ⟨V⟩⟩ := S.exists_piecePotential hF hS he
  obtain ⟨P', _, ⟨V'⟩⟩ := S'.exists_piecePotential hF' hS' he'
  obtain ⟨-, -, -, hPl'', -, -⟩ := e₂.invariants
  have e₃ : G'.code.FlypeEquiv G.mirror.code := hG.flypeEquiv_mirror hG'
    (ArcSystem.halfLabel_eq_true V hFr hb (by simpa using hk))
    (ArcSystem.halfLabel_eq_true V' hFr' hb' (by simpa using hk')) ψ hturn hlink hacross
    (hPl''.1 ((D'.isPlanar_rotate_iff _).2 hp'))
    (e₂.isConnected_iff.1 (isConnected_mirror_iff.2 hc'))
  refine UnorientedDiagram.FlypeEquiv.of_mirror ?_
  exact .trans _ _ _ e₁.mirror (.trans _ _ _ (.symm _ _ (.trans _ _ _ e₃
    (.rel _ _ (.inl G.isIso_code_mirror)))) (.symm _ _ e₂))

end Canon.Flyping
