import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketRecursion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanUniqueness
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.UnlinkTriple
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.LinkTypes

/-!
# The polynomial `Q` is Kauffman's invariant with `a = 1`

With `a = 1` Kauffman's `Λ` is unchanged by all three moves, so it is a function of the types of
links without orientation and is a `Q` invariant. Conversely the skein relation, with the
quadruples of trivial links, makes every `Q` invariant agree with it if `z` is not a zero divisor.
-/

noncomputable section

namespace Canon

open KnotExample
open UnorientedDiagram (circles)

variable {R : Type*} [CommRing R] {z : R} {Φ : UnorientedDiagram → R}

/-- With curl factor `1` a regular isotopy invariant is unchanged by all three moves. -/
theorem IsRegularInvariant.eq_of_reidemeisterEquiv (hΦ : IsRegularInvariant (1 : Rˣ) Φ)
    {D D' : UnorientedDiagram} (h : D.ReidemeisterEquiv D') : Φ D = Φ D' := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel E E' r =>
    rcases r with r | ⟨E₁, E₂, h₁, h₂, p₁, p₂, r⟩
    · exact hΦ.eq_of_isIso r
    have move : ∀ {A B : UnorientedDiagram}, A.IsPlanar → B.IsPlanar →
        (A.IsReidemeisterOne B ∨ A.IsReidemeisterTwo B ∨ A.IsReidemeisterThree B) → Φ A = Φ B := by
      intro A B pA pB r
      rcases r with ⟨c, s, e, hk, he⟩ | r
      · rw [hΦ.curl A B c s e pA pB hk he]
        simp
      · exact hΦ.regular A B pA pB (.rel _ _ (Or.inr ⟨A, B, UnorientedDiagram.isIso_refl _,
          UnorientedDiagram.isIso_refl _, pA, pB, Or.inl r⟩))
    rw [hΦ.eq_of_isIso h₁, hΦ.eq_of_isIso h₂]
    exact r.elim (move p₁ p₂) fun r => (move p₂ p₁ r).symm

/-- A curl beside circles gives a skein quadruple of trivial links. -/
theorem Link.isSkeinQuadruple_unlink (n : ℕ) :
    (Link.unlink (n + 1)).IsSkeinQuadruple (Link.unlink (n + 1)) (Link.unlink (n + 2))
      (Link.unlink (n + 1)) := by
  let c : Fin (curlBesideCircles n).mirror.numCrossings := (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  have hsw : ((curlBesideCircles n).mirror.toUnorientedDiagram.switchCrossing c).IsIso
      (curlBesideCircles n).toUnorientedDiagram :=
    ((curlBesideCircles n).mirror.toUnorientedDiagram_switchCrossing c).symm.trans
      (mirror_curlBesideCircles_switchCrossing_isIso n).toUnoriented
  have hsm : ∀ b, ((curlBesideCircles n).mirror.toUnorientedDiagram.smooth c b).IsIso
      (circles (if b then n + 1 else n + 2)) := fun b => by
    refine ⟨?_, Equiv.refl _, fun i => i.elim0, fun x => x.1.elim0⟩
    show n + (curlBesideCircles 0).mirror.toUnorientedDiagram.loopsAt
      (⟨0, Nat.zero_lt_one⟩ : Fin 1) b = if b then n + 1 else n + 2
    cases b
    · rw [show (curlBesideCircles 0).mirror.toUnorientedDiagram.loopsAt
        (⟨0, Nat.zero_lt_one⟩ : Fin 1) false = 2 by decide]
      rfl
    · rw [show (curlBesideCircles 0).mirror.toUnorientedDiagram.loopsAt
        (⟨0, Nat.zero_lt_one⟩ : Fin 1) true = 1 by decide]
      rfl
  have hsmooth : ∀ b, ((curlBesideCircles n).mirror.toUnorientedDiagram.smooth c b).Represents
      (unlink (if b then n + 1 else n + 2)) := fun b =>
    UnorientedDiagram.Represents.of_linkDiagram
      (circles_isProjectionOf_unlink _).represents (hsm b).symm
  exact ⟨_, c, .of_linkDiagram ⟨_, unlink_isIsotopic_mirror_curlBesideUnlink n,
      (curlBesideCircles_isProjectionOf n).mirror⟩
      (UnorientedDiagram.isIso_refl _),
    .of_linkDiagram ⟨_, unlink_isIsotopic_curlBesideUnlink n, curlBesideCircles_isProjectionOf n⟩
      hsw.symm,
    hsmooth false, hsmooth true⟩

/-- Kauffman's `Λ` at `a = 1` is a `Q` invariant. -/
theorem IsKauffmanLambda.exists_isQInvariant (hΦ : IsKauffmanLambda (1 : Rˣ) z Φ) :
    ∃ Q, IsQInvariant z Q := by
  choose D hD using Link.exists_represents
  have hD' : ∀ L, (D L).toUnorientedDiagram.Represents L := fun L =>
    .of_linkDiagram (hD L) (UnorientedDiagram.isIso_refl _)
  let f : Quotient Link.unorientedIsotopySetoid → R := Quotient.lift
    (fun L => Φ (D L).toUnorientedDiagram) fun L L' h =>
      hΦ.eq_of_reidemeisterEquiv ((hD' L).reidemeisterEquiv (hD' L') h)
  have hf : ∀ {L : Link} {E : UnorientedDiagram}, E.Represents L →
      f (Quotient.mk _ L) = Φ E := fun {L} _ hE =>
    hΦ.eq_of_reidemeisterEquiv ((hD' L).reidemeisterEquiv hE (Link.isIsotopicUnoriented_refl L))
  refine ⟨fun T => f (Subtype.val T), fun L h hL => ?_, fun L₁ L₂ LA LB h₁ h₂ hA hB hq => ?_⟩
  · show f (Quotient.mk _ L) = 1
    rw [hf (E := circles 1) (.of_linkDiagram (represents_circles_of_isUnknot hL)
      (UnorientedDiagram.isIso_refl _))]
    exact hΦ.circle
  · obtain ⟨E, c, r₁, r₂, rA, rB⟩ := hq
    show f (Quotient.mk _ L₁) + f (Quotient.mk _ L₂) =
      z * (f (Quotient.mk _ LA) + f (Quotient.mk _ LB))
    rw [hf r₁, hf r₂, hf rA, hf rB]
    exact hΦ.skein E r₁.isPlanar c

/-- If `z` is not a zero divisor, a `Q` invariant of a link is `Λ` at `a = 1` of its diagrams. -/
theorem IsQInvariant.eq_kauffmanLambda (hz : IsLeftRegular z)
    {Q : NonemptyUnorientedLinkType → R} (hQ : IsQInvariant z Q)
    (hΦ : IsKauffmanLambda (1 : Rˣ) z Φ) {L : Link} (hL : L.numComponents ≠ 0)
    {D : UnorientedDiagram} (hD : D.Represents L) : Q (.of L hL) = Φ D := by
  have hof : ∀ {L L' : Link} (h : L.numComponents ≠ 0) (h' : L'.numComponents ≠ 0),
      L.IsIsotopicUnoriented L' → Q (.of L h) = Q (.of L' h') := fun h h' e =>
    congrArg Q (Subtype.ext (Quotient.sound e))
  have hval : ∀ n, Q (.of (Link.unlink (n + 1)) (Nat.succ_ne_zero n)) = Φ (circles (n + 1)) := by
    intro n
    induction n with
    | zero =>
      refine (hQ.unknot _ _ ?_).trans hΦ.circle.symm
      exact Link.isIsotopicUnoriented_refl _
    | succ n ih =>
      have h := hQ.skein _ _ _ _ (Nat.succ_ne_zero n) (Nat.succ_ne_zero n) (Nat.succ_ne_zero _)
        (Nat.succ_ne_zero n) (Link.isSkeinQuadruple_unlink n)
      have h' := hΦ.add_inv_mul_apply_circles n
      simp only [Units.val_one, inv_one] at h'
      rw [ih] at h
      refine hz ?_
      show z * Q _ = z * Φ (circles (n + 2))
      linear_combination h' - h
  refine hD.skein_induction_link (P := fun D L => ∀ hL, Q (.of L hL) = Φ D)
    (fun D D' L e h hL => ?_) (fun D L L' e h hL => ?_) (fun D L hD hu hL => ?_)
    (fun D L c hD hsw hsm hL => ?_) hL
  · rw [h hL, hΦ.eq_of_isIso e]
  · have hL' : L.numComponents ≠ 0 := e.numComponents_eq.trans_ne hL
    rw [← hof hL' hL e, h hL']
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hL
    have hu' : L.IsIsotopicUnoriented (Link.unlink (m + 1)) := by
      have hu'' := hu.isIsotopic_unlink.isIsotopicUnoriented
      rwa [hm] at hu''
    rw [hof hL (Nat.succ_ne_zero m) hu', hval m]
    exact (hΦ.eq_of_reidemeisterEquiv (hD.reidemeisterEquiv (D' := circles (m + 1))
      (.of_linkDiagram (circles_isProjectionOf_unlink _).represents
        (UnorientedDiagram.isIso_refl _)) hu')).symm
  · have hne : ∀ {E : UnorientedDiagram} {M : Link}, E.Represents M → E.numCrossings ≠ 0 ∨
        E.numFreeCircles ≠ 0 → M.numComponents ≠ 0 := fun hE h =>
      hE.numComponents_eq ▸ (UnorientedDiagram.numComponents_ne_zero_iff _).2 h
    obtain ⟨L₂, r₂, e₂⟩ := hsw
    obtain ⟨LA, rA, eA⟩ := hsm false
    obtain ⟨LB, rB, eB⟩ := hsm true
    have h₂ := hne r₂ (Or.inl (Fin.pos c).ne')
    have hA := hne rA (D.smooth_numCrossings_ne_zero_or c false)
    have hB := hne rB (D.smooth_numCrossings_ne_zero_or c true)
    have h := hQ.skein L L₂ LA LB hL h₂ hA hB ⟨D, c, hD, r₂, rA, rB⟩
    rw [e₂ h₂, eA hA, eB hB] at h
    linear_combination h - hΦ.skein D hD.isPlanar c

end Canon
