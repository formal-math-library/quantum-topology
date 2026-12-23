import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanInvariance

/-!
# Kauffman polynomials of link types

Kauffman's `Λ`, corrected by the writhe, is the same on all diagrams of a link, by the
Reidemeister theorem, and so gives a Kauffman polynomial. Homomorphisms carry Dubrovnik
polynomials to Dubrovnik polynomials.
-/

noncomputable section

namespace Canon

/-- A homomorphism of the values carries a Dubrovnik polynomial to one. -/
theorem IsDubrovnikPolynomial.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {b : Rˣ}
    {z : R} {Φ : UnorientedDiagram → R} (h : IsDubrovnikPolynomial b z Φ) :
    IsDubrovnikPolynomial (Units.map f.toMonoidHom b) (f z) fun D => f (Φ D) where
  circle := by simp [h.circle]
  invariant D D' hD hD' he := congrArg f (h.invariant D D' hD hD' he)
  curl D D' c s e hD hD' hk he := by
    rw [h.curl D D' c s e hD hD' hk he, map_mul]
    congr 1
    split_ifs
    · rfl
    · rw [← map_inv]; rfl
  eq_zero_of_not_isPlanar D hD := by simp [h.eq_zero_of_not_isPlanar D hD]
  eq_zero_of_numComponents_eq_zero D hD := by
    simp [h.eq_zero_of_numComponents_eq_zero D hD]
  skein D hD c := by rw [← map_sub, h.skein D hD c, map_mul, map_sub]
  split_circle D hD hD0 := by
    rw [← map_sub, ← map_mul, h.split_circle D hD hD0, map_mul, map_sub, ← map_inv]
    rfl

/-- Kauffman's `Λ` gives a Kauffman polynomial of links. -/
theorem exists_isKauffmanPolynomial {R : Type*} [CommRing R] {a : Rˣ} {z : R}
    {Φ : UnorientedDiagram → R} (hΦ : IsKauffmanLambda a z Φ) :
    ∃ F, IsKauffmanPolynomial a z F := by
  choose D hD using Link.exists_represents
  have key : ∀ {L L' : Link} {E E' : LinkDiagram}, E.Represents L → E'.Represents L' →
      L.IsIsotopic L' → (↑(a ^ (-E.writhe)) : R) * Φ E.toUnorientedDiagram =
        (↑(a ^ (-E'.writhe)) : R) * Φ E'.toUnorientedDiagram :=
    fun h h' hL => hΦ.toIsRegularInvariant.zpow_neg_writhe_mul_eq (h.reidemeisterEquiv h' hL)
  let F : LinkType → R := Quotient.lift
    (fun L => (↑(a ^ (-(D L).writhe)) : R) * Φ (D L).toUnorientedDiagram)
    fun L L' h => key (hD L) (hD L') h
  exact ⟨fun T => F (Subtype.val T), Φ, hΦ,
    fun L _ E hE => key (hD L) hE (Link.isIsotopic_refl L)⟩

end Canon
