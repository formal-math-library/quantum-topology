import Canon.Other.Proofs.KnotPolynomial.Conway
import Canon.Other.Proofs.KnotPolynomial.Homfly
import Canon.Other.Proofs.KnotPolynomial.Kauffman
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketModel

/-!
# Changes of the parameters of skein invariants

Homomorphisms of rings carry HOMFLY-PT invariants and Kauffman's invariants to such invariants.
The Conway polynomial in the variable of the Alexander polynomial is a HOMFLY-PT invariant, and
the bracket is a Kauffman invariant.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A homomorphism of the values carries a HOMFLY-PT invariant to one. -/
theorem IsHomflyInvariant.map (f : R →+* S) {v : Rˣ} {z : R} {P : NonemptyLinkType → R}
    (h : IsHomflyInvariant v z P) :
    IsHomflyInvariant (Units.map f.toMonoidHom v) (f z) fun T => f (P T) where
  unknot L hL hu := by rw [h.unknot L hL hu, map_one]
  skein Lp Lm L₀ hp hm h₀ ht := by simpa using congrArg f (h.skein Lp Lm L₀ hp hm h₀ ht)

/-- A homomorphism of the values carries Kauffman's `Λ` to one. -/
theorem IsKauffmanLambda.map (f : R →+* S) {a : Rˣ} {z : R} {Φ : UnorientedDiagram → R}
    (h : IsKauffmanLambda a z Φ) :
    IsKauffmanLambda (Units.map f.toMonoidHom a) (f z) fun D => f (Φ D) where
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
  skein D hD c := by rw [← map_add, h.skein D hD c, map_mul, map_add]

/-- In the variable of the Alexander polynomial the Conway polynomial is a HOMFLY-PT invariant
with `v = 1`. -/
theorem IsConwayInvariant.isHomflyInvariant {N : NonemptyLinkType → Polynomial ℤ}
    (h : IsConwayInvariant N) :
    IsHomflyInvariant (1 : (LaurentPolynomial ℤ)ˣ) (T 1 - T (-1))
      fun L => conwayToAlexander (N L) where
  unknot L hL hu := by rw [h.unknot L hL hu, map_one]
  skein Lp Lm L₀ hp hm h₀ ht := by
    have hX : conwayToAlexander Polynomial.X = T 1 - T (-1) := Polynomial.aeval_X _
    simpa [hX] using congrArg conwayToAlexander (h.skein Lp Lm L₀ hp hm h₀ ht)

open UnorientedDiagram in
/-- The bracket of nonempty classical diagrams is Kauffman's `Λ` with `a = -A³` and
`z = A + A⁻¹`. -/
theorem isKauffmanLambda_classicalBracket :
    IsKauffmanLambda curlFactor (T 1 + T (-1)) classicalBracket where
  circle := by rw [classicalBracket_circles one_ne_zero, Nat.sub_self, pow_zero]
  invariant _ _ h h' hr := classicalBracket_eq_of_regularEquiv h h' (.of_move h h' hr)
  curl _ _ _ _ _ h h' hk he := IsKink.classicalBracket_eq h h' hk he
  eq_zero_of_not_isPlanar _ h := classicalBracket_eq_zero fun h' => h h'.1
  eq_zero_of_numComponents_eq_zero _ h := classicalBracket_eq_zero fun h' => h'.2 h
  skein D hD c := by
    obtain ⟨h₁, h₂⟩ := classicalBracket_skein hD c
    rw [h₁, h₂]
    ring

end Canon
