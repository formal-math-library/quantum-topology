/-
Proof of the homeomorphism classification of lens spaces.
-/
import Canon.Bridge.Proofs.Manifold3.LensClassification
import Canon.Manifold3.LensSpace.Statements

/-!
# The homeomorphism classification of lens spaces: proof

Sufficiency is given by the maps of the sphere induced by the identity, by the conjugation of the
second coordinate and by the exchange of the coordinates; necessity is
`Manifold3.LensSpace.modEq_of_homeomorph`.
-/

open Topology

namespace Manifold3.LensSpace

/-- The homeomorphism classification of lens spaces.

Route: a congruence gives a homeomorphism induced by `(z, w) ↦ (z, w)`, `(z, conj w)`, `(w, z)` or
`(conj w, z)` of the sphere, as in the source (`Manifold3.ComplexSphere.exists_homeomorph_of_modEq`,
`Manifold3.ComplexSphere.exists_homeomorph_of_modEq_neg` and
`Manifold3.ComplexSphere.exists_homeomorph_of_mul_modEq_one`).  The converse, which the source takes
from Theorem 11.37, is `Manifold3.LensSpace.modEq_of_homeomorph`.  The theorem of Franz on roots of
unity is needed for two factors only (`Manifold3.LensClassification.modEq_or_modEq_of_norm_eq`).
Departure: simple-homotopy theory is not used: neither the homotopy classification (Theorem 11.35)
nor the torsions of lens spaces (Propositions 11.34 and 11.36) nor Chapman's theorem (Theorem
11.32).  Instead a homeomorphism is taken to be a diffeomorphism
(`Canon.nonempty_diffeomorph_of_homeomorph`).  It carries a core circle to a knot with an open solid
torus as complement, and the equation between roots of unity comes from the Alexander polynomial of
the link of two components that this gives in the sphere
(`Canon.Link.modEq_of_solidTorus_filling`). -/
theorem nonempty_homeomorph_iff_proved (p : ℕ) (hp : 0 < p) (q q' : ℤ)
    (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p : ℤ) q') :
    Nonempty (LensSpace p q ≃ₜ LensSpace p q') ↔
      (q * q' ≡ 1 [ZMOD p] ∨ q * q' ≡ -1 [ZMOD p]) ∨
        (q' ≡ q [ZMOD p] ∨ q' ≡ -q [ZMOD p]) := by
  constructor
  · rintro ⟨h⟩
    rcases modEq_of_homeomorph hp hq hq' h with h | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
  · intro h
    have hf : ∀ r : ℤ, IsQuotientMap (LensSpace.mk p r) := fun r => isQuotientMap_quotient_mk'
    have hζ := Circle.exp_two_pi_div_pow_self p
    have hswap : ∀ r : ℤ, q * r ≡ 1 [ZMOD p] → Nonempty (LensSpace p q ≃ₜ LensSpace p r) :=
      fun r hr => (ComplexSphere.exists_homeomorph_of_mul_modEq_one (hf q) (hf r) hζ
        (mk_eq_mk_iff p q) (mk_eq_mk_iff p r) hr).nonempty
    have hneg : ∀ r s : ℤ, s ≡ -r [ZMOD p] → Nonempty (LensSpace p r ≃ₜ LensSpace p s) :=
      fun r s hrs => (ComplexSphere.exists_homeomorph_of_modEq_neg (hf r) (hf s) hζ
        (mk_eq_mk_iff p r) (mk_eq_mk_iff p s) hrs).nonempty
    rcases h with (h | h) | (h | h)
    · exact hswap q' h
    · obtain ⟨e⟩ := hswap (-q') (by simpa only [mul_neg, neg_neg] using h.neg)
      obtain ⟨e'⟩ := hneg (-q') q' (by simp only [neg_neg]; rfl)
      exact ⟨e.trans e'⟩
    · exact (ComplexSphere.exists_homeomorph_of_modEq (hf q) (hf q') hζ (mk_eq_mk_iff p q)
        (mk_eq_mk_iff p q') h.symm).nonempty
    · exact hneg q q' h

end Manifold3.LensSpace
