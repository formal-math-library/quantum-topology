import Canon.NumberTheory.Automorphic.Generic
import Canon.NumberTheory.NumberField.Ideal.Splitting

open Polynomial IsDedekindDomain NumberField

namespace Ideal

variable {T : Type*} [CommRing T] (𝔪 : Ideal T) {k : Type*} [Field k]

/-- `𝔪 ⊂ T` is a (decomposed) generic maximal ideal at a place `v` with residue field of
cardinality `q = q_v`, for the embedding `ι : T/𝔪 ↪ k` into an algebraically closed field `k`
(`𝔽̄_ℓ` in the source) and the Hecke operators `t i = T_{i,v} ∈ T`: `𝔪` is maximal and the roots
`α_1, …, α_n` of the Hecke polynomial `heckePolynomial n q`, whose coefficients are the images
under `ι` of the `t i` reduced modulo `𝔪`, satisfy `α_a / α_b ∉ {1, q}` for all `a ≠ b`: the
roots are pairwise distinct, and `α_a ≠ q α_b` for `α_a ≠ α_b`. Via Caraiani–Scholze,
Theorem 6.3.1, which relates these roots to `ρ_𝔪(Frob_v)`, this is the source's condition
(Definition 1.9, Definition 6.2.1), read on the Hecke side.
See more: A. Caraiani, P. Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, Definition 1.9 (arXiv:1511.02418v1, where Definition 1.9 is "decomposed generic" for
`ρ`).
Catalogue: nt-def-generic-maximal-ideal. -/
def IsDecomposedGenericAt [IsAlgClosed k] (ι : T ⧸ 𝔪 →+* k) (n q : ℕ) (t : ℕ → T) : Prop :=
  let P : k[X] := heckePolynomial n q fun i => ι (Ideal.Quotient.mk 𝔪 (t i))
  P.roots.Nodup ∧ (∀ x ∈ P.roots, ∀ y ∈ P.roots, x ≠ y → x ≠ (q : k) * y) ∧ 𝔪.IsMaximal

/-- `𝔪 ⊂ T` is (decomposed) generic at the rational prime `p`, for a number field `F`, the
embedding `ι : T/𝔪 ↪ k` and Hecke operators `t v i = T_{i,v} ∈ T` at the finite places `v` of `F`:
`p` is a prime different from the characteristic `ℓ` of `k`, it splits completely in `F`, and `𝔪` is
decomposed generic (`Ideal.IsDecomposedGenericAt`) at each of the `[F : ℚ]` places `v ∣ p`. As `p`
splits completely, `q_v = |𝓞_F / v|` is `p` at these places, and the condition on the roots of each
Hecke polynomial reads `α_a / α_b ∉ {1, p}`. That the Galois representation of `𝔪` is unramified
above `p` has no counterpart here: it is so wherever the Hecke operators at `p` act, which is for the
user to see to.
See more: caraiani-scholze-generic-part (arXiv:1511.02418v1), Theorem 1.1 and Definition 1.9.
Catalogue: nt-def-generic-maximal-ideal. -/
def IsDecomposedGenericAbove [IsAlgClosed k] (F : Type*) [Field F] [NumberField F]
    (ι : T ⧸ 𝔪 →+* k) (n p : ℕ) (t : HeightOneSpectrum (𝓞 F) → ℕ → T) : Prop :=
  p.Prime ∧ (p : k) ≠ 0 ∧ (span {(p : ℤ)}).SplitsCompletelyIn (𝓞 F) ∧
    ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal →
      𝔪.IsDecomposedGenericAt ι n (Nat.card (𝓞 F ⧸ v.asIdeal)) (t v)

end Ideal
