import Canon.NumberTheory.ModularForms.Cusps
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Divisors

open Matrix
open scoped MatrixGroups UpperHalfPlane Manifold ContDiff

noncomputable section

namespace ModularCurve

/-- The open modular curve `Y(Γ) = Γ \ ℍ` of a subgroup `Γ ≤ SL(2, ℤ) = Γ(1)` (usually of
finite index), with the quotient topology.

Original citation: Milne, Modular Functions and Modular Forms, p. 37.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 18, Definition 18.11.
Catalogue: nt-not-modular-curves-y-and-x. -/
abbrev YOf (Γ : Subgroup SL(2, ℤ)) : Type :=
  MulAction.orbitRel.Quotient Γ ℍ

/-- The modular curve `X(Γ) = Γ \ ℍ*`, `ℍ* = ℍ ∪ ℙ¹(ℚ)` with the Satake topology, with the
quotient topology; `XOf (Gamma0 N)` is `ModularCurve.X0 N`.

Original citation: Milne, Modular Functions and Modular Forms, p. 37.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 7, §7.3; Lecture 4, §4.2;
Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 18, Theorem 18.10.
Catalogue: nt-not-modular-curves-y-and-x. -/
abbrev XOf (Γ : Subgroup SL(2, ℤ)) : Type :=
  MulAction.orbitRel.Quotient Γ ExtendedUpperHalfPlane

/-- For `p : ℍ → M` (the quotient map to `Y(Γ)`, or `ℍ → ℍ* → X(Γ)`), `f : M → ℂ` is holomorphic
on `U` for the complex structure induced by `p` if `f` is continuous on `U` and `f ∘ p` is
holomorphic on `p⁻¹(U) ⊆ ℍ`.

Original citation: Milne, Modular Functions and Modular Forms, pp. 35–36.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 18, §18.3, Theorem 18.9.
Catalogue: nt-con-complex-structure-on-the-modular-curve-y-1-1-h. -/
def IsQuotientHolomorphicOn {M : Type*} [TopologicalSpace M] (p : ℍ → M) (f : M → ℂ)
    (U : Set M) : Prop :=
  ContinuousOn f U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f ∘ p) (p ⁻¹' U)

/-- A complex structure on a quotient `M` of `ℍ` (or of `ℍ*`) along `p : ℍ → M`: a complex
analytic atlas on `M` compatible with its topology, whose holomorphic functions on each open `U`
are exactly those `f` with `IsQuotientHolomorphicOn p f U`. This pins the structure down: the
holomorphic functions determine the maximal atlas.

Original citation: Milne, Modular Functions and Modular Forms, pp. 35–36.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 18, §18.3, Theorem 18.9.
Catalogue: nt-con-complex-structure-on-the-modular-curve-y-1-1-h. -/
structure QuotientComplexStructure (M : Type*) [TopologicalSpace M] (p : ℍ → M) where
  /-- The atlas of complex charts. -/
  [toChartedSpace : ChartedSpace ℂ M]
  /-- The transition maps are holomorphic. -/
  isManifold : IsManifold 𝓘(ℂ) ω M
  /-- The holomorphic functions are those holomorphic upstairs (and continuous). -/
  mdifferentiableOn_iff : ∀ U : Set M, IsOpen U → ∀ f : M → ℂ,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U ↔ IsQuotientHolomorphicOn p f U

/-- The complex structure on `Y(Γ) = Γ \ ℍ`: charts `p⁻¹` near non-elliptic points,
`((z - i)/(z + i))²` near the image of `i`, `((z - ρ)/(z - ρ̄))³` near that of `ρ` (for
`Γ = Γ(1)`; for general `Γ`, the same construction).

Original citation: Milne, Modular Functions and Modular Forms, pp. 35–36.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 18, §18.3, Theorem 18.9.
Catalogue: nt-con-complex-structure-on-the-modular-curve-y-1-1-h. -/
abbrev YOf.ComplexStructure (Γ : Subgroup SL(2, ℤ)) : Type :=
  QuotientComplexStructure (YOf Γ) (Quotient.mk _)

/-- The complex structure on `X(Γ) = Γ \ ℍ*`: that of `Y(Γ)` on `Γ \ ℍ`, and near the cusp `∞`
the chart `q = e^{2πiz/h}`, `h` the least `h > 0` with `T^h ∈ ±Γ` (moved to other cusps by `Γ(1)`).

Original citation: Milne, Modular Functions and Modular Forms, p. 37.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 7, §7.3; Lecture 4, §4.2;
Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 18, Theorem 18.10.
Catalogue: nt-con-complex-structure-on-the-modular-curve-x. -/
abbrev XOf.ComplexStructure (Γ : Subgroup SL(2, ℤ)) : Type :=
  QuotientComplexStructure (XOf Γ) fun z =>
    Quotient.mk _ (ExtendedUpperHalfPlane.ofUpperHalfPlane z)

/-- `n_P` for `P ∈ Γ \ ℍ`: the order of the stabiliser in `Γ̄ = Γ / (Γ ∩ {±1})` of a point `z`
representing `P`, i.e. the index of `{±1} = Z(SL(2, ℤ))` in the stabiliser of `z` in `Γ`.
It does not depend on `z` (conjugate stabilisers). For `Γ = Γ(1)`: `2` at `i`, `3` at `ω`,
else `1`.

See more: Zagier, *Elliptic modular forms and their applications*, §1.3, unnumbered (p. 9).
Catalogue: nt-def-the-integer-np-for-p-1-h. -/
def YOf.ellipticOrder (Γ : Subgroup SL(2, ℤ)) : MulAction.orbitRel.Quotient Γ ℍ → ℕ :=
  Quotient.lift (fun z : ℍ => (Subgroup.center SL(2, ℤ)).relIndex
      (MulAction.stabilizer SL(2, ℤ) z ⊓ Γ)) <| by
    rintro _ z ⟨⟨g, hg⟩, rfl⟩
    have hinj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
    have hΓ : Γ.map (MulAut.conj g).toMonoidHom = Γ := Subgroup.ext fun h => by
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, Γ.mul_mem_cancel_right hg,
        Γ.mul_mem_cancel_left (Γ.inv_mem hg)]
    show (Subgroup.center SL(2, ℤ)).relIndex (MulAction.stabilizer SL(2, ℤ) (g • z) ⊓ Γ) =
      (Subgroup.center SL(2, ℤ)).relIndex (MulAction.stabilizer SL(2, ℤ) z ⊓ Γ)
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      ← Subgroup.relIndex_map_map_of_injective (Subgroup.center _)
        (MulAction.stabilizer SL(2, ℤ) z ⊓ Γ) hinj,
      Subgroup.map_inf_eq _ _ _ hinj, hΓ,
      (Subgroup.characteristic_iff_map_eq (H := Subgroup.center SL(2, ℤ))).mp inferInstance
        (MulAut.conj g)]

end ModularCurve

namespace CongruenceSubgroup

/-- The pairs `(c, d)` of natural numbers with `d ∣ N`, `c < N/d` and `gcd(c, d, N/d) = 1`,
indexing `Γ₀(N) \ Γ(1)` (one for each point of `ℙ¹(ℤ/N)`). Milne's (11) has `gcd(c, d) = 1`,
which has too few pairs (`p` at `N = p`, against the index `p + 1`); `gcd(c, d, N/d) = 1` is the
condition the usual count `μ = N ∏_{p ∣ N} (1 + 1/p)` forces (Shimura 1971, p. 25).
For `N = 0` (outside the usual range) the set is empty.

Original citation: Milne, Modular Functions and Modular Forms.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, §1.1, Congruence
subgroups.
Catalogue: nt-con-coset-representatives-for-0-n-1-via-pairs-c-d. -/
def gamma0CosetPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ N.divisors).filter fun p =>
    Nat.gcd (Nat.gcd p.1 p.2) (N / p.2) = 1 ∧ p.1 < N / p.2

/-- The lift of `c` for a pair `(c, d)`: the least natural number `c' ≡ c (mod N/d)` prime to
`d`, so that `(c', d)` is the bottom row of a matrix in `SL(2, ℤ)`. It exists because
`gcd(c, d, N/d) = 1`, and `c' = c` when `gcd(c, d) = 1`.

Original citation: Milne, Modular Functions and Modular Forms.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, §1.1, Congruence
subgroups.
Catalogue: nt-con-coset-representatives-for-0-n-1-via-pairs-c-d. -/
def gamma0CosetLift {N : ℕ} (p : gamma0CosetPairs N) : ℕ :=
  Nat.find (p := fun x => x ≡ p.1.1 [MOD N / p.1.2] ∧ Nat.Coprime x p.1.2) <| by
    obtain ⟨⟨c, d⟩, hp⟩ := p
    simp only [gamma0CosetPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Nat.mem_divisors] at hp
    obtain ⟨⟨-, hdN, hN⟩, hg, -⟩ := hp
    have : NeZero d := ⟨ne_zero_of_dvd_ne_zero hN hdN⟩
    have hcg : Nat.Coprime c (Nat.gcd d (N / d)) := by rwa [Nat.Coprime, ← Nat.gcd_assoc]
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (Nat.gcd_dvd_left d (N / d))
      (ZMod.unitOfCoprime c hcg)
    have hv : (u : ZMod d).val ≡ c [MOD Nat.gcd d (N / d)] := by
      rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.cast_eq_val,
        ← ZMod.unitsMap_val (Nat.gcd_dvd_left _ _), hu, ZMod.coe_unitOfCoprime]
    obtain ⟨x, hxd, hxc⟩ := Nat.chineseRemainder' hv
    exact ⟨x, hxc, by rw [Nat.Coprime, hxd.gcd_eq]; exact ZMod.val_coe_unit_coprime u⟩

/-- The matrix `(a b; c' d) ∈ SL(2, ℤ)` attached to a pair `(c, d)`, with `c' = gamma0CosetLift`
and the Bézout pair `a = Nat.gcdB c' d`, `b = -Nat.gcdA c' d` (so `ad - bc' = 1`); these are
representatives of `Γ₀(N) \ Γ(1)`.

Original citation: Milne, Modular Functions and Modular Forms.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, §1.1, Congruence
subgroups.
Catalogue: nt-con-coset-representatives-for-0-n-1-via-pairs-c-d. -/
def gamma0CosetRep {N : ℕ} (p : gamma0CosetPairs N) : SL(2, ℤ) :=
  ⟨!![Nat.gcdB (gamma0CosetLift p) p.1.2, -Nat.gcdA (gamma0CosetLift p) p.1.2;
      (gamma0CosetLift p : ℤ), (p.1.2 : ℤ)], by
    have hc : Nat.Coprime (gamma0CosetLift p) p.1.2 := by
      unfold gamma0CosetLift
      generalize_proofs hex
      exact (Nat.find_spec hex).2
    have h := Nat.gcd_eq_gcd_ab (gamma0CosetLift p) p.1.2
    rw [hc.gcd_eq_one, Nat.cast_one] at h
    rw [Matrix.det_fin_two_of]
    linear_combination -h⟩

/-- Milne's equivalence on the pairs `(c, d)` of `gamma0CosetPairs N` parametrising the cusps of
`Γ₀(N)`: `(c, d) ~ (c', d')` iff `d = d'` and `c' ≡ c (mod gcd(d, N/d))`. For each `d ∣ N`
(including `d = N`) the classes are the units of `ℤ/gcd(d, N/d)`, `φ(gcd(d, N/d))` of them, as the
usual count gives. The modulus `gcd(d, N/d)` is the one forced by that
count. The pairs are those the usual counts force (see `gamma0CosetPairs`).

Original citation: Milne, Modular Functions and Modular Forms, p. 88.
See more: Nie, Cusps and boundaries of connected fundamental domains for Γ0(N), arXiv:2503.12352,
Proposition 1.11.
Catalogue: nt-con-cusps-of-x0-n. -/
def gamma0CuspSetoid (N : ℕ) : Setoid (gamma0CosetPairs N) where
  r p q := p.1.2 = q.1.2 ∧ (p.1.1 : ℤ) ≡ q.1.1 [ZMOD (Nat.gcd p.1.2 (N / p.1.2) : ℤ)]
  iseqv :=
    ⟨fun _ => ⟨rfl, Int.ModEq.refl _⟩,
     fun {p q} h => ⟨h.1.symm, by rw [← h.1]; exact h.2.symm⟩,
     fun {p q r} h h' => ⟨h.1.trans h'.1, by have h2 := h.2; rw [h.1] at h2 ⊢; exact h2.trans h'.2⟩⟩

end CongruenceSubgroup
