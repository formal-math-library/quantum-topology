import Canon.NumberTheory.PAdicHodge.Sen.Decompletion
import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Trace.Defs

universe u

noncomputable section

namespace IntermediateField

variable (p : ℕ) (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The `p`-power cyclotomic extension `K(μ_{p^∞}) ⊆ L`: the subfield generated over `K` by all
`p^n`-th roots of unity of `L`, `n ∈ ℕ`; it is `⋃ₙ K(ε⁽ⁿ⁾)` for a compatible system `(ε⁽ⁿ⁾)` of
primitive `p^n`-th roots of unity in `L`. For `K = K_0` it is `K_0^cyc`; for a `p`-adic `K` it is
`K_∞`. It is `K` when `L` has characteristic `p`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.2.2, p. 73, prose.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §15.2, p. 266, prose.
Catalogue: nt-def-p-power-cyclotomic-extension-of-k-0. -/
def pPowCyclotomic : IntermediateField K L :=
  adjoin K {x : L | ∃ n : ℕ, x ^ p ^ n = 1}

/-- The layer `K_n = K(μ_{p^n}) ⊆ L` of the cyclotomic tower: the subfield generated over `K` by
the `p^n`-th roots of unity of `L` (`K(ζ_{p^n})` when `L` contains a primitive one); `K_0 = K`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §15.2, p. 266, prose.
Catalogue: nt-def-cyclotomic-z-p-extension-and-its-galois-group. -/
def pPowCyclotomicLayer (n : ℕ) : IntermediateField K L :=
  adjoin K {x : L | x ^ p ^ n = 1}

end IntermediateField

namespace RingHom

variable {A : Type*} [CommRing A] (φ : A →+* A) (u : A) (p : ℕ)

/-- The expansion `(x_0, …, x_{p-1}) ↦ Σ_{i<p} uⁱ φ(x_i) : A^p → A` in powers of `u` over
`φ(A)`; for `A = Ô_{E^ur}`, `φ` its Frobenius and `u = [ε]` it is bijective (Lemma 4.26(4)).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 4.27.
Catalogue: nt-def-fontaine-s-operator-trace-like-left-inverse-to. -/
def frobeniusExpansion : (Fin p → A) →+ A where
  toFun x := ∑ i : Fin p, u ^ (i : ℕ) * φ (x i)
  map_zero' := by simp only [Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
  map_add' x y := by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- Fontaine's operator `ψ : A → A`, `ψ(Σ_{i<p} uⁱ φ(x_i)) = x_0`, for `(1, u, …, u^{p-1})` a
basis of `A` over `φ(A)` (the expansion is bijective). For `A = Ô_{E^ur}` and `u = [ε]` it is the
source's `ψ`; it is additive and a left inverse of `φ`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 4.27.
Catalogue: nt-def-fontaine-s-operator-trace-like-left-inverse-to. -/
def fontainePsi [NeZero p] (h : Function.Bijective (frobeniusExpansion φ u p)) : A →+ A :=
  (Pi.evalAddMonoidHom (fun _ : Fin p => A) 0).comp
    (AddEquiv.ofBijective _ h).symm.toAddMonoidHom

end RingHom

namespace Algebra

variable (M L : Type*) [Field M] [CommRing L] [Algebra M L]

/-- The almost étale condition for `L/M` and a real valuation `v` on `L` (the source's `v_K`):
for every `a > 0` there is `x ∈ L` with `v(x) > -a` and `Tr_{L/M}(x) = 1` (equation (A.35)).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Remark A.90.
Catalogue: nt-def-almost-tale-condition. -/
def IsAlmostEtale (v : AddValuation L (WithTop ℝ)) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ x : L, (((-a : ℝ)) : WithTop ℝ) < v x ∧ trace M L x = 1

end Algebra

namespace PreTilt

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- The element `ε = (ζ_n mod p)_n ∈ R(O/p) = lim_{x ↦ xᵖ} O/p` of a compatible system
`ζ = (ζ_n) ∈ lim_{x ↦ xᵖ} O` (`ζ_{n+1}ᵖ = ζ_n`); for the source's chosen system of `p^n`-th
roots of unity (`ζ_0 = 1 ≠ ζ_1`, in `O = O_{K_0^cyc}`) it is the unit `ε` of Lemma 4.13.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Note 4.14.
Catalogue: nt-not-the-period-element-1. -/
def ofCompatibleSystem (ζ : Perfection O p) : PreTilt O p :=
  show Perfection (ModP O p) p from
    Perfection.mapMonoidHom p (Ideal.Quotient.mk (Ideal.span {(p : O)})).toMonoidHom ζ

/-- The period element `π = ε - 1 ∈ R(O/p)`, `ε` the element of the compatible system `ζ`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Note 4.14.
Catalogue: nt-not-the-period-element-1. -/
def cyclotomicPi (ζ : Perfection O p) : PreTilt O p :=
  ofCompatibleSystem O p ζ - 1

end PreTilt

namespace ACrys

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- Fontaine's map `ℤ_p(1) → A_cris`, `x ↦ log [x] = Σ_{k≥1} (-1)^{k+1} ([x] - 1)^k / k`, on
`ℤ_p(1)* = {x ∈ Rˣ | x♯ = 1}` (compatible systems of `p^n`-th roots of unity): `[x] - 1 ∈ ker θ`,
and the series is `Σ_{k≥1} (-1)^{k+1} (k-1)! γ_k([x] - 1)` in `A_cris`. Its image is a
`ℤ_p`-submodule of `A_cris`, the image of `ℤ_p(1) ⊆ B_dR⁺`.
See more: Fontaine, Le corps des périodes p-adiques, n° 2.3.4.
Catalogue: nt-con-fontaine-s-identification-of-z-p-1-inside-the-period-ring. -/
def logTeichmuller (x : PreTilt.tateTwistUnits O p) : ACrys O p :=
  ACrys.logOneAdd O p ⟨WittVector.teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1, by
    have hx : PreTilt.untilt ((x : (PreTilt O p)ˣ) : PreTilt O p) = 1 := by
      simpa only [Units.coe_map, MonoidHom.coe_coe, Units.val_one] using
        congrArg Units.val ((MonoidHom.mem_ker).1 x.2)
    rw [RingHom.mem_ker, map_sub, map_one, WittVector.fontaineTheta_teichmuller, hx, sub_self]⟩ 0

end ACrys

end
