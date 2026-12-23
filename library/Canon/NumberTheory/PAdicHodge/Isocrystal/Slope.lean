import Canon.NumberTheory.PAdicHodge.Isocrystal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic

set_option backward.isDefEq.respectTransparency.types false

open Module
open scoped Isocrystal TensorProduct

noncomputable section

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- The `p`-adic ordinal `ord_p(λ)` of `λ ∈ K̄₀`, the unique extension of `v_p` (`v_p(p) = 1`,
`-log` of the adic valuation of `W(k)`): `v_p(N_{K₀(λ)/K₀}(λ)) / [K₀(λ) : K₀]`, with `±N(λ)` the
constant coefficient of the minimal polynomial. `ord_p(0) = 0` (junk).
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §8.1, prose, unnumbered.
Catalogue: nt-def-slope-of-an-isocrystal. -/
def FractionRing.padicOrdinal (x : AlgebraicClosure K(p, k)) : ℚ :=
  (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
    ((minpoly K(p, k) x).coeff 0)) : ℚ) / (minpoly K(p, k) x).natDegree

variable {p k} (D : Type*) [AddCommGroup D] [Isocrystal p k D]

namespace Isocrystal

/-- For `k` finite with `#k = p^r`, `σ^r = id` on `K₀`, so `φ^r` is a `K₀`-linear endomorphism of
the isocrystal `D`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §8.1, prose, unnumbered.
Catalogue: nt-def-slope-of-an-isocrystal. -/
def frobeniusPowLinear [Fintype k] (r : ℕ) (hr : Fintype.card k = p ^ r) :
    Module.End K(p, k) D where
  toFun := (⇑(Isocrystal.frobenius p k (V := D)))^[r]
  map_add' := iterate_map_add (Isocrystal.frobenius p k (V := D)) r
  map_smul' c x := by
    have hW : ∀ (n : ℕ) (w : WittVector p k), φ(p, k)^[n] (algebraMap _ K(p, k) w) =
        algebraMap _ K(p, k) ((⇑(WittVector.frobenius (p := p) (R := k)))^[n] w) := fun n => by
      induction n with
      | zero => intro w; rfl
      | succ n ih => intro w; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
                     exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
    have hσ : (φ(p, k) ^ r) = RingHom.id K(p, k) :=
      IsLocalization.ringHom_ext (nonZeroDivisors (WittVector p k)) <| RingHom.ext fun w => by
        rw [RingHom.comp_apply, RingHom.coe_pow, hW, RingHom.id_comp]
        refine congrArg _ (WittVector.ext fun i => ?_)
        have : ∀ n, ((⇑(WittVector.frobenius (p := p) (R := k)))^[n] w).coeff i =
            w.coeff i ^ p ^ n := fun n => by
          induction n with
          | zero => simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
          | succ n ih => rw [Function.iterate_succ_apply', coeff_frobenius_charP, ih, ← pow_mul,
                           pow_succ]
        rw [this, ← hr, FiniteField.pow_card]
    have key : ∀ (n : ℕ) (c : K(p, k)) (x : D), (⇑(Isocrystal.frobenius p k (V := D)))^[n]
        (c • x) = φ(p, k)^[n] c • (⇑(Isocrystal.frobenius p k (V := D)))^[n] x := by
      intro n; induction n with
      | zero => intro c x; rfl
      | succ n ih => intro c x; simp only [Function.iterate_succ_apply', LinearEquiv.map_smulₛₗ, ih]
    rw [key, ← RingHom.coe_pow, hσ]

/-- The slopes, with multiplicity, of a finite-dimensional isocrystal `D`, `k` finite of size
`q = p^r`: the multiset of `ord_p(λ)/ord_p(q) = ord_p(λ)/r`, `λ` running over the eigenvalues in
`K̄₀` (roots of the characteristic polynomial, with multiplicity) of the `K₀`-linear map `φ^r`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §8.1, prose, unnumbered.
Catalogue: nt-def-slope-of-an-isocrystal. -/
def eigenvalueSlopes [Fintype k] [FiniteDimensional K(p, k) D] (r : ℕ)
    (hr : Fintype.card k = p ^ r) : Multiset ℚ :=
  ((frobeniusPowLinear D r hr).charpoly.aroots (AlgebraicClosure K(p, k))).map
    fun x => FractionRing.padicOrdinal p k x / r

end Isocrystal

variable (p k)

/-- The simple isocrystal `Δ_α` of pure slope `α = s/r` (`r = α.den ≥ 1`, `s = α.num`):
`D_{r,s} = K₀[φ]/K₀[φ](φ^r - p^s)`, realised on `K₀^r` with `e_i = φ^i`, so `φ(e_i) = e_{i+1}` for
`i < r - 1` and `φ(e_{r-1}) = p^s e_0`, i.e. `φ(x)_i = p^{[i = 0] s} σ(x_{i-1 mod r})`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §8.1, prose following
Theorem 8.1.4, unnumbered.
Catalogue: nt-not-simple-isocrystal-of-pure-slope. -/
def SimpleIsocrystal (α : ℚ) : Type _ := Fin α.den → K(p, k)
deriving AddCommGroup, Module K(p, k)

/-- The Frobenius of `Δ_α`: `φ(x)_i = p^{e_i} σ(x_{i-1})`, `e_0 = s`, `e_i = 0` otherwise.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §8.1, prose following
Theorem 8.1.4, unnumbered.
Catalogue: nt-not-simple-isocrystal-of-pure-slope. -/
instance SimpleIsocrystal.instIsocrystal (α : ℚ) : Isocrystal p k (SimpleIsocrystal p k α) where
  frob :=
    let e : Fin α.den → ℤ := fun i => if (i : ℕ) = 0 then α.num else 0
    show (Fin α.den → K(p, k)) ≃ᶠˡ[p, k] (Fin α.den → K(p, k)) from
    { toFun := fun x i => (p : K(p, k)) ^ e i * φ(p, k) (x ((finRotate _).symm i))
      invFun := fun y j => (FractionRing.frobenius p k).symm
        ((p : K(p, k)) ^ (-e (finRotate _ j)) * y (finRotate _ j))
      map_add' := fun x y => by funext i; simp only [Pi.add_apply, map_add, mul_add]
      map_smul' := fun c x => by funext i; simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
      left_inv := fun x => by
        funext j
        simp only [Equiv.symm_apply_apply]
        rw [← mul_assoc, ← zpow_add₀ (FractionRing.p_nonzero p k), neg_add_cancel, zpow_zero,
          one_mul]
        exact (FractionRing.frobenius p k).symm_apply_apply _
      right_inv := fun y => by
        funext i
        simp only [Equiv.apply_symm_apply]
        rw [show φ(p, k) _ = _ from (FractionRing.frobenius p k).apply_symm_apply _, ← mul_assoc,
          ← zpow_add₀ (FractionRing.p_nonzero p k), add_neg_cancel, zpow_zero, one_mul] }

/-- `Δ_α = D_{r,s}` is finite-dimensional over `K₀`, of dimension `r = α.den`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, §8.1, prose following
Theorem 8.1.4, unnumbered.
Catalogue: nt-not-simple-isocrystal-of-pure-slope. -/
instance SimpleIsocrystal.instFiniteDimensional (α : ℚ) :
    FiniteDimensional K(p, k) (SimpleIsocrystal p k α) :=
  inferInstanceAs (FiniteDimensional K(p, k) (Fin α.den → K(p, k)))

namespace Isocrystal

/-- The multiplicity of `α` as a slope of `D`: `dim_{K̂₀^un} D̂(α)`, where `D̂(α)` is the slope-`α`
part of `D̂ = K̂₀^un ⊗_{K₀} D` (the `Δ_α`-isotypic part in the Dieudonné–Manin decomposition).
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 8.1.5.
Catalogue: nt-def-slope-and-isoclinic-isocrystal. -/
def slopeMultiplicity (α : ℚ) : ℕ :=
  finrank K(p, AlgebraicClosure k) (slopePart p (AlgebraicClosure k) (BaseChange p k D) α)

/-- The slopes of `D`: the `α ∈ ℚ` with `D̂(α) ≠ 0`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 8.1.5.
Catalogue: nt-def-slope-and-isoclinic-isocrystal. -/
def slopes : Set ℚ := {α | slopePart p (AlgebraicClosure k) (BaseChange p k D) α ≠ ⊥}

/-- `D` is isoclinic of slope `α`: `D ≠ 0` and `D̂ = D̂(α)`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 8.1.5.
Catalogue: nt-def-slope-and-isoclinic-isocrystal. -/
def IsIsoclinic (α : ℚ) : Prop :=
  Nontrivial D ∧ slopePart p (AlgebraicClosure k) (BaseChange p k D) α = ⊤

/-- `D` is power-bounded: there is a `W(k)`-lattice `Λ ⊆ D` with all `φ^n(Λ)`, `n ≥ 0`, inside one
`W(k)`-lattice `Λ'`. A `W(k)`-lattice (finitely generated, spanning `D` over `K₀`) is the set of
vectors with `W(k)`-coordinates in a `K₀`-basis (`W(k)` is a PID), so `Λ`, `Λ'` are given by bases.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Exercise 8.4.1(4).
Catalogue: nt-def-power-bounded-isocrystal. -/
def IsPowerBounded : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b b' : Basis ι K(p, k) D), ∀ (n : ℕ) (x : D),
    (∀ i, b.repr x i ∈ (algebraMap (WittVector p k) K(p, k)).range) →
      ∀ i, b'.repr ((⇑(Isocrystal.frobenius p k (V := D)))^[n] x) i ∈
        (algebraMap (WittVector p k) K(p, k)).range

end Isocrystal

end WittVector
