/-
Separating the colourings of a link by the powers of the twists of the colours.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Separating colourings by powers of twists

A sum over colourings in which the colour of the `i`-th component gives the `f i`-th power of a
scalar determines its terms, when it is known for all exponents `f` and the differences of the
scalars of two colours are units. Power series with pairwise different constant terms have such
differences. For finitely many colours the complex numbers have an additive character of a cyclic
ring with different values at the squares of charges of the colours.

## Main results

* `QuantumInvariant.eq_of_sum_prod_pow_mul_eq`: the separation of colourings.
* `QuantumInvariant.exists_addChar_mul_self_ne`: the charges of finitely many colours.
* `QuantumInvariant.isUnit_sub_of_addChar_ne`: units as differences.
-/

open Finset Matrix

namespace QuantumInvariant

variable {k : Type*} [CommRing k] {J : Type*} [Fintype J] {ι : Type*} [Fintype ι]

/-- The powers of a function whose values have units as differences form a basis of the
functions. -/
theorem exists_basis_eq_pow [DecidableEq J] {ξ : J → k}
    (hξ : Pairwise fun a b => IsUnit (ξ a - ξ b)) :
    ∃ b : Module.Basis (Fin (Fintype.card J)) k (J → k), ∀ m a, b m a = ξ a ^ (m : ℕ) := by
  let e := Fintype.equivFin J
  have hdet : IsUnit (vandermonde (ξ ∘ e.symm)).det := by
    rw [det_vandermonde]
    refine IsUnit.prod_univ_iff.2 fun i => IsUnit.prod_iff.2 fun j hj => ?_
    exact hξ (e.symm.injective.ne (Finset.mem_Ioi.1 hj).ne')
  refine ⟨((Pi.basisFun k _).map (toLinearEquiv (Pi.basisFun k _) _ hdet)).map
    (LinearEquiv.funCongrLeft k k e), fun m a => ?_⟩
  simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.toLin_eq_toLin']

/-- **Separation of colourings.** -/
theorem eq_zero_of_sum_prod_pow_mul_eq_zero [DecidableEq ι] {ξ : J → k}
    (hξ : Pairwise fun a b => IsUnit (ξ a - ξ b)) {P : (ι → J) → k}
    (h : ∀ f : ι → ℕ, ∑ g, (∏ i, ξ (g i) ^ f i) * P g = 0) (g : ι → J) : P g = 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_eq_pow hξ
  let F : MultilinearMap k (fun _ : ι => J → k) k := ∑ g : ι → J,
    P g • (MultilinearMap.mkPiAlgebra k ι k).compLinearMap fun i => LinearMap.proj (g i)
  have hF : ∀ u, F u = ∑ g : ι → J, (∏ i, u i (g i)) * P g := fun u => by
    simp [F, mul_comm]
  have h0 : F = 0 := Module.Basis.ext_multilinear (fun _ => b) fun f => by
    rw [hF, _root_.zero_apply, ← h fun i => f i]
    simp only [hb]
  have h1 := congrArg (fun F : MultilinearMap k (fun _ : ι => J → k) k =>
    F fun i => Pi.single (g i) 1) h0
  simp only [hF, _root_.zero_apply] at h1
  rw [← h1, Finset.sum_eq_single g (fun g' _ hg => ?_) (by simp)]
  · simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
    rw [Finset.prod_eq_zero (mem_univ i) (Pi.single_eq_of_ne hi _), zero_mul]

/-- Two families of terms with one sum for all exponents are equal. -/
theorem eq_of_sum_prod_pow_mul_eq [DecidableEq ι] {ξ : J → k}
    (hξ : Pairwise fun a b => IsUnit (ξ a - ξ b)) {P P' : (ι → J) → k}
    (h : ∀ f : ι → ℕ, ∑ g, (∏ i, ξ (g i) ^ f i) * P g = ∑ g, (∏ i, ξ (g i) ^ f i) * P' g) :
    P = P' := funext fun g => sub_eq_zero.1 <|
  eq_zero_of_sum_prod_pow_mul_eq_zero (P := fun g => P g - P' g) hξ (fun f => by
    simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]) g

/-- Power series over a field with different constant terms have a unit as difference. -/
theorem isUnit_sub_of_constantCoeff_ne {K : Type*} [Field K] {u v : PowerSeries K}
    (h : PowerSeries.constantCoeff u ≠ PowerSeries.constantCoeff v) : IsUnit (u - v) :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by
    rw [map_sub]
    exact (sub_ne_zero.2 h).isUnit)

omit [Fintype J] in
variable (J) in
/-- For finitely many colours there are charges in a cyclic ring at whose squares an additive
character has different values. -/
theorem exists_addChar_mul_self_ne [Finite J] :
    ∃ (p : ℕ) (_ : NeZero p) (ψ : AddChar (ZMod p) ℂ) (c : J → ZMod p),
      Pairwise fun a b => ψ (c a * c a) ≠ ψ (c b * c b) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  have hp : NeZero (n * n + 1) := ⟨Nat.succ_ne_zero _⟩
  refine ⟨n * n + 1, hp, ZMod.stdAddChar, fun a => ((e a : ℕ) : ZMod (n * n + 1)), fun a b hab h =>
    hab (e.injective (Fin.ext (Nat.mul_self_inj.1 ?_)))⟩
  have h' := ZMod.injective_stdAddChar h
  simp only [← Nat.cast_mul] at h'
  have hlt : ∀ i : Fin n, (i : ℕ) * i < n * n + 1 := fun i =>
    Nat.lt_succ_of_le (Nat.mul_le_mul i.isLt.le i.isLt.le)
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rwa [Nat.mod_eq_of_lt (hlt _), Nat.mod_eq_of_lt (hlt _)] at h'

omit [Fintype J] in
/-- Twists that are power series with constant term one have units as differences, in every ring to
which the power series are mapped, when they are multiplied by such values of a character. -/
theorem isUnit_sub_of_addChar_ne {Γ : Type*} [AddMonoid Γ] {ψ : AddChar Γ ℂ} {x : J → Γ}
    (hx : Pairwise fun a b => ψ (x a) ≠ ψ (x b)) {S : Type*} [CommRing S]
    (q : PowerSeries ℂ →+* S) {θ : J → PowerSeries ℂ}
    (hθ : ∀ a, PowerSeries.constantCoeff (θ a) = 1) :
    Pairwise fun a b => IsUnit
      (q (θ a) * q (PowerSeries.C (ψ (x a))) - q (θ b) * q (PowerSeries.C (ψ (x b)))) :=
  fun a b hab => by
    have h : IsUnit (θ a * PowerSeries.C (ψ (x a)) - θ b * PowerSeries.C (ψ (x b))) :=
      isUnit_sub_of_constantCoeff_ne (by simpa [hθ] using hx hab)
    simpa using h.map q

end QuantumInvariant
