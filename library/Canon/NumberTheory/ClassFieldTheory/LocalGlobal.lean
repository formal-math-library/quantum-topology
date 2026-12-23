import Canon.NumberTheory.ClassFieldTheory.FunctionField
import Canon.NumberTheory.Cyclotomic.Extension
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField TensorProduct

universe u

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The set `S(a, b, …)` of primes `𝔭` of `K` with `ord_𝔭(n) ≠ 0` or `ord_𝔭(x) ≠ 0` for some
`x ∈ s = {a, b, …}`. For `s = ∅` it is the set of primes dividing `n`. The standing hypothesis
`μ_n ⊆ K` of the usual treatment is not needed to define it.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-the-set-of-primes-s-a-b. -/
def exceptionalPrimes (n : ℕ) (s : Finset K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | v.valuation K (n : K) ≠ 1 ∨ ∃ a ∈ s, v.valuation K a ≠ 1}

/-- The power residue symbol `(a/𝔭)`, for `K` containing a primitive `n`-th root of unity and
`𝔭 ∉ S(a)`. It is the unique `n`-th root of unity `ζ` of `K` with
`ζ ≡ a^{(N𝔭 - 1)/n} mod 𝔭`, i.e. `v_𝔭(ζ - a^{(N𝔭 - 1)/n}) < 1`. The value lies in
`μ_n(𝓞_K) = μ_n(K)`.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory, Definition 10.10.2.
Catalogue: nt-def-power-residue-symbol. -/
def powerResidueSymbol (n : ℕ) (_hK : ∃ ζ : K, IsPrimitiveRoot ζ n) (a : K)
    (v : HeightOneSpectrum (𝓞 K)) (_hv : v ∉ exceptionalPrimes n {a}) : rootsOfUnity n (𝓞 K) :=
  Classical.epsilon fun ζ : rootsOfUnity n (𝓞 K) =>
    v.valuation K (algebraMap (𝓞 K) K ((ζ : (𝓞 K)ˣ) : 𝓞 K) -
      a ^ ((Ideal.absNorm v.asIdeal - 1) / n)) < 1

/-- The group `P(n, S)` of `a ∈ K^×` that are `n`-th powers in `K_v` at every place `v ∉ S`,
finite or infinite.
Original citation: Milne (2020), Class Field Theory, Remark 1.5(a).
See more: Wang, Grunwald-Wang theorem, an effective version, arXiv:1401.0389, §2.1, Proposition 2.1.
Catalogue: nt-def-the-group-p-n-s-of-elements-that-are-local-nth-powers-outsid. -/
def localPowerSubgroup (n : ℕ) (S : Set (HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K)) :
    Subgroup Kˣ where
  carrier := {a | (∀ v, Sum.inl v ∉ S → ∃ b : v.adicCompletion K, b ^ n = algebraMap K _ a) ∧
    ∀ w, Sum.inr w ∉ S → ∃ b : w.Completion, b ^ n = algebraMap K _ a}
  one_mem' := ⟨fun _ _ => ⟨1, by rw [one_pow, Units.val_one, map_one]⟩,
    fun _ _ => ⟨1, by rw [one_pow, Units.val_one, map_one]⟩⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun v hv => ?_, fun w hw => ?_⟩
    · obtain ⟨c, hc⟩ := ha v hv
      obtain ⟨d, hd⟩ := hb v hv
      exact ⟨c * d, by rw [mul_pow, hc, hd, Units.val_mul, map_mul]⟩
    · obtain ⟨c, hc⟩ := ha' w hw
      obtain ⟨d, hd⟩ := hb' w hw
      exact ⟨c * d, by rw [mul_pow, hc, hd, Units.val_mul, map_mul]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨fun v hv => ?_, fun w hw => ?_⟩
    · obtain ⟨c, hc⟩ := ha v hv
      exact ⟨c⁻¹, by rw [inv_pow, hc, Units.val_inv_eq_inv_val, map_inv₀]⟩
    · obtain ⟨c, hc⟩ := ha' w hw
      exact ⟨c⁻¹, by rw [inv_pow, hc, Units.val_inv_eq_inv_val, map_inv₀]⟩

/-- The local-global (Hasse) principle for a statement `P` about fields over `K`: `P` holds
over `K` whenever it holds over every completion `K_v`, finite and infinite (local ⇒ global).
Original citation: Milne (2020), Class Field Theory, §3.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft),
Definition 12.2.1; Nguyễn, Non-abelian descent types, arXiv:2401.00340; Várilly-Alvarado, Arithmetic
of del Pezzo surfaces.
Catalogue: nt-def-local-global-principle. -/
def SatisfiesLocalGlobalPrinciple (K : Type u) [Field K] [NumberField K]
    (P : ∀ (L : Type u) [Field L] [Algebra K L], Prop) : Prop :=
  ((∀ v : HeightOneSpectrum (𝓞 K), P (v.adicCompletion K)) ∧
    ∀ w : InfinitePlace K, P w.Completion) → P K

end NumberField

namespace FunctionField

/-- The Hasse principle for the function field `K` over `k`. For every finite cyclic extension
`F/K`, the map `K^×/NF^× → ⊕_v K_v^×/N F_w^×` is injective: an `a ∈ K^×` that is a norm from
`K_v ⊗_K F = ∏_{w | v} F_w` at every place `v` is a norm from `F`.
No hypothesis is placed on `k` or `K`. The intended case is `K = k(X)` for `X` a complete smooth
curve over a quasi-finite field `k`; this is not imposed. If `Place k K` is empty (as expected
for `K = k`), the local condition is vacuous and the value is not the Hasse principle of a curve.
See more: milne-adt, §A, unnumbered, prose before Proposition A.13.
Catalogue: nt-def-hasse-principle-2. -/
def SatisfiesHassePrinciple (k K : Type u) [Field k] [Field K] [Algebra k K] : Prop :=
  ∀ (F : Type u) [Field F] [Algebra K F] [FiniteDimensional K F] [IsGalois K F]
    [IsCyclic (F ≃ₐ[K] F)] (a : Kˣ),
    (∀ v : Place k K, ∃ x : v.Completion ⊗[K] F,
      Algebra.norm v.Completion x = algebraMap K v.Completion a) →
    ∃ y : F, Algebra.norm K y = a

end FunctionField

end
