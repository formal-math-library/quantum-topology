import Canon.NumberTheory.LSeries.DirichletSeries
import Canon.NumberTheory.ClassFieldTheory.IdeleClass
import Mathlib.Topology.Algebra.PontryaginDual

noncomputable section

open IsDedekindDomain HeightOneSpectrum Topology
open scoped RestrictedProduct nonZeroDivisors

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- An ideal-theoretic Hecke character: an admissible homomorphism `χ : I^S → 𝕋` into the circle
group, `S` a finite set of finite primes. The corresponding characters of the idèle group are those
in `heckeCharacters`.
Original citation: Milne (2020), Class Field Theory, Remark 4.8.
See more: Shurman, Hecke characters classically and idèlically, §2, Definition 2.1; Raghuram, Notes on
the arithmetic of Hecke L-functions, arXiv:2207.03399, §3 (Größencharaktere mod m).
Catalogue: nt-def-hecke-character-2. -/
structure IdealHeckeCharacter (S : Finset (HeightOneSpectrum (𝓞 K))) where
  /-- The homomorphism `χ : I^S → 𝕋`. -/
  toMonoidHom : idealsAwayFrom K S →* Circle
  /-- `χ` is admissible. -/
  isAdmissibleHom : IsAdmissibleHom toMonoidHom

/-- The Hecke characters (Grössencharaktere) of `K`: continuous homomorphisms `ψ : I_K → 𝕋` into
the unit circle with `ψ(K^×) = 1`, i.e. continuous `I_K/K^× → ℂ^×` with image in the unit circle.
Original citation: Milne (2020), Class Field Theory, Example 1.1(d).
See more: Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §2.2, §2.4 and
§4.2.1(2).
Original citation: Milne (2020), Class Field Theory, p. 262.
See more: Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §2.2 and §2.4;
Rodrigues Jacinto and Williams, An introduction to p-adic L-functions, arXiv:2309.15692.
Catalogue: nt-def-hecke-character-3, nt-def-hecke-character-4. -/
def heckeCharacters : Subgroup (PontryaginDual (IdeleGroup K)) where
  carrier := {ψ | ∀ x : Kˣ, ψ (IdeleGroup.principal K x) = 1}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb x := by
    rw [show (a * b) (IdeleGroup.principal K x) = a (IdeleGroup.principal K x) *
      b (IdeleGroup.principal K x) from rfl, ha x, hb x, one_mul]
  inv_mem' {a} ha x := by
    rw [show a⁻¹ (IdeleGroup.principal K x) = (a (IdeleGroup.principal K x))⁻¹ from rfl, ha x,
      inv_one]

namespace IdeleGroup

/-- `∏_{v ∉ S} U_v`: the idèles `(a_v)` with `a_v = 1` at the infinite places and at `v ∈ S`, and
`a_v ∈ U_v` at every finite `v ∉ S`.
Original citation: Milne (2020), Class Field Theory, p. 262.
See more: Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §2.2 and §2.4;
Rodrigues Jacinto and Williams, An introduction to p-adic L-functions, arXiv:2309.15692.
Original citation: Milne (2020), Class Field Theory, Example 1.1(d).
See more: Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §2.2, §2.4 and
§4.2.1(2).
Catalogue: nt-def-hecke-character-4, nt-def-hecke-l-series. -/
def integralUnitsAwayFrom (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup (IdeleGroup K) where
  carrier := {a | (∀ w, a.1 w = 1) ∧ (∀ v ∈ S, a.2.1 v = 1) ∧
    ∀ v ∉ S, a.2.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => one_mem _⟩
  mul_mem' {a b} ha hb :=
    ⟨fun w => show a.1 w * b.1 w = 1 by rw [ha.1 w, hb.1 w, one_mul],
      fun v hv => show a.2.1 v * b.2.1 v = 1 by rw [ha.2.1 v hv, hb.2.1 v hv, one_mul],
      fun v hv => mul_mem (ha.2.2 v hv) (hb.2.2 v hv)⟩
  inv_mem' {a} ha :=
    ⟨fun w => show (a.1 w)⁻¹ = 1 by rw [ha.1 w, inv_one],
      fun v hv => show (a.2.1 v)⁻¹ = 1 by rw [ha.2.1 v hv, inv_one],
      fun v hv => inv_mem (ha.2.2 v hv)⟩

variable {K}

/-- A continuous character `ψ : I_K → 𝕋` is unramified outside `S`: `ψ = 1` on `∏_{v ∉ S} U_v`.
Original citation: Milne (2020), Class Field Theory, p. 262.
See more: Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §2.2 and §2.4;
Rodrigues Jacinto and Williams, An introduction to p-adic L-functions, arXiv:2309.15692.
Original citation: Milne (2020), Class Field Theory, Example 1.1(d).
See more: Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §2.2, §2.4 and
§4.2.1(2).
Catalogue: nt-def-hecke-character-4, nt-def-hecke-l-series. -/
def IsUnramifiedOutside (ψ : PontryaginDual (IdeleGroup K))
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Prop :=
  ∀ a ∈ integralUnitsAwayFrom K S, ψ a = 1

variable (K) in
open Classical in
/-- The idèle `π_v` with a prime element `π` of `K_v` (`v(π) = exp(-1)`, `π ∈ 𝒪_K`) in the
`v`-position and `1` elsewhere.
Original citation: Milne (2020), Class Field Theory, Example 1.1(d).
See more: Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §2.2, §2.4 and
§4.2.1(2).
Catalogue: nt-def-hecke-l-series. -/
def uniformizerAt (v : HeightOneSpectrum (𝓞 K)) : IdeleGroup K :=
  (1, RestrictedProduct.mulSingle
    (fun v : HeightOneSpectrum (𝓞 K) => (Submonoid.ofClass (v.adicCompletionIntegers K)).units) v
    (Units.mk0 (((v.valuation_exists_uniformizer' K).choose : 𝓞 K) : v.adicCompletion K)
      fun h => WithZero.exp_ne_zero (by
        rw [← (v.valuation_exists_uniformizer' K).choose_spec,
          ← valuedAdicCompletion_eq_valuation']
        exact (Valuation.zero_iff _).2 h)))

end IdeleGroup

variable {K}

/-- The Hecke L-series `L_S(s, ψ) = ∏_{v ∉ S} (1 - ψ(π_v) Np_v^{-s})^{-1}` of a Hecke character
`ψ`, the product over the finite primes not in `S` (`S ∪ S_∞` in a standard treatment).
Original citation: Milne (2020), Class Field Theory, Example 1.1(d).
See more: Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §2.2.
Catalogue: nt-def-hecke-l-series. -/
def heckeLSeries (ψ : heckeCharacters K) (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  eulerProduct (d := 1) S
    (fun v _ => ((ψ : PontryaginDual (IdeleGroup K)) (IdeleGroup.uniformizerAt K v) : ℂ)) s

namespace Modulus.DirichletCharacter

variable {m : Modulus K}

/-- The L-function `L(s, χ) = ∏_{p ∤ m} (1 - χ(p) Np^{-s})^{-1}` of a character `χ` of `I^{S(m)}`
trivial on `i(K_{m,1})`, the product over the prime ideals `p` not dividing `m`.
Original citation: Milne (2020), Class Field Theory, p. 197.
See more: Kedlaya, Notes on class field theory, Definition 2.4.4; Sutherland, 18.785 Number theory I,
Definition 22.17; Conrad, History of class field theory.
Catalogue: nt-def-hecke-l-function. -/
def eulerLFunction (χ : m.DirichletCharacter) (s : ℂ) : ℂ :=
  eulerProduct (d := 1) m.finite.support (fun v _ => χ.idealValue v.asIdeal) s

end Modulus.DirichletCharacter

end NumberField

end
