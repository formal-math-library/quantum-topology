import Canon.NumberTheory.ClassFieldTheory.IdeleArtinMap
import Mathlib.Topology.Algebra.PontryaginDual

noncomputable section

open IsDedekindDomain HeightOneSpectrum Topology
open scoped RestrictedProduct

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

namespace IdeleGroup

/-- The content `x ↦ |x| = ∏_v |x_v|_v`, a continuous homomorphism from the idèles to the
multiplicative group `(ℝ^*)^0` of positive reals; its kernel is `A^1 = IdeleGroup.normOne K`.
Continuity: on the open subgroup `∏_{w | ∞} K_w^× × ∏_v U_v` it is `∏_{w | ∞} |x_w|_w`.
See more: arthur-intro-trace-formula, §3, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §3, unnumbered.
Catalogue: nt-def-content-map-on-ideles-and-the-norm-one-ideles-a-1. -/
def continuousContent : IdeleGroup K →ₜ* {x : ℝ // 0 < x} where
  toMonoidHom := content K
  continuous_toFun := by
    have hU (v : HeightOneSpectrum (𝓞 K)) : IsOpen
        ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ) :=
      have hO : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
        Valued.isOpen_valuationSubring _
      (Units.continuous_val.isOpen_preimage _ hO).inter
        (Units.continuous_coe_inv.isOpen_preimage _ hO)
    have : Fact (∀ v : HeightOneSpectrum (𝓞 K), IsOpen
        ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ)) :=
      ⟨hU⟩
    have : IsTopologicalGroup (IdeleGroup K) := inferInstanceAs (IsTopologicalGroup
      ((Π w : InfinitePlace K, (w.Completion)ˣ) × Πʳ v : HeightOneSpectrum (𝓞 K),
        [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units]))
    let f : IdeleGroup K →* ℝ :=
      { toFun a := (content K a : ℝ)
        map_one' := by rw [map_one]; rfl
        map_mul' a b := by rw [map_mul]; rfl }
    refine continuous_induced_rng.2 (continuous_of_continuousAt_one f ?_)
    have hI : {a : IdeleGroup K | ∀ v,
        a.2.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units} ∈ 𝓝 1 :=
      (continuous_snd.isOpen_preimage _ (RestrictedProduct.isOpen_forall_mem hU)).mem_nhds
        fun v => one_mem _
    have hg : Continuous fun a : IdeleGroup K =>
        ∏ w : InfinitePlace K, ‖((a.1 w : (w.Completion)ˣ) : w.Completion)‖ ^ w.mult :=
      continuous_finsetProd _ fun w _ => (continuous_norm.comp (Units.continuous_val.comp
        ((continuous_apply w).comp continuous_fst))).pow _
    refine hg.continuousAt.congr (Filter.eventually_of_mem hI fun a ha => ?_)
    change _ = (∏ w : InfinitePlace K, ‖((a.1 w : (w.Completion)ˣ) : w.Completion)‖ ^ w.mult) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖
    rw [finprod_congr fun v => (by rw [FinitePlace.norm_def,
      adicCompletionIntegers.mem_units_iff_valued_eq_one.1 (ha v), map_one, NNReal.coe_one] :
        ‖((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1), finprod_one, mul_one]

/-- The quasi-character `x ↦ |x|^s = exp(s log |x|)` of the idèles, `s ∈ ℂ`, with values in
`ℂ^×`; unitary exactly when `s ∈ iℝ`.
See more: arthur-intro-trace-formula, §3, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §3, unnumbered.
Catalogue: nt-con-twist-of-a-hecke-character-by-x-s. -/
def contentPow (s : ℂ) : IdeleGroup K →ₜ* ℂˣ where
  toFun a := Units.mk0 (Complex.exp (s * (Real.log (continuousContent K a) : ℂ)))
    (Complex.exp_ne_zero _)
  map_one' := Units.ext <| by
    rw [Units.val_mk0, map_one (continuousContent K), Units.val_one]
    change Complex.exp (s * ((Real.log 1 : ℝ) : ℂ)) = 1
    rw [Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  map_mul' a b := Units.ext <| by
    simp only [Units.val_mul, Units.val_mk0, map_mul (continuousContent K)]
    change Complex.exp (s * ((Real.log ((continuousContent K a : ℝ) * continuousContent K b) : ℝ) :
      ℂ)) = _
    rw [Real.log_mul (continuousContent K a).2.ne' (continuousContent K b).2.ne',
      Complex.ofReal_add, mul_add, Complex.exp_add]
  continuous_toFun := by
    have hval : Continuous fun a : IdeleGroup K =>
        Complex.exp (s * (Real.log (continuousContent K a) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (Continuous.log (continuous_subtype_val.comp (continuousContent K).continuous)
          fun a => (continuousContent K a).2.ne')))
    exact Units.continuous_iff.2 ⟨hval, hval.inv₀ fun a => Complex.exp_ne_zero _⟩

/-- The unitary character `x ↦ |x|^{it} = exp(i t log |x|)` of the idèles, `t ∈ ℝ`.
See more: arthur-intro-trace-formula, §3, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §3, unnumbered.
Catalogue: nt-con-twist-of-a-hecke-character-by-x-s. -/
def contentCharacter (t : ℝ) : PontryaginDual (IdeleGroup K) where
  toFun a := Circle.exp (t * Real.log (continuousContent K a))
  map_one' := by
    rw [map_one (continuousContent K)]
    change Circle.exp (t * Real.log 1) = 1
    rw [Real.log_one, mul_zero, Circle.exp_zero]
  map_mul' a b := by
    rw [map_mul (continuousContent K)]
    change Circle.exp (t * Real.log ((continuousContent K a : ℝ) * continuousContent K b)) = _
    rw [Real.log_mul (continuousContent K a).2.ne' (continuousContent K b).2.ne', mul_add,
      Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul
    (Continuous.log (continuous_subtype_val.comp (continuousContent K).continuous)
      fun a => (continuousContent K a).2.ne'))

variable {K}

/-- The twist `π_s(x) = π(x) |x|^s`, `s = i t ∈ iℝ`, of a unitary character `π` of `A^*`: the
action of the additive group `iℝ` on the unitary characters of the idèles.
See more: arthur-intro-trace-formula, §3, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §3, unnumbered.
Catalogue: nt-con-twist-of-a-hecke-character-by-x-s. -/
def twist (t : ℝ) (π : PontryaginDual (IdeleGroup K)) : PontryaginDual (IdeleGroup K) :=
  π * contentCharacter K t

/-- The twist `χ_s(x) = χ(x) |x|^s`, `s ∈ ℂ`, of a continuous (not necessarily unitary) character
`χ : A^* → ℂ^×`: the action of `ℂ` on all characters of the idèles.
See more: arthur-intro-trace-formula, §3, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §3, unnumbered.
Catalogue: nt-con-twist-of-a-hecke-character-by-x-s. -/
def twistQuasiCharacter (s : ℂ) (χ : IdeleGroup K →ₜ* ℂˣ) : IdeleGroup K →ₜ* ℂˣ :=
  χ * contentPow K s

end IdeleGroup

namespace FiniteIdeleGroup

/-- The principal congruence subgroup `K_N` of level `𝔫` of the finite idèles `A^*_fin`: the
`k` with `k_v ∈ U_v = O_v^×` and `k_v - 1 ∈ 𝔫 O_v` at every finite prime `v`, i.e.
`|k_v - 1|_v ≤ N(p_v)^{-e_v(𝔫)}`. For `K = ℚ`, `𝔫 = Nℤ` it is
`{k : |k_p - 1|_p ≤ p^{-e_p(N)} for all p}` inside `∏_p ℤ_p^×`.
See more: arthur-intro-trace-formula, §3, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §3, unnumbered.
Catalogue: nt-def-principal-congruence-subgroup-k-n-of-the-finite-ideles. -/
def principalCongruenceSubgroup (𝔫 : Ideal (𝓞 K)) : Subgroup (FiniteIdeleGroup K) where
  carrier := {k | ∀ v : HeightOneSpectrum (𝓞 K),
    k.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units ∧
      ∃ y ∈ 𝔫.map (algebraMap (𝓞 K) (v.adicCompletionIntegers K)),
        (y : v.adicCompletion K) = ((k.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1}
  one_mem' v := ⟨one_mem _, 0, zero_mem _, by
    show ((0 : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((1 : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1
    rw [Units.val_one, sub_self]; rfl⟩
  mul_mem' {a b} ha hb v := by
    obtain ⟨hau, y, hy, hye⟩ := ha v
    obtain ⟨hbu, z, hz, hze⟩ := hb v
    let x : v.adicCompletionIntegers K := ⟨_, Submonoid.val_mem_of_mem_units _ hau⟩
    refine ⟨mul_mem hau hbu, x * z + y, add_mem (Ideal.mul_mem_left _ _ hz) hy, ?_⟩
    rw [show ((x * z + y : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (x : v.adicCompletion K) * z + y from rfl, hze, hye]
    show ((a.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) *
        (((b.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) +
          (((a.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) =
      ((a.1 v * b.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1
    rw [Units.val_mul]; ring
  inv_mem' {a} ha v := by
    obtain ⟨hau, y, hy, hye⟩ := ha v
    let x : v.adicCompletionIntegers K := ⟨_, Submonoid.inv_val_mem_of_mem_units _ hau⟩
    refine ⟨inv_mem hau, -(x * y), neg_mem (Ideal.mul_mem_left _ _ hy), ?_⟩
    rw [show ((-(x * y) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      -((x : v.adicCompletion K) * y) from rfl, hye]
    show -((((a.1 v)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) *
        (((a.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1)) =
      (((a.1 v)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1
    rw [mul_sub, Units.inv_mul]; ring

end FiniteIdeleGroup

end NumberField

end
