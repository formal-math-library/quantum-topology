import Canon.NumberTheory.ClassFieldTheory.IdeleClass.Sanity
import Canon.NumberTheory.LSeries.Hecke
import Canon.NumberTheory.NumberField.IdeleGroup.Sanity
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm

noncomputable section

open IsDedekindDomain HeightOneSpectrum Topology
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The principal character `χ₀` modulo `m` takes the value `1` at the unit ideal `𝒪_K`. -/
theorem Modulus.DirichletCharacter.one_idealValue_top (m : Modulus K) :
    (1 : m.DirichletCharacter).idealValue ⊤ = 1 := by
  have h : ∃ u : idealsAwayFrom K m.finiteSupport, ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    ⟨1, by rw [FractionalIdeal.coeIdeal_top]; rfl⟩
  rw [Modulus.DirichletCharacter.idealValue, Modulus.rayClass, dif_pos h]
  rfl

/-- The principal character `χ₀` modulo `m`, extended by zero, vanishes at the zero ideal. -/
theorem Modulus.DirichletCharacter.one_idealValue_bot (m : Modulus K) :
    (1 : m.DirichletCharacter).idealValue ⊥ = 0 := by
  have h : ¬∃ u : idealsAwayFrom K m.finiteSupport, ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = ((⊥ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rintro ⟨u, hu⟩
    rw [FractionalIdeal.coeIdeal_bot] at hu
    exact (u : (FractionalIdeal (𝓞 K)⁰ K)ˣ).ne_zero hu
  rw [Modulus.DirichletCharacter.idealValue, Modulus.rayClass, dif_neg h]
  rfl

/-- Every `χ : I^S → 𝕋` admitting a modulus (a Weber character) is an ideal Hecke character. -/
theorem IdealHeckeCharacter.exists_of_admitsModulus {S : Finset (HeightOneSpectrum (𝓞 K))}
    (χ : idealsAwayFrom K S →* Circle) (h : AdmitsModulus χ) :
    ∃ ψ : IdealHeckeCharacter K S, ψ.toMonoidHom = χ :=
  ⟨⟨χ, h.isAdmissibleHom⟩, rfl⟩

/-- Real example: the ideal Hecke character `I ↦ N(I)^{it}`. It is no Weber character in general
(`not_admitsModulus_normCharacter`). -/
def IdealHeckeCharacter.norm (S : Finset (HeightOneSpectrum (𝓞 K))) (t : ℝ) :
    IdealHeckeCharacter K S where
  toMonoidHom := normCharacter (S : Set (HeightOneSpectrum (𝓞 K))) t
  isAdmissibleHom := isAdmissibleHom_normCharacter (S : Set (HeightOneSpectrum (𝓞 K))) t

/-- The continuous character `a ↦ exp(i t log ‖a_w‖)` of `I_K` at an infinite place `w`. -/
def normCharacterAt (w : InfinitePlace K) (t : ℝ) : IdeleGroup K →ₜ* Circle where
  toFun a := Circle.exp (t * Real.log ‖((a.1 w : (w.Completion)ˣ) : w.Completion)‖)
  map_one' := by
    change Circle.exp (t * Real.log ‖((1 : (w.Completion)ˣ) : w.Completion)‖) = 1
    rw [Units.val_one, norm_one, Real.log_one, mul_zero, Circle.exp_zero]
  map_mul' a b := by
    change Circle.exp (t * Real.log ‖((a.1 w * b.1 w : (w.Completion)ˣ) : w.Completion)‖) = _
    rw [Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (a.1 w).ne_zero)
      (norm_ne_zero_iff.2 (b.1 w).ne_zero), mul_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul (Continuous.log
    (continuous_norm.comp (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst)))
    fun a => norm_ne_zero_iff.2 (a.1 w).ne_zero))

/-- The norm character `a ↦ exp(i t log c(a))` of `I_K`, `c` the content. -/
def contentCharacterHom (t : ℝ) : IdeleGroup K →* Circle where
  toFun a := Circle.exp (t * Real.log (IdeleGroup.content K a))
  map_one' := by
    rw [(IdeleGroup.content K).map_one]
    change Circle.exp (t * Real.log 1) = 1
    rw [Real.log_one, mul_zero, Circle.exp_zero]
  map_mul' a b := by
    rw [(IdeleGroup.content K).map_mul]
    change Circle.exp (t * Real.log ((IdeleGroup.content K a : ℝ) * IdeleGroup.content K b)) = _
    rw [Real.log_mul (IdeleGroup.content K a).2.ne' (IdeleGroup.content K b).2.ne', mul_add,
      Circle.exp_add]

/-- The norm character `a ↦ exp(i t log c(a))` as a continuous character of `I_K`; it is
continuous since `c = ∏_{w | ∞} ‖a_w‖^{mult w}` on the open subgroup `I_∅` of `I_K`. -/
def contentCharacter (t : ℝ) : IdeleGroup K →ₜ* Circle where
  toMonoidHom := contentCharacterHom t
  continuous_toFun := by
    have := IdeleGroup.isTopologicalGroup K
    refine continuous_of_continuousAt_one (contentCharacterHom (K := K) t) ?_
    have hU : (IdeleGroup.supportedOn K ∅ : Set (IdeleGroup K)) ∈ 𝓝 1 :=
      (IdeleGroup.isOpen_supportedOn K ∅).mem_nhds (one_mem _)
    have hg : Continuous fun a : IdeleGroup K => Circle.exp (t * Real.log
        (∏ w : InfinitePlace K, ‖((a.1 w : (w.Completion)ˣ) : w.Completion)‖ ^ w.mult)) :=
      Circle.exp.continuous.comp (continuous_const.mul (Continuous.log
        (continuous_finsetProd _ fun w _ => (continuous_norm.comp (Units.continuous_val.comp
          ((continuous_apply w).comp continuous_fst))).pow _)
        fun a => (Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.2 (a.1 w).ne_zero) _).ne'))
    refine hg.continuousAt.congr (Filter.eventually_of_mem hU fun a ha => ?_)
    change _ = Circle.exp (t * Real.log ((∏ w : InfinitePlace K,
      ‖((a.1 w : (w.Completion)ˣ) : w.Completion)‖ ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((a.2.1 v : (v.adicCompletion K)ˣ) :
          v.adicCompletion K)‖))
    rw [finprod_congr fun v => (FiniteIdeleGroup.mem_units_iff_norm_eq_one K v _).1
      (ha v (Finset.notMem_empty v)), finprod_one, mul_one]

/-- The norm character `a ↦ exp(i t log c(a))` is a Hecke character for every `t ∈ ℝ`: it is
continuous, and it is trivial on `K^×` by the product formula `c(K^×) = 1`. -/
theorem contentCharacter_mem_heckeCharacters (t : ℝ) :
    (contentCharacter t : PontryaginDual (IdeleGroup K)) ∈ heckeCharacters K := fun x => by
  change Circle.exp (t * Real.log (IdeleGroup.content K (IdeleGroup.principal K x))) = 1
  rw [IdeleGroup.content_principal K x]
  change Circle.exp (t * Real.log 1) = 1
  rw [Real.log_one, mul_zero, Circle.exp_zero]

/-- `c(a) = N(id(a))⁻¹` for an idèle with trivial components at the infinite places. -/
theorem IdeleGroup.content_eq_inv_absNorm (a : IdeleGroup K) (h : ∀ w, a.1 w = 1) :
    (IdeleGroup.content K a : ℝ) = ((FractionalIdeal.absNorm
      ((FiniteIdeleGroup.fractionalIdeal a.2 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹ := by
  let N : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* ℝ := (Rat.castHom ℝ).toMonoidHom.comp
    ((FractionalIdeal.absNorm (R := 𝓞 K) (K := K)).toMonoidHom.comp (Units.coeHom _))
  have hN (v : HeightOneSpectrum (𝓞 K)) : N (primeIdealUnit v) = Ideal.absNorm v.asIdeal := by
    change ((FractionalIdeal.absNorm (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) = _
    rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
  have hf : Function.HasFiniteMulSupport fun v =>
      primeIdealUnit v ^ (-WithZero.log (Valued.v (a.2.1 v : v.adicCompletion K))) :=
    (Filter.eventually_cofinite.1 a.2.2).subset fun v hv h => Function.mem_mulSupport.1 hv <| by
      rw [adicCompletionIntegers.mem_units_iff_valued_eq_one.1 h, WithZero.log_one, neg_zero,
        zpow_zero]
  change (∏ w : InfinitePlace K, ‖((a.1 w : (w.Completion)ˣ) : w.Completion)‖ ^ w.mult) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ =
      (N (∏ᶠ v, primeIdealUnit v ^ (-WithZero.log (Valued.v (a.2.1 v : v.adicCompletion K)))))⁻¹
  rw [N.map_finprod hf, ← finprod_inv_distrib]
  simp only [h, Units.val_one, norm_one, one_pow, Finset.prod_const_one, one_mul]
  refine finprod_congr fun v => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v (a.2.1 v : v.adicCompletion K) = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 (a.2.1 v).ne_zero)).symm⟩
  rw [map_zpow, hN, FinitePlace.norm_def, hk, WithZero.log_exp, zpow_neg, inv_inv,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change (((Ideal.absNorm v.asIdeal : NNReal) ^ k : NNReal) : ℝ) = _
  push_cast
  rfl

/-- The norm characters correspond: `exp(-it log c(a)) = N(id(a))^{it}` for an idèle `a` that is `1`
at the infinite places, and so for all idèles that are `1` at `S ∪ S_∞`. -/
theorem contentCharacter_eq_norm {S : Finset (HeightOneSpectrum (𝓞 K))} (t : ℝ) (a : IdeleGroup K)
    (h : ∀ w, a.1 w = 1) (I : idealsAwayFrom K (S : Set (HeightOneSpectrum (𝓞 K))))
    (hI : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = FiniteIdeleGroup.fractionalIdeal a.2) :
    contentCharacter (-t) a = (IdealHeckeCharacter.norm S t).toMonoidHom I := by
  change Circle.exp (-t * Real.log (IdeleGroup.content K a)) = Circle.exp (t * Real.log
    (FractionalIdeal.absNorm ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℚ))
  rw [IdeleGroup.content_eq_inv_absNorm a h, hI, Real.log_inv, neg_mul_neg]

/-- `a ↦ exp(i π log ‖a_w‖ / log 2)` is a continuous character of `I_K` that is not a Hecke
character: it sends the principal idèle `2` to `exp(iπ) = -1`. -/
theorem normCharacterAt_notMem_heckeCharacters (w : InfinitePlace K) :
    (normCharacterAt w (Real.pi / Real.log 2) : PontryaginDual (IdeleGroup K)) ∉
      heckeCharacters K := by
  intro h
  have h2 := h (Units.mk0 2 two_ne_zero)
  change Circle.exp (Real.pi / Real.log 2 * Real.log ‖algebraMap K w.Completion 2‖) = 1 at h2
  have hn : ‖algebraMap K w.Completion 2‖ = 2 := by
    rw [InfinitePlace.Completion.algebraMap_apply, InfinitePlace.Completion.norm_coe]
    exact_mod_cast InfinitePlace.map_natCast w 2
  rw [hn, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'] at h2
  exact Circle.exp_pi_ne_one h2

/-- The character `normCharacterAt w t` sees only the infinite place `w`, so it is unramified
outside the empty set. -/
theorem normCharacterAt_isUnramifiedOutside_empty (w : InfinitePlace K) (t : ℝ) :
    IdeleGroup.IsUnramifiedOutside (normCharacterAt w t : PontryaginDual (IdeleGroup K)) ∅ :=
  fun a ha => by
    change Circle.exp (t * Real.log ‖((a.1 w : (w.Completion)ˣ) : w.Completion)‖) = 1
    rw [ha.1 w, Units.val_one, norm_one, Real.log_one, mul_zero, Circle.exp_zero]

/-- Unramified outside `S` implies unramified outside any `T ⊇ S`. -/
theorem IdeleGroup.IsUnramifiedOutside.mono {ψ : PontryaginDual (IdeleGroup K)}
    {S T : Finset (HeightOneSpectrum (𝓞 K))} (h : IdeleGroup.IsUnramifiedOutside ψ S)
    (hST : S ⊆ T) : IdeleGroup.IsUnramifiedOutside ψ T := fun a ha =>
  h a ⟨ha.1, fun v hv => ha.2.1 v (hST hv), fun v hv => by
    by_cases hvT : v ∈ T
    · rw [ha.2.1 v hvT]; exact one_mem _
    · exact ha.2.2 v hvT⟩

/-- The ideal of the idèle `π_v` is the prime `p_v`. -/
theorem FiniteIdeleGroup.fractionalIdeal_uniformizerAt (v : HeightOneSpectrum (𝓞 K)) :
    FiniteIdeleGroup.fractionalIdeal (IdeleGroup.uniformizerAt K v).2 = primeIdealUnit v := by
  classical
  show ∏ᶠ u : HeightOneSpectrum (𝓞 K), primeIdealUnit u ^ (-WithZero.log (Valued.v
    (((IdeleGroup.uniformizerAt K v).2.1 u : (u.adicCompletion K)ˣ) : u.adicCompletion K))) = _
  rw [finprod_eq_single _ v fun u hu => ?_]
  · dsimp only [IdeleGroup.uniformizerAt, RestrictedProduct.mulSingle]
    rw [Pi.mulSingle_eq_same, Units.val_mk0, valuedAdicCompletion_eq_valuation',
      (v.valuation_exists_uniformizer' K).choose_spec, WithZero.log_exp, neg_neg, zpow_one]
  · dsimp only [IdeleGroup.uniformizerAt, RestrictedProduct.mulSingle]
    rw [Pi.mulSingle_eq_of_ne hu, Units.val_one, map_one, WithZero.log_one, neg_zero, zpow_zero]

/-- The idèle `π_v` is not a unit at `v`: it lies outside `∏_{u ∉ ∅} U_u`. -/
theorem IdeleGroup.uniformizerAt_notMem_integralUnitsAwayFrom (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup.uniformizerAt K v ∉ IdeleGroup.integralUnitsAwayFrom K ∅ := by
  classical
  intro h
  have h1 := adicCompletionIntegers.mem_units_iff_valued_eq_one.1 (h.2.2 v (Finset.notMem_empty v))
  dsimp only [IdeleGroup.uniformizerAt, RestrictedProduct.mulSingle] at h1
  rw [Pi.mulSingle_eq_same, Units.val_mk0, valuedAdicCompletion_eq_valuation',
    (v.valuation_exists_uniformizer' K).choose_spec, ← WithZero.exp_zero,
    WithZero.exp_inj] at h1
  exact absurd h1 (by norm_num)

/-- For the trivial Hecke character, `L_S(s, 1) = ∏_{v ∉ S} (1 - Np_v^{-s})^{-1} = ζ_{K,T}(s)` with
`T` the primes outside `S`. -/
theorem heckeLSeries_one (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    heckeLSeries 1 S s = partialDedekindZeta {v | v ∉ S} s := by
  show ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, _ =
    ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹
  refine tprod_congr fun v => ?_
  rw [Fin.prod_univ_one]
  change (1 - 1 * _)⁻¹ = _
  rw [one_mul]

/-- The content of the idèle `π_v` is `c(π_v) = |π|_v = Np_v^{-1}`. -/
theorem IdeleGroup.content_uniformizerAt (v : HeightOneSpectrum (𝓞 K)) :
    (IdeleGroup.content K (IdeleGroup.uniformizerAt K v) : ℝ) =
      ((Ideal.absNorm v.asIdeal : ℝ))⁻¹ := by
  classical
  show (∏ w : InfinitePlace K,
      ‖((IdeleGroup.uniformizerAt K v).1 w : w.Completion)‖ ^ w.mult) *
    ∏ᶠ u : HeightOneSpectrum (𝓞 K),
      ‖((IdeleGroup.uniformizerAt K v).2.1 u : u.adicCompletion K)‖ = _
  have h1 : ∀ w : InfinitePlace K,
      ‖((IdeleGroup.uniformizerAt K v).1 w : w.Completion)‖ = 1 := fun w => by
    change ‖(((1 : IdeleGroup K).1 w : (w.Completion)ˣ) : w.Completion)‖ = 1
    exact norm_one
  simp only [h1, one_pow, Finset.prod_const_one, one_mul]
  rw [finprod_eq_single _ v fun u hu => ?_]
  · dsimp only [IdeleGroup.uniformizerAt, RestrictedProduct.mulSingle]
    rw [Pi.mulSingle_eq_same, Units.val_mk0, FinitePlace.norm_def,
      valuedAdicCompletion_eq_valuation', (v.valuation_exists_uniformizer' K).choose_spec,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    change ((Ideal.absNorm v.asIdeal : NNReal) ^ (-1 : ℤ) : ℝ) = _
    rw [zpow_neg_one, NNReal.coe_natCast]
  · dsimp only [IdeleGroup.uniformizerAt, RestrictedProduct.mulSingle]
    rw [Pi.mulSingle_eq_of_ne hu, Units.val_one, norm_one]

/-- For the norm character `ψ = |·|^{it}` (`ψ(a) = exp(i t log c(a))`), `ψ(π_v) = Np_v^{-it}`, so
`L_S(s, |·|^{it}) = ζ_{K,T}(s + it)` with `T` the primes outside `S`. -/
theorem heckeLSeries_contentCharacter (t : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : ℂ) :
    heckeLSeries ⟨contentCharacter t, contentCharacter_mem_heckeCharacters t⟩ S s =
      partialDedekindZeta {v | v ∉ S} (s + t * Complex.I) := by
  show ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, _ =
    ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
      (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(s + t * Complex.I)))⁻¹
  refine tprod_congr fun v => ?_
  rw [Fin.prod_univ_one]
  change (1 - (Circle.exp (t * Real.log (IdeleGroup.content K
    (IdeleGroup.uniformizerAt K v.1))) : ℂ) * _)⁻¹ = _
  have hN : (Ideal.absNorm v.1.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Ideal.absNorm_ne_zero_of_nonZeroDivisors
      ⟨v.1.asIdeal, mem_nonZeroDivisors_of_ne_zero v.1.ne_bot⟩)
  rw [IdeleGroup.content_uniformizerAt, Real.log_inv, Circle.coe_exp, neg_add,
    Complex.cpow_add _ _ hN, Complex.cpow_def_of_ne_zero hN (-(t * Complex.I)),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), mul_comm (_ ^ (-s))]
  push_cast
  ring_nf

/-- For the principal character, `L(s, χ₀) = ∏_{p ∤ m} (1 - Np^{-s})^{-1} = ζ_{K,T}(s)` with `T`
the primes not dividing `m`. -/
theorem Modulus.DirichletCharacter.eulerLFunction_one (m : Modulus K) (s : ℂ) :
    (1 : m.DirichletCharacter).eulerLFunction s =
      partialDedekindZeta {v | v ∉ m.finite.support} s := by
  show ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ m.finite.support}, _ =
    ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ m.finite.support},
      (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹
  refine tprod_congr fun v => ?_
  have h : ∃ u : idealsAwayFrom K m.finiteSupport, ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = (v.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
    ⟨⟨primeIdealUnit v.1, Subgroup.subset_closure ⟨v.1, v.2, rfl⟩⟩, rfl⟩
  rw [Fin.prod_univ_one]
  beta_reduce
  rw [Modulus.DirichletCharacter.idealValue, Modulus.rayClass, dif_pos h]
  change (1 - 1 * _)⁻¹ = _
  rw [one_mul]

/-- Imprimitive relation: for `m ∣ n`, the L-function of the pull-back of `χ` to `C_n` is
`L(s, χ)` with the Euler factors at the primes dividing `n` (and not `m`) removed. -/
theorem Modulus.DirichletCharacter.eulerLFunction_comp_rayClassGroupMap {m n : Modulus K}
    (h : m ∣ n) (χ : m.DirichletCharacter) (s : ℂ) :
    Modulus.DirichletCharacter.eulerLFunction (χ.comp (Modulus.rayClassGroupMap h)) s =
      eulerProduct (d := 1) n.finite.support (fun v _ => χ.idealValue v.asIdeal) s := by
  refine tprod_congr fun v => ?_
  have hvm : v.1 ∉ m.finite.support := fun hm =>
    v.2 (Finsupp.support_mono (show m.finite ≤ n.finite ∧ _ from h).1 hm)
  have hn : ∃ u : idealsAwayFrom K n.finiteSupport, ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = (v.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
    ⟨⟨primeIdealUnit v.1, Subgroup.subset_closure ⟨v.1, v.2, rfl⟩⟩, rfl⟩
  have hm : ∃ u : idealsAwayFrom K m.finiteSupport, ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = (v.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
    ⟨⟨primeIdealUnit v.1, Subgroup.subset_closure ⟨v.1, hvm, rfl⟩⟩, rfl⟩
  have hu : Modulus.rayClassGroupMap h (QuotientGroup.mk hn.choose) =
      QuotientGroup.mk hm.choose :=
    congrArg QuotientGroup.mk
      (Subtype.ext (Units.ext (hn.choose_spec.trans hm.choose_spec.symm)))
  simp only [Fin.prod_univ_one]
  rw [Modulus.DirichletCharacter.idealValue, Modulus.DirichletCharacter.idealValue,
    Modulus.rayClass, Modulus.rayClass, dif_pos hn, dif_pos hm]
  simp only [Option.elim, MonoidHom.comp_apply, hu]

/-- Agreement of `Modulus.DirichletCharacter m` (`C_m →* ℂˣ`) with the source's definition: a
homomorphism `φ : I^{S(m)} → ℂ^×` is the pull-back of a unique Weber character modulo `m` exactly
when it vanishes on `i(K_{m,1}) ∩ I^{S(m)}`; the principal character `χ₀ = 1` takes only the
value `1` on `C_m`.
Catalogue: nt-def-weber-character. -/
theorem dirichletCharacter_agreement (m : Modulus K) :
    (∀ φ : idealsAwayFrom K m.finiteSupport →* ℂˣ,
      (∃! χ : Modulus.DirichletCharacter m, χ.comp (QuotientGroup.mk'
        (m.rayPrincipalIdeals.subgroupOf (idealsAwayFrom K m.finiteSupport))) = φ) ↔
        m.rayPrincipalIdeals.subgroupOf (idealsAwayFrom K m.finiteSupport) ≤ φ.ker) ∧
      ∀ c : m.rayClassGroup, (1 : Modulus.DirichletCharacter m) c = 1 := by
  refine ⟨fun φ => ⟨?_, fun h => ?_⟩, fun _ => rfl⟩
  · rintro ⟨χ, rfl, -⟩ x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff x).2 hx, map_one]
  · refine ⟨QuotientGroup.lift _ φ h, MonoidHom.ext fun _ => rfl, fun χ hχ => ?_⟩
    refine QuotientGroup.monoidHom_ext _ ?_
    rw [hχ]
    exact MonoidHom.ext fun _ => rfl

end NumberField

namespace NumberField.HeckePrepWitness

open NumberField IsDedekindDomain

instance fact_prime_five_prepWitness : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The finite prime `(5)` of `𝒪_ℚ`. -/
def primeFive : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨5, Nat.prime_five⟩

/-- The finite prime `(2)` of `𝒪_ℚ`. -/
def primeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩

/-- `5` as a unit of `ℚ`. -/
def five : ℚˣ := Units.mk0 5 (by norm_num)

/-- The prime-to-`5` part `q ↦ q·5^{-v_5(q)}` of a nonzero rational. -/
def unitPart : ℚˣ →* ℚˣ where
  toFun q := q * five ^ (-padicValRat 5 q)
  map_one' := by simp
  map_mul' q r := by
    rw [Units.val_mul, padicValRat.mul q.ne_zero r.ne_zero, neg_add, zpow_add,
      mul_mul_mul_comm]

theorem padicValRat_unitPart (q : ℚˣ) : padicValRat 5 (unitPart q : ℚ) = 0 := by
  change padicValRat 5 ((q : ℚ) * ((five ^ (-padicValRat 5 q) : ℚˣ) : ℚ)) = 0
  rw [Units.val_zpow_eq_zpow_val,
    padicValRat.mul q.ne_zero (zpow_ne_zero _ (by norm_num [five])),
    show ((five : ℚˣ) : ℚ) = ((5 : ℕ) : ℚ) by norm_num [five], padicValRat.zpow,
    padicValRat.self (by norm_num), mul_one, add_neg_cancel]

theorem norm_unitPart (q : ℚˣ) : ‖((unitPart q : ℚ) : ℚ_[5])‖ = 1 := by
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (unitPart q).ne_zero,
    padicValRat_unitPart, neg_zero, zpow_zero, Rat.cast_one]

/-- `q ↦ q·5^{-v_5(q)} ∈ ℤ_5^×`. -/
def toPadicIntUnits : ℚˣ →* ℤ_[5]ˣ where
  toFun q := PadicInt.mkUnits (norm_unitPart q)
  map_one' := Units.ext (Subtype.ext (by simp))
  map_mul' q r := Units.ext (Subtype.ext (by
    simp only [Units.val_mul, PadicInt.mkUnits_eq, PadicInt.coe_mul, map_mul, Padic.coe_mul]))

/-- `±1 ∈ ℤ^×` as a point of the circle. -/
def signToCircle : ℤˣ →* Circle where
  toFun u := if u = 1 then 1 else Circle.exp Real.pi
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · simp
    · simp
    · simp
    · have h1 : (-1 : ℤˣ) * -1 = 1 := by rw [neg_one_mul, neg_neg]
      have h2 : (-1 : ℤˣ) ≠ 1 := fun h => absurd (congrArg Units.val h) (by norm_num)
      change ite _ _ _ = ite _ _ _ * ite _ _ _
      rw [if_pos h1, if_neg h2, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

/-- The Legendre symbol `(·/5)` on `ℤ_5^×`, through `ℤ_5^× → (ℤ/5)^× → {±1}`. -/
def legendreFive : ℤ_[5]ˣ →* Circle :=
  signToCircle.comp ((quadraticChar (ZMod 5)).toUnitHom.comp
    (Units.map (PadicInt.toZMod : ℤ_[5] →+* ZMod 5).toMonoidHom))

/-- The absolute norm `N(I) ∈ ℚ^×` of an invertible fractional ideal of `ℚ`. -/
def idealNorm : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ →* ℚˣ :=
  Units.map (FractionalIdeal.absNorm : FractionalIdeal (𝓞 ℚ)⁰ ℚ →*₀ ℚ).toMonoidHom

/-- The character `I ↦ (N(I)/5)` of the invertible fractional ideals of `ℚ` (with `(5) ↦ 1`). -/
def legendreIdealChar : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ →* Circle :=
  (legendreFive.comp toPadicIntUnits).comp idealNorm

theorem unitPart_of_padicValRat {q : ℚˣ} (h : padicValRat 5 q = 0) : (unitPart q : ℚ) = q := by
  change (q : ℚ) * ((five ^ (-padicValRat 5 q) : ℚˣ) : ℚ) = q
  rw [h, neg_zero, zpow_zero, Units.val_one, mul_one]

theorem coe_toPadicIntUnits (q : ℚˣ) :
    (((toPadicIntUnits q : ℤ_[5]) : ℚ_[5])) = ((unitPart q : ℚ) : ℚ_[5]) := rfl

theorem legendreFive_of_eq_one {u : ℤ_[5]ˣ}
    (h : quadraticChar (ZMod 5) (PadicInt.toZMod (u : ℤ_[5])) = 1) : legendreFive u = 1 := by
  have hu : (quadraticChar (ZMod 5)).toUnitHom
      (Units.map (PadicInt.toZMod : ℤ_[5] →+* ZMod 5).toMonoidHom u) = 1 :=
    Units.ext ((MulChar.coe_toUnitHom _ _).trans h)
  change signToCircle _ = 1
  rw [MonoidHom.comp_apply, hu, map_one]

theorem legendreFive_of_eq_neg_one {u : ℤ_[5]ˣ}
    (h : quadraticChar (ZMod 5) (PadicInt.toZMod (u : ℤ_[5])) = -1) :
    legendreFive u = Circle.exp Real.pi := by
  have hu : (quadraticChar (ZMod 5)).toUnitHom
      (Units.map (PadicInt.toZMod : ℤ_[5] →+* ZMod 5).toMonoidHom u) = -1 :=
    Units.ext ((MulChar.coe_toUnitHom _ _).trans h)
  change signToCircle _ = _
  rw [MonoidHom.comp_apply, hu]
  exact if_neg (t := (1 : Circle)) (show (-1 : ℤˣ) ≠ 1 by decide)

/-- A rational `a` with `|a - 1|_5 < 1` (`a ≡ 1 mod 5`) has `(a/5) = 1`. -/
theorem legendreFive_toPadicIntUnits_of_norm_sub_lt (a : ℚˣ)
    (h : ‖(((a : ℚ) - 1 : ℚ) : ℚ_[5])‖ < 1) : legendreFive (toPadicIntUnits a) = 1 := by
  have hsum : (((a : ℚ) : ℚ) : ℚ_[5]) = 1 + (((a : ℚ) - 1 : ℚ) : ℚ_[5]) := by
    push_cast; ring
  have hna : ‖(((a : ℚ)) : ℚ_[5])‖ = 1 := by
    rw [hsum, Padic.add_eq_max_of_ne (by rw [norm_one]; exact h.ne'), norm_one,
      max_eq_left h.le]
  have hv : padicValRat 5 a = 0 := by
    rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero a.ne_zero] at hna
    have h5 : ((5 : ℕ) : ℚ) ^ (-padicValRat 5 a) = 1 := by exact_mod_cast hna
    rw [zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h5
    exact neg_eq_zero.1 h5
  apply legendreFive_of_eq_one
  have hker : (toPadicIntUnits a : ℤ_[5]) - 1 ∈
      RingHom.ker (PadicInt.toZMod : ℤ_[5] →+* ZMod 5) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    change ‖(((toPadicIntUnits a : ℤ_[5]) : ℚ_[5])) - 1‖ < 1
    rw [coe_toPadicIntUnits, unitPart_of_padicValRat hv]
    exact_mod_cast h
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hker
  rw [hker, MulChar.map_one]

/-- `(-1/5) = 1`: `-1 ≡ 2^2 mod 5`. -/
theorem legendreFive_toPadicIntUnits_neg_one : legendreFive (toPadicIntUnits (-1)) = 1 := by
  apply legendreFive_of_eq_one
  have hv : padicValRat 5 ((-1 : ℚˣ) : ℚ) = 0 := by
    rw [Units.val_neg, Units.val_one, padicValRat.neg, padicValRat.one]
  have h : (toPadicIntUnits (-1) : ℤ_[5]) = -1 := Subtype.ext (by
    rw [coe_toPadicIntUnits, unitPart_of_padicValRat hv]
    simp)
  rw [h, map_neg, map_one, show (-1 : ZMod 5) = 2 ^ 2 by decide]
  exact quadraticChar_sq_one' (by decide)

/-- The ideal norm of `(a)` is `|a|`. -/
theorem idealNorm_toPrincipalIdeal (a : ℚˣ) :
    (idealNorm (toPrincipalIdeal (𝓞 ℚ) ℚ a) : ℚ) = |(a : ℚ)| := by
  change FractionalIdeal.absNorm ((toPrincipalIdeal (𝓞 ℚ) ℚ a : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) :
    FractionalIdeal (𝓞 ℚ)⁰ ℚ) = _
  rw [coe_toPrincipalIdeal, FractionalIdeal.absNorm_span_singleton, Algebra.norm_self]
  rfl

/-- `v_{(5)}(x) < 1` on `ℚ` gives `|x|_5 < 1`. -/
theorem norm_lt_one_of_valuation_lt_one {x : ℚ} (h : primeFive.valuation ℚ x < 1) :
    ‖((x : ℚ) : ℚ_[5])‖ < 1 := by
  have h' := (Rat.HeightOneSpectrum.valuation_equiv_padicValuation primeFive).lt_one_iff_lt_one.1 h
  rw [show Rat.HeightOneSpectrum.primesEquiv primeFive = ⟨5, Nat.prime_five⟩ from
    Equiv.apply_symm_apply _ _] at h'
  by_cases hx : x = 0
  · simp [hx]
  · change (if x = 0 then 0 else WithZero.exp (-padicValRat 5 x)) < 1 at h'
    rw [if_neg hx, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h'
    rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hx]
    have : ((5 : ℕ) : ℚ) ^ (-padicValRat 5 x) < 1 :=
      zpow_lt_one_of_neg₀ (by norm_num) h'
    exact_mod_cast this

/-- The ideal norm of `(2)` is `2`. -/
theorem idealNorm_primeTwo : (idealNorm (primeIdealUnit primeTwo) : ℚ) = 2 := by
  change FractionalIdeal.absNorm ((primeTwo.asIdeal : Ideal (𝓞 ℚ)) :
    FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 2
  have h : primeTwo.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
    change (Ideal.span {((2 : ℕ) : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm = _
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Nat.cast_ofNat]
  rw [h, FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.absNorm_span_singleton,
    Algebra.norm_self, MonoidHom.id_apply, map_ofNat]
  norm_num

/-- The modulus `m = (5)` of `ℚ`: `m(5) = 1`, no other prime, no real place. -/
def modFive : Modulus ℚ where
  finite := Finsupp.single primeFive 1
  infinite := ∅
  isReal_of_mem _ h := absurd h (Finset.notMem_empty _)

/-- `(·/5)` kills `(a)` for every `a ∈ K_{m,1}`, `m = (5)`. -/
theorem legendreIdealChar_principal (a : ℚˣ) (ha : a ∈ modFive.unitsCongrOne) :
    legendreIdealChar (toPrincipalIdeal (𝓞 ℚ) ℚ a) = 1 := by
  have hv := ha.1 primeFive (by simp [modFive])
  have hv' : primeFive.valuation ℚ ((a : ℚ) - 1) < 1 := by
    refine hv.trans_lt ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp [modFive]
  have h1 := legendreFive_toPadicIntUnits_of_norm_sub_lt a (norm_lt_one_of_valuation_lt_one hv')
  change legendreFive (toPadicIntUnits (idealNorm _)) = 1
  rcases abs_choice (a : ℚ) with h | h
  · rw [show idealNorm (toPrincipalIdeal (𝓞 ℚ) ℚ a) = a from
      Units.ext ((idealNorm_toPrincipalIdeal a).trans h), h1]
  · rw [show idealNorm (toPrincipalIdeal (𝓞 ℚ) ℚ a) = -1 * a from
      Units.ext (by rw [idealNorm_toPrincipalIdeal, h]; simp), map_mul, map_mul,
      legendreFive_toPadicIntUnits_neg_one, h1, one_mul]

/-- The quadratic Hecke character `(·/5)` of `ℚ`, unramified outside `5`: the ideal `(q)`, `q > 0`
prime to `5`, goes to the Legendre symbol `(q/5)`. It admits the modulus `(5)`, hence is
admissible (Milne, *Class field theory*, Ch. V, Example 1.1(c), Remark 4.8); it is not trivial
(`chiFive_prepWitness_primeTwo`).
Catalogue: nt-def-hecke-character-2. -/
def chiFive_prepWitness : IdealHeckeCharacter ℚ {primeFive} where
  toMonoidHom := legendreIdealChar.comp (idealsAwayFrom ℚ _).subtype
  isAdmissibleHom := AdmitsModulus.isAdmissibleHom
    ⟨modFive, Finset.coe_subset.2 Finsupp.support_single_subset, fun x hx => by
      obtain ⟨a, ha, hax⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hx)
      change legendreIdealChar (x : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) = 1
      rw [← hax, legendreIdealChar_principal a ha]⟩

/-- `(2)` lies in `I^S`, `S = {(5)}`. -/
theorem primeIdealUnit_primeTwo_mem :
    primeIdealUnit primeTwo ∈ idealsAwayFrom ℚ (({primeFive} : Finset _) : Set _) :=
  Subgroup.subset_closure ⟨primeTwo, fun h => by
    have := Rat.HeightOneSpectrum.primesEquiv.symm.injective (Finset.mem_singleton.1 h)
    exact absurd (congrArg Subtype.val this) (by decide), rfl⟩

/-- Nondegeneracy: `χ((2)) = (2/5) = -1`. -/
theorem chiFive_prepWitness_primeTwo :
    chiFive_prepWitness.toMonoidHom ⟨_, primeIdealUnit_primeTwo_mem⟩ =
      Circle.exp Real.pi := by
  change legendreFive (toPadicIntUnits (idealNorm (primeIdealUnit primeTwo))) = _
  have h2 : idealNorm (primeIdealUnit primeTwo) = Units.mk0 2 two_ne_zero :=
    Units.ext idealNorm_primeTwo
  have hv : padicValRat 5 ((Units.mk0 2 two_ne_zero : ℚˣ) : ℚ) = 0 := by
    rw [Units.val_mk0, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by norm_num), Nat.cast_zero]
  have hu : (toPadicIntUnits (Units.mk0 2 two_ne_zero) : ℤ_[5]) = 2 := Subtype.ext (by
    rw [coe_toPadicIntUnits, unitPart_of_padicValRat hv]
    change ((2 : ℚ) : ℚ_[5]) = (((2 : ℕ) : ℤ_[5]) : ℚ_[5])
    rw [PadicInt.coe_natCast]
    norm_num)
  rw [h2]
  apply legendreFive_of_eq_neg_one
  rw [hu, map_ofNat]
  exact quadraticChar_neg_one_iff_not_isSquare.2 (by decide)

/-- The ideal Hecke character `(·/5)` is not trivial. -/
theorem chiFive_prepWitness_ne_one : chiFive_prepWitness.toMonoidHom ≠ 1 :=
  fun h => Circle.exp_pi_ne_one (chiFive_prepWitness_primeTwo.symm.trans
    (DFunLike.congr_fun h _))

end NumberField.HeckePrepWitness

end
