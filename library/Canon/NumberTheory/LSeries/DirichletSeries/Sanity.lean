import Canon.NumberTheory.LSeries.DirichletSeries
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.DedekindDomain.Factorization

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal Filter Topology
open scoped nonZeroDivisors

/-- Example: `(s - 1)^{-2}` has pole order `2` at `s = 1` (take `n = 1`, `m = 2`).
Catalogue: nt-def-polar-density. -/
theorem Complex.hasPolarOrderAtOne_zpow_neg_two :
    Complex.HasPolarOrderAtOne (fun s => (s - 1) ^ (-2 : ℤ)) 2 := by
  refine ⟨1, one_pos, 2, fun s => (s - 1) ^ (-2 : ℤ), Set.univ, univ_mem,
    fun z _ => by fun_prop, fun z _ _ => (pow_one _).symm, ?_, by norm_num⟩
  rw [fun_meromorphicOrderAt_zpow_id_sub_const]
  rfl

/-- Non-instance: `(s - 1)^{-1}` does not have pole order `0` at `s = 1` (its pole order is `1`;
the power `n` must be positive).
Catalogue: nt-def-polar-density. -/
theorem Complex.not_hasPolarOrderAtOne_inv_zero :
    ¬ Complex.HasPolarOrderAtOne (fun s => (s - 1)⁻¹) 0 := by
  rintro ⟨n, hn, m, g, U, hU, hmer, hagree, hord, hδ⟩
  set F : ℂ → ℂ := fun z => (z - 1) ^ (-(n : ℤ)) with hF
  have hFg : ∀ z ∈ U, 1 < z.re → (g - F) z = 0 := by
    intro z hzU hz
    simp [hagree z hzU hz, hF, zpow_neg, zpow_natCast, inv_pow]
  have hmerF : MeromorphicAt F 1 := by rw [hF]; fun_prop
  have hsub : MeromorphicAt (g - F) 1 := (hmer 1 (mem_of_mem_nhds hU)).sub hmerF
  have hev : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1, (g - F) z = 0 := by
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z hzU hz
    exact hFg z hzU hz
  have : (𝓝[{z : ℂ | 1 < z.re}] (1 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [Complex.closure_setOfPred_lt_re])
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), (g - F) z = 0 :=
    hev.frequently.filter_mono (nhdsWithin_mono _ fun z hz (hz1 : z = 1) => by
      subst hz1
      simp at hz)
  have heq : g =ᶠ[𝓝[≠] (1 : ℂ)] F :=
    (hsub.frequently_zero_iff_eventuallyEq_zero.mp hfreq).mono fun z hz => sub_eq_zero.mp hz
  rw [meromorphicOrderAt_congr heq, hF, fun_meromorphicOrderAt_zpow_id_sub_const] at hord
  have hmn : (n : ℤ) = m := by
    have := WithTop.coe_inj.mp hord
    omega
  have hm0 : (m : ℚ) = 0 := by
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have := hδ.symm
    rwa [div_eq_zero_iff, or_iff_left hn'] at this
  have : (n : ℤ) = 0 := by rw [hmn]; exact_mod_cast hm0
  omega

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- The `v`-adic order as a homomorphism on invertible fractional ideals. -/
private def countHom' (v : HeightOneSpectrum (𝓞 K)) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Multiplicative ℤ where
  toFun I := Multiplicative.ofAdd (count K v (I : FractionalIdeal (𝓞 K)⁰ K))
  map_one' := by simp [count_one]
  map_mul' I J := by
    rw [Units.val_mul, count_mul K v I.ne_zero J.ne_zero, ofAdd_add]

/-- The prime `v` as an invertible fractional ideal. -/
def primeUnit' (v : HeightOneSpectrum (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

/-- A prime `p ∉ S` lies in `I^S`. -/
private theorem primeUnit'_mem {S : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) : primeUnit' v ∈ idealsAwayFrom K S :=
  Subgroup.subset_closure ⟨v, hv, rfl⟩

/-- A prime `p ∈ S` does not lie in `I^S`. -/
private theorem primeUnit'_not_mem {S : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) : primeUnit' v ∉ idealsAwayFrom K S := by
  intro h
  have hle : idealsAwayFrom K S ≤ (countHom' K v).ker := by
    rw [idealsAwayFrom, Subgroup.closure_le]
    rintro J ⟨w, hw, hJ⟩
    have hwv : w ≠ v := by rintro rfl; exact hw hv
    simp [countHom', hJ, count_maximal_coprime K v hwv]
  have := hle h
  simp [countHom', primeUnit', count_self] at this

/-- `I^∅` is the whole group of invertible fractional ideals. -/
private theorem idealsAwayFrom_empty' : idealsAwayFrom K ∅ = ⊤ := by
  refine eq_top_iff.mpr fun I _ => ?_
  let f : HeightOneSpectrum (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ := fun v =>
    primeUnit' v ^ count K v (I : FractionalIdeal (𝓞 K)⁰ K)
  have hfin : Function.HasFiniteMulSupport f := by
    refine (Filter.eventually_cofinite.mp
      (finite_factors (I : FractionalIdeal (𝓞 K)⁰ K))).subset fun v hv => ?_
    intro hc
    exact hv (by simp only [f, hc, zpow_zero])
  have hI : I = ∏ᶠ v, f v := by
    apply Units.ext
    have := map_finprod (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)) hfin
    simp only [Units.coeHom_apply] at this
    rw [this]
    simp only [f, Units.val_zpow_eq_zpow_val, primeUnit', Units.val_mk0]
    exact (finprod_heightOneSpectrum_factorization' K I.ne_zero).symm
  rw [hI]
  exact finprod_induction (· ∈ idealsAwayFrom K ∅) (one_mem _) (fun _ _ => mul_mem)
    fun v => zpow_mem (primeUnit'_mem (Set.notMem_empty v)) _

/-- `I^{S(1)}` is the whole group of invertible fractional ideals. -/
private theorem idealsAwayFrom_one' (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    I ∈ idealsAwayFrom K (1 : Modulus K).finiteSupport := by
  have : (1 : Modulus K).finiteSupport = ∅ := by
    show ((Finsupp.support (0 : HeightOneSpectrum (𝓞 K) →₀ ℕ) : Finset _) :
      Set (HeightOneSpectrum (𝓞 K))) = ∅
    simp
  rw [this, idealsAwayFrom_empty']
  trivial

open Classical in
/-- A single non-trivial local factor: with `d = 1`, `α(p_0) = c` and `α(p) = 0` for `p ≠ p_0`, the
Euler product over all primes is `(1 - c·Np_0^{-s})^{-1}`.
Catalogue: nt-def-euler-product. -/
theorem eulerProduct_single (v₀ : HeightOneSpectrum (𝓞 K)) (c s : ℂ) :
    eulerProduct ∅ (fun v (_ : Fin 1) => if v = v₀ then c else 0) s =
      (1 - c * (Ideal.absNorm v₀.asIdeal : ℂ) ^ (-s))⁻¹ := by
  unfold eulerProduct
  rw [tprod_eq_mulSingle ⟨v₀, Finset.notMem_empty v₀⟩]
  · simp
  · intro b hb
    have : b.1 ≠ v₀ := fun h => hb (Subtype.ext h)
    simp [this]

open Classical in
/-- The exceptional set is excluded: the same data with `S = {p_0}` give the Euler product `1`.
Catalogue: nt-def-euler-product. -/
theorem eulerProduct_single_excluded (v₀ : HeightOneSpectrum (𝓞 K)) (c s : ℂ) :
    eulerProduct {v₀} (fun v (_ : Fin 1) => if v = v₀ then c else 0) s = 1 := by
  unfold eulerProduct
  have : ∀ b : {v : HeightOneSpectrum (𝓞 K) // v ∉ ({v₀} : Finset _)},
      (∏ i : Fin 1, (1 - (if b.1 = v₀ then c else 0) *
        (Ideal.absNorm b.1.asIdeal : ℂ) ^ (-s)))⁻¹ = 1 := by
    intro b
    have : b.1 ≠ v₀ := fun h => b.2 (Finset.mem_singleton.mpr h)
    simp [this]
  simp only [this, tprod_one]

/-- Degenerate case: `ζ_{K,∅} = 1`.
Catalogue: nt-con-partial-zeta-function-k-t-s-over-a-set-of-primes. -/
theorem partialDedekindZeta_empty (s : ℂ) :
    partialDedekindZeta (∅ : Set (HeightOneSpectrum (𝓞 K))) s = 1 :=
  tprod_empty

/-- One prime: `ζ_{K,{p}}(s) = (1 - Np^{-s})^{-1}`.
Catalogue: nt-con-partial-zeta-function-k-t-s-over-a-set-of-primes. -/
theorem partialDedekindZeta_singleton (v₀ : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    partialDedekindZeta ({v₀} : Set (HeightOneSpectrum (𝓞 K))) s =
      (1 - (Ideal.absNorm v₀.asIdeal : ℂ) ^ (-s))⁻¹ := by
  unfold partialDedekindZeta
  rw [tprod_eq_mulSingle ⟨v₀, Set.mem_singleton v₀⟩]
  intro b hb
  exact absurd (Subtype.ext (Set.mem_singleton_iff.mp b.2)) hb

/-- Agreement: `ζ_{K,T}` is the Euler product with `d = 1`, `α(p) = 1` on `T` and `0` off `T`.
Catalogue: nt-con-partial-zeta-function-k-t-s-over-a-set-of-primes. -/
theorem partialDedekindZeta_eq_eulerProduct (T : Set (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    open Classical in
    partialDedekindZeta T s =
      eulerProduct ∅ (fun v (_ : Fin 1) => if v ∈ T then 1 else 0) s := by
  classical
  unfold partialDedekindZeta eulerProduct
  rw [tprod_subtype T (fun v => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹),
    ← (Equiv.subtypeUnivEquiv (fun v => Finset.notMem_empty v)).tprod_eq]
  refine tprod_congr fun v => ?_
  change T.mulIndicator _ (v : HeightOneSpectrum (𝓞 K)) = _
  by_cases hv : (v : HeightOneSpectrum (𝓞 K)) ∈ T
  · simp [hv]
  · simp [hv]

namespace Modulus

/-- The ray class of an integral ideal prime to `m` is its image in `C_m`.
Catalogue: nt-def-dirichlet-character-2. -/
theorem rayClass_eq_mk {m : Modulus K} (u : idealsAwayFrom K m.finiteSupport) {I : Ideal (𝓞 K)}
    (hu : ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = I) :
    m.rayClass I = some (QuotientGroup.mk u) := by
  have h : ∃ u : idealsAwayFrom K m.finiteSupport,
      ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = I := ⟨u, hu⟩
  unfold rayClass
  rw [dif_pos h]
  exact congrArg (fun x => (some (QuotientGroup.mk x) : Option m.rayClassGroup))
    (Subtype.ext (Units.ext (h.choose_spec.trans hu.symm)))

/-- Characterisation, easiest instance: on an integral ideal `a` prime to `m`, `χ(a)` is `χ` of
the class of `a` in `C_m`.
Catalogue: nt-def-dirichlet-character-2. -/
theorem DirichletCharacter.idealValue_eq {m : Modulus K} (χ : m.DirichletCharacter)
    (u : idealsAwayFrom K m.finiteSupport) {I : Ideal (𝓞 K)}
    (hu : ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = I) :
    χ.idealValue I = χ (QuotientGroup.mk u) := by
  simp [DirichletCharacter.idealValue, rayClass_eq_mk u hu]

/-- Extension by zero: `χ(p) = 0` for a prime `p ∣ m`.
Catalogue: nt-def-dirichlet-character-2. -/
theorem DirichletCharacter.idealValue_eq_zero {m : Modulus K} (χ : m.DirichletCharacter)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ m.finiteSupport) : χ.idealValue v.asIdeal = 0 := by
  have : m.rayClass v.asIdeal = none := by
    unfold rayClass
    rw [dif_neg]
    rintro ⟨u, hu⟩
    have : (u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = primeUnit' v := Units.ext hu
    exact primeUnit'_not_mem hv (this ▸ u.2)
  simp [DirichletCharacter.idealValue, this]

/-- Test (characters of `C_1` are class-group characters): a Dirichlet character modulo `1` takes
the value `1` at every nonzero principal ideal.
Catalogue: nt-def-dirichlet-character-2. -/
theorem DirichletCharacter.idealValue_span_singleton (χ : (1 : Modulus K).DirichletCharacter)
    {x : 𝓞 K} (hx : x ≠ 0) : χ.idealValue (Ideal.span {x}) = 1 := by
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  let a : Kˣ := Units.mk0 (x : K) hx'
  let u : idealsAwayFrom K (1 : Modulus K).finiteSupport :=
    ⟨toPrincipalIdeal (𝓞 K) K a, idealsAwayFrom_one' _⟩
  have hu : ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = Ideal.span {x} := by
    show ((toPrincipalIdeal (𝓞 K) K a : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = _
    rw [coe_toPrincipalIdeal, coeIdeal_span_singleton]
    rfl
  have hmk : (QuotientGroup.mk u : (1 : Modulus K).rayClassGroup) = 1 := by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    refine ⟨a, ⟨fun v hv => absurd hv ?_, fun w _ hw => absurd hw ?_⟩, rfl⟩
    · simp [show (1 : Modulus K).finite = 0 from rfl]
    · simp [show (1 : Modulus K).infinite = ∅ from rfl]
  rw [χ.idealValue_eq u hu, hmk, map_one, Units.val_one]

/-- Characterisation, easiest instance: if `p ∤ m` is the only ideal of norm `Np`, the coefficient
of `L(s, χ)` at `Np` is `χ(p)`.
Catalogue: nt-def-dirichlet-l-series-2. -/
theorem DirichletCharacter.coeff_absNorm_of_unique {m : Modulus K} (χ : m.DirichletCharacter)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ m.finiteSupport)
    (huniq : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = Ideal.absNorm v.asIdeal → I = v.asIdeal) :
    χ.coeff (Ideal.absNorm v.asIdeal) = χ (QuotientGroup.mk ⟨primeUnit' v, primeUnit'_mem hv⟩) := by
  classical
  unfold DirichletCharacter.coeff
  rw [finsum_eq_single _ v.asIdeal]
  · rw [finsum_eq_if, if_pos rfl]
    exact χ.idealValue_eq _ rfl
  · intro I hI
    rw [finsum_eq_if, if_neg fun h => hI (huniq I h)]

/-- For the trivial character modulo `1`, `L(s, χ) = ζ_K(s)` (Mathlib's Dedekind zeta
function) for every `s`.
Catalogue: nt-def-dirichlet-l-series-2. -/
theorem DirichletCharacter.LSeries_one (s : ℂ) :
    (1 : (1 : Modulus K).DirichletCharacter).LSeries s = dedekindZeta K s := by
  classical
  unfold DirichletCharacter.LSeries dedekindZeta
  refine LSeries_congr (fun {n} hn => ?_) s
  have hval : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = n →
      (1 : (1 : Modulus K).DirichletCharacter).idealValue I = 1 := by
    intro I hI
    have hI0 : I ≠ ⊥ := by
      rintro rfl; exact hn (by rw [← hI]; simp)
    let u : idealsAwayFrom K (1 : Modulus K).finiteSupport :=
      ⟨Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (coeIdeal_ne_zero.mpr hI0), idealsAwayFrom_one' _⟩
    rw [DirichletCharacter.idealValue_eq _ u rfl]
    simp
  have hfin := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n
  unfold DirichletCharacter.coeff
  rw [show (∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = n),
      (1 : (1 : Modulus K).DirichletCharacter).idealValue I) =
      ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = n}, (1 : ℂ) from
    finsum_congr fun I => finsum_congr fun hI => hval I hI]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hfin]
  rfl

open Classical in
/-- The unit ideal is the only integral ideal of norm `1` and lies in the trivial class: the
coefficient of `ζ(s, k)` at `1` is `1` for `k = 1` and `0` otherwise.
Catalogue: nt-def-partial-zeta-function. -/
theorem partialZetaCoeff_one (m : Modulus K) (k : m.rayClassGroup) :
    m.partialZetaCoeff k 1 = if k = 1 then 1 else 0 := by
  have htop : m.rayClass ⊤ = some 1 :=
    (rayClass_eq_mk (I := ⊤) 1 (by simp [coeIdeal_top])).trans (by rw [QuotientGroup.mk_one])
  unfold partialZetaCoeff
  split_ifs with hk
  · subst hk
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨⊤, by simp, htop⟩⟩⟩
    rw [Ideal.absNorm_eq_one_iff.mp a.2.1, Ideal.absNorm_eq_one_iff.mp b.2.1]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨I, h1, h2⟩ => hk ?_⟩
    rw [Ideal.absNorm_eq_one_iff.mp h1, htop] at h2
    exact (Option.some_injective _ h2).symm

/-- If the class group `C_1` is trivial, `ζ(s, 1) = ζ_K(s)` for the modulus `1`.
Catalogue: nt-def-partial-zeta-function. -/
theorem partialZeta_one_of_subsingleton [Subsingleton (1 : Modulus K).rayClassGroup] (s : ℂ) :
    (1 : Modulus K).partialZeta 1 s = dedekindZeta K s := by
  unfold partialZeta dedekindZeta
  refine LSeries_congr (fun {n} hn => ?_) s
  unfold partialZetaCoeff
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun I => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩)
  have hI0 : I ≠ ⊥ := by
    rintro rfl; exact hn (by rw [← h]; simp)
  rw [rayClass_eq_mk ⟨Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (coeIdeal_ne_zero.mpr hI0),
    idealsAwayFrom_one' _⟩ rfl]
  exact congrArg some (Subsingleton.elim _ _)

end Modulus

/-- Degenerate case: the empty set of primes has polar density `0` (`ζ_{K,∅} = 1`).
Catalogue: nt-def-polar-density. -/
theorem hasPolarDensity_empty :
    HasPolarDensity (∅ : Set (HeightOneSpectrum (𝓞 K))) 0 := by
  refine ⟨1, one_pos, 0, fun _ => 1, Set.univ, univ_mem, fun z _ => MeromorphicAt.const 1 z,
    fun z _ _ => by simp [partialDedekindZeta_empty], ?_, by simp⟩
  classical
  rw [meromorphicOrderAt_const, if_neg one_ne_zero]
  rfl

end NumberField

end
