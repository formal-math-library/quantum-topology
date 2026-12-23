import Canon.NumberTheory.ClassFieldTheory.IdeleClass
import Canon.NumberTheory.ClassFieldTheory.IdeleClass.Sanity
import Mathlib.RingTheory.DedekindDomain.Factorization

noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped RestrictedProduct nonZeroDivisors

namespace NT.Witnesses.NumberTheory.ClassFieldTheory.IdeleClass

variable {K : Type*} [Field K] [NumberField K]

/-- The `v`-component of the principal idèle of `x` has valuation `v(x)`. -/
theorem valued_principal (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v (((IdeleGroup.principal K x).2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      v.valuation K x := by
  rw [← valuedAdicCompletion_eq_valuation']
  rfl

/-- `id((r)) = (r)` for a nonzero integer `r` of `K`. -/
theorem fractionalIdeal_principal_of_integer (r : 𝓞 K) (hr : r ≠ 0) (u : Kˣ)
    (hu : (u : K) = algebraMap (𝓞 K) K r) :
    FiniteIdeleGroup.fractionalIdeal (IdeleGroup.principal K u).2 =
      toPrincipalIdeal (𝓞 K) K u := by
  have hJ : (Ideal.span {r} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Submodule.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hr
  have hI : ((Ideal.span {r} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hJ
  have hexp (v : HeightOneSpectrum (𝓞 K)) : -WithZero.log (Valued.v
      (((IdeleGroup.principal K u).2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K)) =
      FractionalIdeal.count K v ((Ideal.span {r} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [valued_principal, hu, valuation_of_algebraMap, intValuation_if_neg _ hr, WithZero.log_exp,
      neg_neg, FractionalIdeal.count_coe K v hJ]
  have hfin : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) =>
      primeIdealUnit v ^ FractionalIdeal.count K v
        ((Ideal.span {r} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    (Filter.eventually_cofinite.1 (FractionalIdeal.finite_factors
      ((Ideal.span {r} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))).subset fun v hv h =>
        Function.mem_mulSupport.1 hv (by rw [h, zpow_zero])
  show ∏ᶠ v, primeIdealUnit v ^ (-WithZero.log (Valued.v
    (((IdeleGroup.principal K u).2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K))) = _
  refine (finprod_congr fun v => congrArg (primeIdealUnit v ^ ·) (hexp v)).trans ?_
  apply Units.ext
  have hmap := (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)).map_finprod hfin
  simp only [Units.coeHom_apply] at hmap
  rw [coe_toPrincipalIdeal, hu, ← FractionalIdeal.coeIdeal_span_singleton, hmap]
  conv_rhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (hI := hI)]
  refine finprod_congr fun v => ?_
  rw [Units.val_zpow_eq_zpow_val]
  rfl

/-- `id((x)) = (x)`: the ideal of a principal idèle is the principal fractional ideal. -/
theorem fractionalIdeal_principal (x : Kˣ) :
    FiniteIdeleGroup.fractionalIdeal (IdeleGroup.principal K x).2 =
      toPrincipalIdeal (𝓞 K) K x := by
  obtain ⟨n, d, hd, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (x : K)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hinj := IsFractionRing.injective (𝓞 K) K
  have hdK : algebraMap (𝓞 K) K d ≠ 0 := (map_ne_zero_iff _ hinj).2 hd0
  have hn0 : n ≠ 0 := by
    rintro rfl; rw [map_zero, zero_div] at hx; exact x.ne_zero hx.symm
  have hnK : algebraMap (𝓞 K) K n ≠ 0 := (map_ne_zero_iff _ hinj).2 hn0
  have hx' : x = Units.mk0 _ hnK * (Units.mk0 _ hdK)⁻¹ :=
    Units.ext (by rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0,
      ← hx, div_eq_mul_inv])
  let f : Kˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    (FiniteIdeleGroup.fractionalIdeal (K := K)).comp ((MonoidHom.snd _ _).comp
      (IdeleGroup.principal K))
  have key : ∀ (u : Kˣ), f u = toPrincipalIdeal (𝓞 K) K u ↔
      FiniteIdeleGroup.fractionalIdeal (IdeleGroup.principal K u).2 =
        toPrincipalIdeal (𝓞 K) K u := fun _ => Iff.rfl
  rw [← key, hx', map_mul, map_mul, map_inv, map_inv]
  exact congrArg₂ (· * ·)
    (fractionalIdeal_principal_of_integer n hn0 _ rfl)
    (congrArg _ (fractionalIdeal_principal_of_integer d hd0 _ rfl))

/-- Chinese remainder theorem in `K`: finitely many `c_v ∈ K` are approximated simultaneously. -/
theorem exists_valuation_sub_le (s : Finset (HeightOneSpectrum (𝓞 K)))
    (c : HeightOneSpectrum (𝓞 K) → K) (γ : HeightOneSpectrum (𝓞 K) → WithZero (Multiplicative ℤ))
    (hγ : ∀ v, γ v ≠ 0) : ∃ y : K, ∀ v ∈ s, v.valuation K (y - c v) ≤ γ v := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ s c
  choose! r hr using hb
  have hb0 : (b : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbK : algebraMap (𝓞 K) K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hb0
  have hvb (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (algebraMap (𝓞 K) K b) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 hbK
  have he (v : HeightOneSpectrum (𝓞 K)) : ∃ e : ℕ,
      WithZero.exp (-(e : ℤ)) ≤ γ v * v.valuation K (algebraMap (𝓞 K) K b) := by
    refine ⟨(-WithZero.log (γ v * v.valuation K (algebraMap (𝓞 K) K b))).toNat, ?_⟩
    conv_rhs => rw [← WithZero.exp_log (mul_ne_zero (hγ v) (hvb v))]
    exact WithZero.exp_le_exp.2 (by omega)
  choose e he using he
  obtain ⟨z, hz⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s)
    (fun v => v.asIdeal) e (fun v _ => v.prime)
    (fun v _ w _ h e => h (HeightOneSpectrum.ext e)) (fun v => r v)
  refine ⟨algebraMap (𝓞 K) K z / algebraMap (𝓞 K) K b, fun v hv => ?_⟩
  have hrv : algebraMap (𝓞 K) K (r v) = algebraMap (𝓞 K) K b * c v := by
    rw [hr v hv, Algebra.smul_def]
  rw [show algebraMap (𝓞 K) K z / algebraMap (𝓞 K) K b - c v =
      algebraMap (𝓞 K) K (z - r v) / algebraMap (𝓞 K) K b by
    rw [map_sub, hrv, sub_div, mul_div_cancel_left₀ _ hbK], map_div₀, valuation_of_algebraMap,
    div_le_iff₀ (zero_lt_iff.2 (hvb v))]
  exact ((intValuation_le_pow_iff_mem v _ _).2 (hz v hv)).trans (he v)

/-- `Valued.v` on the image of `K` in `K_v` is `v`. -/
theorem valued_algebraMap (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x := by
  rw [← valuedAdicCompletion_eq_valuation']
  rfl

/-- The ball `{y : v(y - b) < exp(-n)}` of `K_v` is open. -/
theorem isOpen_valued_sub_lt (v : HeightOneSpectrum (𝓞 K)) (b : v.adicCompletion K) (n : ℕ) :
    IsOpen {y : v.adicCompletion K | Valued.v (y - b) < WithZero.exp (-(n : ℤ))} := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hc : Valued.v ((algebraMap K (v.adicCompletion K) π) ^ n) = WithZero.exp (-(n : ℤ)) := by
    rw [map_pow, valued_algebraMap, hπ, ← WithZero.exp_nsmul, smul_neg, nsmul_one]
  rw [← hc]
  have := (Valued.isOpen_ball _ (Valued.v.restrict
    ((algebraMap K (v.adicCompletion K) π) ^ n))).preimage
      (continuous_sub_right b)
  simpa only [Set.preimage_ofPred_eq, Valuation.restrict_lt_iff] using this

/-- Approximation at the finite primes dividing `m`: some `y ∈ K` has `y a_v ∈ U^{(m(p))}`. -/
theorem exists_finite_approx (m : Modulus K) (a : IdeleGroup K) : ∃ y : K, y ≠ 0 ∧
    ∀ v, 0 < m.finite v → Valued.v (algebraMap K (v.adicCompletion K) y *
      ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) ≤
        WithZero.exp (-(m.finite v : ℤ)) := by
  have hc (v : HeightOneSpectrum (𝓞 K)) : ∃ c : K, Valued.v (algebraMap K (v.adicCompletion K) c *
      ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) <
        WithZero.exp (-(m.finite v : ℤ)) := by
    have hopen := (isOpen_valued_sub_lt v 1 (m.finite v)).preimage
      (continuous_mul_const ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K))
    obtain ⟨c, hc⟩ := (denseRange_algebraMap K v).exists_mem_open hopen
      ⟨(((a.2.1 v)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K), by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Units.inv_mul, sub_self, map_zero]
        exact WithZero.exp_pos⟩
    exact ⟨c, hc⟩
  choose c hc using hc
  obtain ⟨y, hy⟩ := exists_valuation_sub_le m.finite.support c
    (fun v => WithZero.exp (-(m.finite v : ℤ)) /
      Valued.v ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K))
    fun v => div_ne_zero WithZero.exp_ne_zero ((Valuation.ne_zero_iff _).2 (a.2.1 v).ne_zero)
  have hyv : ∀ v, 0 < m.finite v → Valued.v (algebraMap K (v.adicCompletion K) y *
      ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) ≤
        WithZero.exp (-(m.finite v : ℤ)) := by
    intro v hv
    have h1 := hy v (Finsupp.mem_support_iff.2 hv.ne')
    have hav : Valued.v ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (a.2.1 v).ne_zero
    rw [show algebraMap K (v.adicCompletion K) y *
        ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1 =
        algebraMap K (v.adicCompletion K) (y - c v) *
          ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) +
        (algebraMap K (v.adicCompletion K) (c v) *
          ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) by rw [map_sub]; ring]
    refine Valuation.map_add_le _ ?_ (hc v).le
    rw [map_mul, valued_algebraMap, ← le_div_iff₀ (zero_lt_iff.2 hav)]
    exact h1
  by_cases h0 : y = 0
  · refine ⟨1, one_ne_zero, fun v hv => absurd (hyv v hv) ?_⟩
    rw [h0, map_zero, zero_mul, zero_sub, Valuation.map_neg, map_one, not_le,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  · exact ⟨y, h0, hyv⟩

/-- Signs at the real places: some `z ≡ 1 mod m_0` has prescribed signs `sign r_w`. -/
theorem exists_sign_approx (m : Modulus K) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, w.IsReal → r w ≠ 0) : ∃ z : K,
      (∀ v, 0 < m.finite v → v.valuation K (z - 1) ≤ WithZero.exp (-(m.finite v : ℤ))) ∧
        ∀ w (hw : w.IsReal), 0 < InfinitePlace.embedding_of_isReal hw z * r w := by
  classical
  let e : InfinitePlace K → K := fun w => if 0 < r w then 1 else -1
  obtain ⟨t, ht⟩ := (InfinitePlace.denseRange_algebraMap_pi (K := K)).exists_dist_lt
    (fun w => WithAbs.toAbs w.1 (e w)) one_pos
  have hts (w : InfinitePlace K) (hw : w.IsReal) :
      0 < InfinitePlace.embedding_of_isReal hw t * r w := by
    have h := (dist_pi_lt_iff one_pos).1 ht w
    rw [dist_eq_norm] at h
    change w (e w - t) < 1 at h
    rw [← InfinitePlace.norm_embedding_of_isReal hw, map_sub, Real.norm_eq_abs, abs_lt] at h
    by_cases hpos : 0 < r w
    · have he : e w = 1 := if_pos hpos
      rw [he, map_one] at h
      exact mul_pos (by linarith) hpos
    · have he : e w = -1 := if_neg hpos
      rw [he, map_neg, map_one] at h
      exact mul_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.1 hpos) (hr w hw))
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) t
  have hd0 : algebraMap (𝓞 K) K d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (nonZeroDivisors.ne_zero hd)
  have hn : algebraMap (𝓞 K) K n = t * algebraMap (𝓞 K) K d := by
    rw [← hnd, div_mul_cancel₀ _ hd0]
  have hm0 : m.finiteIdeal ≠ ⊥ := by
    rw [← Submodule.zero_eq_bot, Modulus.finiteIdeal, Finsupp.prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot
  obtain ⟨μ, hμ, hμ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0
  have hμK : algebraMap (𝓞 K) K μ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hμ0
  let q : K := algebraMap (𝓞 K) K (μ * (μ * (n * d)))
  have hq (w : InfinitePlace K) (hw : w.IsReal) :
      0 < InfinitePlace.embedding_of_isReal hw q * r w := by
    have hφ := (InfinitePlace.embedding_of_isReal hw).injective.ne hμK
    have hφd := (InfinitePlace.embedding_of_isReal hw).injective.ne hd0
    rw [map_zero] at hφ hφd
    have : InfinitePlace.embedding_of_isReal hw q * r w =
        (InfinitePlace.embedding_of_isReal hw (algebraMap (𝓞 K) K μ) *
          InfinitePlace.embedding_of_isReal hw (algebraMap (𝓞 K) K d)) *
        (InfinitePlace.embedding_of_isReal hw (algebraMap (𝓞 K) K μ) *
          InfinitePlace.embedding_of_isReal hw (algebraMap (𝓞 K) K d)) *
        (InfinitePlace.embedding_of_isReal hw t * r w) := by
      simp only [q, map_mul, hn]; ring
    rw [this]
    exact mul_pos (mul_self_pos.2 (mul_ne_zero hφ hφd)) (hts w hw)
  obtain ⟨C, hC⟩ := exists_nat_gt (∑ w : InfinitePlace K, (w q)⁻¹)
  have hC' (w : InfinitePlace K) : (w q)⁻¹ < C :=
    (Finset.single_le_sum (fun w _ => inv_nonneg.2 (AbsoluteValue.nonneg _ _))
      (Finset.mem_univ w)).trans_lt hC
  refine ⟨1 + C * q, fun v hv => ?_, fun w hw => ?_⟩
  · rw [add_sub_cancel_left, show (C : K) * q = algebraMap (𝓞 K) K (C * (μ * (μ * (n * d)))) by
      rw [map_mul, map_natCast], valuation_of_algebraMap,
      intValuation_le_pow_iff_mem]
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finsupp.mem_support_iff.2 hv.ne'))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hμ))
  · have hqr := hq w hw
    have hq0 : InfinitePlace.embedding_of_isReal hw q ≠ 0 := fun h => by
      rw [h, zero_mul] at hqr; exact lt_irrefl 0 hqr
    have hwq : |InfinitePlace.embedding_of_isReal hw q| = w q := by
      rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal]
    have hpos : 0 < w q := hwq ▸ abs_pos.2 hq0
    have hCq : 1 < C * |InfinitePlace.embedding_of_isReal hw q| := by
      rw [hwq, ← inv_mul_cancel₀ hpos.ne']
      exact mul_lt_mul_of_pos_right (hC' w) hpos
    rw [map_add, map_one, map_mul, map_natCast]
    rcases lt_or_gt_of_ne (hr w hw) with hneg | hpos'
    · have : InfinitePlace.embedding_of_isReal hw q < 0 := by
        by_contra h; have h := not_lt.1 h; nlinarith
      rw [abs_of_neg this] at hCq
      exact mul_pos_of_neg_of_neg (by linarith) hneg
    · have : 0 < InfinitePlace.embedding_of_isReal hw q := by
        by_contra h; have h := not_lt.1 h; nlinarith
      exact mul_pos (by positivity) hpos'

/-- The real embedding of the `w`-component of the principal idèle of `x`. -/
theorem embedding_principal (x : Kˣ) {w : InfinitePlace K} (hw : w.IsReal) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (((IdeleGroup.principal K x).1 w : (w.Completion)ˣ) : w.Completion) =
      InfinitePlace.embedding_of_isReal hw (x : K) := by
  change InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
    ((WithAbs.toAbs w.1 (x : K) : WithAbs w.1) : w.Completion) = _
  rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
  rfl

/-- `x a ∈ I_m` as soon as `x a_v ∈ U^{(m(p))}` at the finite `p ∣ m` and `x a_w > 0` at the real
`w ∣ m`. -/
theorem principal_mul_mem (m : Modulus K) (a : IdeleGroup K) (x : Kˣ)
    (hf : ∀ v, 0 < m.finite v → Valued.v (algebraMap K (v.adicCompletion K) x *
      ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) ≤
        WithZero.exp (-(m.finite v : ℤ)))
    (hi : ∀ w (hw : w.IsReal), w ∈ m.infinite → 0 < InfinitePlace.embedding_of_isReal hw (x : K) *
      InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a.1 w : w.Completion)) :
    IdeleGroup.principal K x * a ∈ m.ideleCongrSubgroup := by
  refine show _ ∧ _ from ⟨fun v hv => show _ ∧ _ from ⟨?_, hf v hv⟩, fun w hw hm => ?_⟩
  · have hε : WithZero.exp (-(m.finite v : ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have h := Valuation.map_add_eq_of_lt_left
      (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))
      (x := 1) (y := algebraMap K (v.adicCompletion K) x *
        ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1)
      (by rw [map_one]; exact (hf v hv).trans_lt hε)
    rw [add_sub_cancel, map_one] at h
    exact h
  · show 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      ((((IdeleGroup.principal K x).1 w * a.1 w : (w.Completion)ˣ)) : w.Completion)
    rw [Units.val_mul, map_mul, embedding_principal]
    exact hi w hw hm

/-- `I = K^× I_m` (Milne, Proposition 4.7 and Remark 4.11): every idèle is a principal idèle
times an idèle of `I_m`. -/
theorem exists_principal_mul_mem (m : Modulus K) (a : IdeleGroup K) :
    ∃ x : Kˣ, IdeleGroup.principal K x * a ∈ m.ideleCongrSubgroup := by
  classical
  obtain ⟨y, hy0, hy⟩ := exists_finite_approx m a
  obtain ⟨z, hzf, hzi⟩ := exists_sign_approx m (fun w => if hw : w.IsReal then
      InfinitePlace.embedding_of_isReal hw y *
        InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a.1 w : w.Completion) else 1)
    fun w hw => by
      rw [dif_pos hw]
      exact mul_ne_zero ((map_ne_zero _).2 hy0) ((map_ne_zero _).2 (a.1 w).ne_zero)
  have hf : ∀ v, 0 < m.finite v → Valued.v (algebraMap K (v.adicCompletion K) (z * y) *
      ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) ≤
        WithZero.exp (-(m.finite v : ℤ)) := by
    intro v hv
    have hz1 : Valued.v (algebraMap K (v.adicCompletion K) z) ≤ 1 := by
      rw [valued_algebraMap, show z = (z - 1) + 1 by ring]
      refine (Valuation.map_add _ _ _).trans (max_le ((hzf v hv).trans ?_) (map_one _).le)
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    rw [map_mul, show algebraMap K (v.adicCompletion K) z * algebraMap K (v.adicCompletion K) y *
        ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1 =
        algebraMap K (v.adicCompletion K) z * (algebraMap K (v.adicCompletion K) y *
          ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) +
        algebraMap K (v.adicCompletion K) (z - 1) by rw [map_sub, map_one]; ring]
    refine Valuation.map_add_le _ ?_ (by rw [valued_algebraMap]; exact hzf v hv)
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hz1).trans (hy v hv)
  have hi : ∀ w (hw : w.IsReal), w ∈ m.infinite →
      0 < InfinitePlace.embedding_of_isReal hw (z * y) *
        InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a.1 w : w.Completion) := by
    intro w hw _
    have := hzi w hw
    rw [dif_pos hw] at this
    rw [map_mul, mul_assoc]
    exact this
  by_cases h0 : z * y = 0
  · refine ⟨1, principal_mul_mem m a 1 (fun v hv => absurd (hf v hv) ?_) fun w hw _ => ?_⟩
    · rw [h0, map_zero, zero_mul, zero_sub, Valuation.map_neg, map_one, not_le,
        ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    · have := hi w hw (by exact absurd (hzi w hw) (by
        rw [show z = 0 from (mul_eq_zero.1 h0).resolve_right hy0, map_zero, zero_mul]
        exact lt_irrefl 0))
      exact absurd this (by rw [h0, map_zero, zero_mul]; exact lt_irrefl 0)
  · exact ⟨Units.mk0 _ h0, principal_mul_mem m a _ hf hi⟩

/-- The finite part of a product of idèles. -/
theorem snd_mul (a b : IdeleGroup K) : (a * b).2 = a.2 * b.2 := rfl

/-- The finite part of `1`. -/
theorem snd_one : (1 : IdeleGroup K).2 = 1 := rfl

/-- `I_n ⊆ I_m` for `m ∣ n`. -/
theorem ideleCongrSubgroup_mono {m n : Modulus K} (h : m ∣ n) :
    n.ideleCongrSubgroup ≤ m.ideleCongrSubgroup := by
  have hf : m.finite ≤ n.finite := (show _ ∧ m.infinite ⊆ n.infinite from h).1
  have hi : m.infinite ⊆ n.infinite := (show m.finite ≤ n.finite ∧ _ from h).2
  rintro b ⟨h1, h2⟩
  refine show _ ∧ _ from ⟨fun v hv => ?_, fun w hw hm => h2 w hw (hi hm)⟩
  obtain ⟨h3, h4⟩ := h1 v (hv.trans_le (hf v))
  exact show _ ∧ _ from ⟨h3, h4.trans (WithZero.exp_le_exp.2 (by have := hf v; omega))⟩

/-- For `b ∈ I_m`, `id(b)` is prime to `m`. -/
theorem fractionalIdeal_mem (m : Modulus K) {b : IdeleGroup K} (hb : b ∈ m.ideleCongrSubgroup) :
    FiniteIdeleGroup.fractionalIdeal b.2 ∈ idealsAwayFrom K m.finiteSupport := by
  show ∏ᶠ v, primeIdealUnit v ^ (-WithZero.log
    (Valued.v ((b.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K))) ∈ _
  refine finprod_induction (· ∈ idealsAwayFrom K m.finiteSupport) (one_mem _)
    (fun _ _ => mul_mem) fun v => ?_
  by_cases hv : v ∈ m.finiteSupport
  · obtain ⟨h1, -⟩ := hb.1 v (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv))
    rw [h1, WithZero.log_one, neg_zero, zpow_zero]
    exact one_mem _
  · have hp : primeIdealUnit v ∈ idealsAwayFrom K m.finiteSupport :=
      Subgroup.subset_closure ⟨v, hv, rfl⟩
    exact zpow_mem hp _

/-- `id(b) ∈ I^{S(m)}` for `b ∈ I_m`. -/
def idealOf (m : Modulus K) (b : IdeleGroup K) (hb : b ∈ m.ideleCongrSubgroup) :
    idealsAwayFrom K m.finiteSupport :=
  ⟨FiniteIdeleGroup.fractionalIdeal b.2, fractionalIdeal_mem m hb⟩

/-- `[id(b)] = [id(x b)]` in `C_m` when `b, x b ∈ I_m`, `x ∈ K^×`. -/
theorem mk_idealOf_eq (m : Modulus K) {b b' : IdeleGroup K} (hb : b ∈ m.ideleCongrSubgroup)
    (hb' : b' ∈ m.ideleCongrSubgroup) (x : Kˣ) (h : b' = IdeleGroup.principal K x * b) :
    (QuotientGroup.mk (idealOf m b hb) : m.rayClassGroup) =
      QuotientGroup.mk (idealOf m b' hb') := by
  have hx : x ∈ m.unitsCongrOne := by
    rw [← Modulus.principal_mem_ideleCongrSubgroup_iff,
      show IdeleGroup.principal K x = b' * b⁻¹ by rw [h, mul_inv_cancel_right]]
    exact mul_mem hb' (inv_mem hb)
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have : (((idealOf m b hb)⁻¹ * idealOf m b' hb' : idealsAwayFrom K m.finiteSupport) :
      (FractionalIdeal (𝓞 K)⁰ K)ˣ) = toPrincipalIdeal (𝓞 K) K x := by
    show (FiniteIdeleGroup.fractionalIdeal b.2)⁻¹ * FiniteIdeleGroup.fractionalIdeal b'.2 = _
    rw [h, snd_mul, map_mul, fractionalIdeal_principal, mul_left_comm, inv_mul_cancel,
      mul_one]
  rw [this]
  exact ⟨x, hx, rfl⟩

/-- A chosen `x_m(a) ∈ K^×` with `x_m(a) a ∈ I_m`. -/
def approxUnit (m : Modulus K) (a : IdeleGroup K) : Kˣ := (exists_principal_mul_mem m a).choose

theorem approxUnit_spec (m : Modulus K) (a : IdeleGroup K) :
    IdeleGroup.principal K (approxUnit m a) * a ∈ m.ideleCongrSubgroup :=
  (exists_principal_mul_mem m a).choose_spec

/-- `ψ_m(a) = [id(x a)]` for the chosen `x` with `x a ∈ I_m`. -/
def psiFun (m : Modulus K) (a : IdeleGroup K) : m.rayClassGroup :=
  QuotientGroup.mk (idealOf m _ (approxUnit_spec m a))

/-- `ψ_m(a) = [J]` whenever `x a ∈ I_m` and `J = id(x a)`, for any `x ∈ K^×`. -/
theorem psiFun_eq (m : Modulus K) (a : IdeleGroup K) (x : Kˣ)
    (hx : IdeleGroup.principal K x * a ∈ m.ideleCongrSubgroup)
    (J : idealsAwayFrom K m.finiteSupport)
    (hJ : (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      FiniteIdeleGroup.fractionalIdeal (IdeleGroup.principal K x * a).2) :
    psiFun m a = QuotientGroup.mk J := by
  refine (mk_idealOf_eq m (approxUnit_spec m a) hx (x * (approxUnit m a)⁻¹) ?_).trans ?_
  · rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  · exact congrArg _ (Subtype.ext hJ.symm)

/-- `ψ_m : I → C_m`. -/
def psiHom (m : Modulus K) : IdeleGroup K →* m.rayClassGroup where
  toFun := psiFun m
  map_one' := by
    refine (psiFun_eq m 1 1 (by rw [map_one, mul_one]; exact one_mem _) 1 ?_).trans
      (QuotientGroup.mk_one _)
    rw [map_one, mul_one, snd_one, map_one]; rfl
  map_mul' a b := by
    have hab : IdeleGroup.principal K (approxUnit m a * approxUnit m b) * (a * b) =
        (IdeleGroup.principal K (approxUnit m a) * a) *
          (IdeleGroup.principal K (approxUnit m b) * b) := by
      rw [map_mul, mul_mul_mul_comm]
    refine (psiFun_eq m (a * b) _ (hab ▸ mul_mem (approxUnit_spec m a) (approxUnit_spec m b))
      (idealOf m _ (approxUnit_spec m a) * idealOf m _ (approxUnit_spec m b)) ?_).trans
        (QuotientGroup.mk_mul _ _ _)
    rw [hab, snd_mul, map_mul]; rfl

/-- `π_{n,m} ∘ ψ_n = ψ_m` for `m ∣ n`. -/
theorem rayClassGroupMap_psiHom {m n : Modulus K} (h : m ∣ n) (a : IdeleGroup K) :
    Modulus.rayClassGroupMap h (psiHom n a) = psiHom m a :=
  (psiFun_eq m a (approxUnit n a) (ideleCongrSubgroup_mono h (approxUnit_spec n a))
    ⟨_, fractionalIdeal_mem m (ideleCongrSubgroup_mono h (approxUnit_spec n a))⟩ rfl).symm

/-- `U_v` is open in `K_v^×`. -/
theorem isOpen_units (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Set (v.adicCompletion K)ˣ) :=
  have hO : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.isOpen_valuationSubring _
  (Units.continuous_val.isOpen_preimage _ hO).inter (Units.continuous_coe_inv.isOpen_preimage _ hO)

/-- `W_m(p) = U^{(m(p))}` is open in `K_v^×`. -/
theorem isOpen_localUnitsCongrOne (m : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen (m.localUnitsCongrOne v : Set (v.adicCompletion K)ˣ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    ((Units.continuous_val.isOpen_preimage _ (isOpen_valued_sub_lt v 1 (m.finite v))).mem_nhds
      (by simp only [Set.mem_preimage, Units.val_one, sub_self, Set.mem_ofPred_eq, map_zero]
          exact WithZero.exp_pos)) fun u hu => ?_)
  have hu : Valued.v ((u : v.adicCompletion K) - 1) < WithZero.exp (-(m.finite v : ℤ)) := hu
  have h1 : Valued.v ((u : v.adicCompletion K) - 1) < 1 :=
    hu.trans_le (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have h := Valuation.map_add_eq_of_lt_left
    (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))
    (x := 1) (y := (u : v.adicCompletion K) - 1) (by rw [map_one]; exact h1)
  rw [add_sub_cancel, map_one] at h
  exact ⟨h, hu.le⟩

omit [NumberField K] in
/-- `W_m(p) = ℝ_{>0}` is open in `K_p^×` at a real `p`. -/
theorem isOpen_unitsPos {w : InfinitePlace K} (hw : w.IsReal) :
    IsOpen (InfinitePlace.Completion.unitsPos hw : Set (w.Completion)ˣ) :=
  isOpen_Ioi.preimage
    ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).continuous.comp
      Units.continuous_val)

/-- Each `ψ_m` has open kernel: it contains the open `W_m ∩ ∏ U_v`. -/
theorem isOpen_ker_psiHom (m : Modulus K) : IsOpen ((psiHom m).ker : Set (IdeleGroup K)) := by
  have : Fact (∀ v : HeightOneSpectrum (𝓞 K), IsOpen
      ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ)) :=
    ⟨isOpen_units⟩
  have : ContinuousMul (IdeleGroup K) := inferInstanceAs (ContinuousMul
    ((Π w : InfinitePlace K, (w.Completion)ˣ) × Πʳ v : HeightOneSpectrum (𝓞 K),
      [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units]))
  let W : Set (IdeleGroup K) :=
    (⋂ w, ⋂ (hw : w.IsReal), ⋂ (_ : w ∈ m.infinite),
      (fun a : IdeleGroup K => a.1 w) ⁻¹' InfinitePlace.Completion.unitsPos hw) ∩
    (⋂ v ∈ m.finite.support, (fun a : IdeleGroup K => a.2.1 v) ⁻¹' m.localUnitsCongrOne v) ∩
    (Prod.snd ⁻¹' {f : FiniteIdeleGroup K |
      ∀ v, f.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units})
  have hW : IsOpen W := by
    refine ((isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun hw =>
      isOpen_iInter_of_finite fun _ => (isOpen_unitsPos hw).preimage
        ((continuous_apply w).comp continuous_fst)).inter
      (isOpen_biInter_finset fun v _ => (isOpen_localUnitsCongrOne m v).preimage
        ((RestrictedProduct.continuous_eval v).comp continuous_snd))).inter
      (continuous_snd.isOpen_preimage _ (RestrictedProduct.isOpen_forall_mem isOpen_units))
  have h1W : (1 : IdeleGroup K) ∈ W := by
    simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    exact ⟨⟨fun _ _ _ => one_mem _, fun _ _ => one_mem _⟩, fun _ => one_mem _⟩
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset (hW.mem_nhds h1W) fun a ha => ?_)
  simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage] at ha
  obtain ⟨⟨hinf, hfin⟩, hU⟩ := ha
  have ha : IdeleGroup.principal K 1 * a ∈ m.ideleCongrSubgroup := by
    rw [map_one, one_mul]
    exact show _ ∧ _ from ⟨fun v hv => hfin v (Finsupp.mem_support_iff.2 hv.ne'), hinf⟩
  refine (psiFun_eq m a 1 ha 1 ?_).trans (QuotientGroup.mk_one _)
  rw [map_one, one_mul]
  exact (FiniteIdeleGroup.fractionalIdeal_eq_one a.2 hU).symm

variable (K) in
/-- The canonical `ψ : I → lim_m C_m` of a number field `K` (Milne, Remark 4.11). -/
def rayClassLimitHom : IdeleGroup.RayClassLimitHom K where
  toHom := MonoidHom.codRestrict (MonoidHom.pi fun m => psiHom m) (rayClassLimit K)
    fun a _ _ h => rayClassGroupMap_psiHom h a
  isOpen_ker m := isOpen_ker_psiHom m
  map_principal x := Subtype.ext <| funext fun m =>
    (psiFun_eq m _ x⁻¹ (by rw [← map_mul, inv_mul_cancel, map_one]; exact one_mem _) 1
      (by rw [← map_mul, inv_mul_cancel, map_one, snd_one, map_one]; rfl)).trans
        (QuotientGroup.mk_one _)
  map_of_trivialAt m a J hinf hfin hJ := psiFun_eq m a 1
    (by
      rw [map_one, one_mul]
      refine show _ ∧ _ from ⟨fun v hv => ?_, fun w hw _ => ?_⟩
      · rw [hfin v (Finsupp.mem_support_iff.2 hv.ne')]; exact one_mem _
      · rw [hinf w]; exact one_mem _)
    J (by rw [map_one, one_mul]; exact hJ)

/-- **Model.** The canonical homomorphism `ψ : I_ℚ → lim_m C_m` for `K = ℚ`, with components
`ψ_m(a) = [id(x a)]`, `x ∈ ℚ^×`, `x a ∈ I_m` (Milne, *Class field theory*, V, Remark 4.11). -/
def ratRayClassLimitHom : IdeleGroup.RayClassLimitHom ℚ := rayClassLimitHom ℚ

end NT.Witnesses.NumberTheory.ClassFieldTheory.IdeleClass

end
