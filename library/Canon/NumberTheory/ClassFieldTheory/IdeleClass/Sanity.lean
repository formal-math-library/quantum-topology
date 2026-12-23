import Canon.Lemmas.ComplementaryLemmas.ClassField.WeakApproximation
import Canon.NumberTheory.ClassFieldTheory.IdeleClass
import Canon.NumberTheory.ClassFieldTheory.Modulus.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.FractionalIdeal.Norm

noncomputable section

open IsDedekindDomain HeightOneSpectrum Topology Filter
open scoped RestrictedProduct nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace InfinitePlace.Completion

omit [NumberField K] in
/-- `-1 ∉ W_m(p)` at a real prime `p`: `W_m(p)` is a proper subgroup of `K_p^×`.
Catalogue: nt-con-wm-p-the-modulus-neighbourhood-of-1-at-a-prime-dividing-m. -/
theorem neg_one_notMem_unitsPos {w : InfinitePlace K} (hw : w.IsReal) : -1 ∉ unitsPos hw := by
  show ¬ 0 < extensionEmbeddingOfIsReal hw ((-1 : (w.Completion)ˣ) : w.Completion)
  rw [Units.val_neg, Units.val_one, map_neg, map_one]
  norm_num

omit [NumberField K] in
/-- At a real prime, `a ∈ W_m(p)` or `-a ∈ W_m(p)` for every `a ∈ K_p^×` (index at most `2`).
Catalogue: nt-con-wm-p-the-modulus-neighbourhood-of-1-at-a-prime-dividing-m. -/
theorem mem_or_neg_mem_unitsPos {w : InfinitePlace K} (hw : w.IsReal) (a : (w.Completion)ˣ) :
    a ∈ unitsPos hw ∨ -a ∈ unitsPos hw := by
  show 0 < extensionEmbeddingOfIsReal hw (a : w.Completion) ∨
    0 < extensionEmbeddingOfIsReal hw ((-a : (w.Completion)ˣ) : w.Completion)
  rw [Units.val_neg, map_neg, neg_pos]
  exact (lt_or_gt_of_ne ((map_ne_zero _).2 a.ne_zero)).symm

end InfinitePlace.Completion

namespace Modulus

/-- At a finite prime `p ∤ m`, `W_m(p) = U_p^{(0)} = U_p`, the unit group of `O_p`.
Catalogue: nt-con-wm-p-the-modulus-neighbourhood-of-1-at-a-prime-dividing-m. -/
theorem localUnitsCongrOne_eq_units (m : Modulus K) (v : HeightOneSpectrum (𝓞 K))
    (h : m.finite v = 0) :
    m.localUnitsCongrOne v = (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  ext a
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨h1, -⟩ := ha
    exact adicCompletionIntegers.mem_units_iff_valued_eq_one.2 h1
  · have h1 := adicCompletionIntegers.mem_units_iff_valued_eq_one.1 ha
    refine show _ ∧ _ from ⟨h1, ?_⟩
    rw [h, Nat.cast_zero, neg_zero, WithZero.exp_zero]
    exact Valuation.map_sub_le _ h1.le (map_one _).le

/-- `K^× ∩ I_m = K_{m,1}`: the principal idèle of `x ∈ K^×` lies in `I_m` iff `x ∈ K_{m,1}`.
Catalogue: nt-con-im-the-id-les-satisfying-the-modulus-congruence-at-primes-di. -/
theorem principal_mem_ideleCongrSubgroup_iff (m : Modulus K) (x : Kˣ) :
    IdeleGroup.principal K x ∈ m.ideleCongrSubgroup ↔ x ∈ m.unitsCongrOne := by
  have hf (v : HeightOneSpectrum (𝓞 K)) : Valued.v ((((IdeleGroup.principal K x).2.1 v :
      (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) = v.valuation K ((x : K) - 1) := by
    rw [← valuedAdicCompletion_eq_valuation']
    change Valued.v (algebraMap K (v.adicCompletion K) x - 1) =
      Valued.v (algebraMap K (v.adicCompletion K) ((x : K) - 1))
    rw [map_sub (algebraMap K (v.adicCompletion K)), map_one (algebraMap K (v.adicCompletion K))]
  have hr (w : InfinitePlace K) (hw : w.IsReal) :
      InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        (((IdeleGroup.principal K x).1 w : (w.Completion)ˣ) : w.Completion) =
      InfinitePlace.embedding_of_isReal hw (x : K) := by
    change InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      ((WithAbs.toAbs w.1 (x : K) : WithAbs w.1) : w.Completion) = _
    rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine show _ ∧ _ from ⟨fun v hv => ?_, fun w hw hm => ?_⟩
    · obtain ⟨-, h⟩ := h1 v hv
      rwa [hf v] at h
    · have h := h2 w hw hm
      change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        (((IdeleGroup.principal K x).1 w : (w.Completion)ˣ) : w.Completion) at h
      rwa [hr w hw] at h
  · rintro ⟨h1, h2⟩
    refine show _ ∧ _ from ⟨fun v hv => show _ ∧ _ from ⟨?_, ?_⟩, fun w hw hm => ?_⟩
    · have hε : WithZero.exp (-(m.finite v : ℤ)) < 1 := by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      have h := Valuation.map_add_eq_of_lt_left
        (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))
        (x := 1) (y := (((IdeleGroup.principal K x).2.1 v : (v.adicCompletion K)ˣ) :
          v.adicCompletion K) - 1) (by rw [map_one, hf v]; exact (h1 v hv).trans_lt hε)
      rwa [add_sub_cancel, map_one] at h
    · rw [hf v]; exact h1 v hv
    · change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        (((IdeleGroup.principal K x).1 w : (w.Completion)ˣ) : w.Completion)
      rw [hr w hw]; exact h2 w hw hm

/-- `I_1 = I`: the modulus `1` imposes no congruence condition.
Catalogue: nt-con-im-the-id-les-satisfying-the-modulus-congruence-at-primes-di. -/
theorem ideleCongrSubgroup_one : (1 : Modulus K).ideleCongrSubgroup = ⊤ :=
  eq_top_iff.2 fun _ _ => show _ ∧ _ from
    ⟨fun v hv => absurd hv (by show ¬ 0 < (0 : HeightOneSpectrum (𝓞 K) →₀ ℕ) v; simp),
      fun _ _ hm => absurd hm (Finset.notMem_empty _)⟩

/-- `W_m = ∏_{p | ∞} K_p^× × ∏_{p finite} U_p^{(m(p))}` with positivity at the real `p ∣ m`.
Catalogue: nt-con-wm-the-id-les-in-im-that-are-units-away-from-m. -/
theorem mem_ideleUnitCongrSubgroup_iff (m : Modulus K) (a : IdeleGroup K) :
    a ∈ m.ideleUnitCongrSubgroup ↔ (∀ v, a.2.1 v ∈ m.localUnitsCongrOne v) ∧
      ∀ w (hw : w.IsReal), w ∈ m.infinite → a.1 w ∈ InfinitePlace.Completion.unitsPos hw := by
  rw [ideleUnitCongrSubgroup, Subgroup.mem_inf]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun v => ?_, h2⟩
    by_cases hv : 0 < m.finite v
    · exact h1 v hv
    · rw [localUnitsCongrOne_eq_units m v (by omega)]
      exact h3 v (by rw [Finsupp.notMem_support_iff]; omega)
  · rintro ⟨h1, h2⟩
    refine ⟨show _ ∧ _ from ⟨fun v _ => h1 v, h2⟩, fun v hv => ?_⟩
    have h := h1 v
    rwa [localUnitsCongrOne_eq_units m v (Finsupp.notMem_support_iff.1 hv)] at h

/-- `W_1 = ∏_{p | ∞} K_p^× × ∏_{p finite} U_p = I_∅`, not all of `I`.
Catalogue: nt-con-wm-the-id-les-in-im-that-are-units-away-from-m. -/
theorem ideleUnitCongrSubgroup_one :
    (1 : Modulus K).ideleUnitCongrSubgroup = IdeleGroup.supportedOn K ∅ := by
  rw [ideleUnitCongrSubgroup, ideleCongrSubgroup_one, top_inf_eq]
  rfl

variable {S : Set (HeightOneSpectrum (𝓞 K))} {G : Type*} [Group G]

/-- The quotient map `I^{S(m)} → C_m` admits the modulus `m`.
Catalogue: nt-def-homomorphism-admitting-a-modulus. -/
theorem isModulusFor_mk' (m : Modulus K) : m.IsModulusFor
    (QuotientGroup.mk' (m.rayPrincipalIdeals.subgroupOf (idealsAwayFrom K m.finiteSupport))) :=
  ⟨subset_rfl, (QuotientGroup.ker_mk' _).ge⟩

/-- The modulus `p_v`.
Catalogue: nt-def-homomorphism-admitting-a-modulus. -/
private def primeModulus (v : HeightOneSpectrum (𝓞 K)) : Modulus K :=
  ⟨Finsupp.single v 1, ∅, by simp⟩

/-- `p_v` is not a modulus for the trivial `χ : I^∅ → G`: a modulus must have support in `S`.
Catalogue: nt-def-homomorphism-admitting-a-modulus. -/
theorem not_isModulusFor_one_primeModulus (v : HeightOneSpectrum (𝓞 K)) :
    ¬ (primeModulus v).IsModulusFor (1 : idealsAwayFrom K ∅ →* G) := fun h =>
  Set.notMem_empty v (h.1 (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (by simp [primeModulus]))))

end Modulus

variable {S : Set (HeightOneSpectrum (𝓞 K))} {G : Type*} [Group G]

/-- The quotient map `χ = id : I^{S(m)} → C_m` admits a modulus.
Catalogue: nt-def-homomorphism-admitting-a-modulus. -/
theorem admitsModulus_mk' (m : Modulus K) : AdmitsModulus
    (QuotientGroup.mk' (m.rayPrincipalIdeals.subgroupOf (idealsAwayFrom K m.finiteSupport))) :=
  ⟨m, m.isModulusFor_mk'⟩

omit [NumberField K] in
/-- The support `S(1)` of the modulus `1` is empty, hence contained in any `S`. -/
private theorem finiteSupport_one_subset : (1 : Modulus K).finiteSupport ⊆ S := fun v hv =>
  absurd hv (by show v ∉ (((0 : HeightOneSpectrum (𝓞 K) →₀ ℕ).support : Set _)); simp)

/-- The trivial homomorphism `I^S → G` admits a modulus (the modulus `1`).
Catalogue: nt-def-homomorphism-admitting-a-modulus. -/
theorem admitsModulus_one : AdmitsModulus (1 : idealsAwayFrom K S →* G) :=
  ⟨1, finiteSupport_one_subset, fun _ _ => MonoidHom.mem_ker.2 rfl⟩

/-- The inclusion `I^∅ → I` admits no modulus: every `m` with `S(m) ⊆ ∅` has `2 ∈ K_{m,1}`, and
`(2) ≠ 1` because `2` is not a unit of `𝓞 K`.
Catalogue: nt-def-homomorphism-admitting-a-modulus. -/
theorem not_admitsModulus_subtype : ¬ AdmitsModulus (idealsAwayFrom K ∅).subtype := by
  rintro ⟨m, hS, hm⟩
  have h0 : m.finite = 0 := Finsupp.support_eq_empty.1 (Finset.coe_eq_empty.1
    (Set.subset_empty_iff.1 hS))
  have h2 : Units.mk0 (2 : K) two_ne_zero ∈ m.unitsCongrOne := show _ ∧ _ from
    ⟨fun v hv => absurd hv (by rw [h0]; exact lt_irrefl 0), fun w hw _ => by
      rw [Units.val_mk0, map_ofNat]; exact two_pos⟩
  have hmem : toPrincipalIdeal (𝓞 K) K (Units.mk0 2 two_ne_zero) ∈ idealsAwayFrom K ∅ := by
    rw [idealsAwayFrom_empty]; exact Subgroup.mem_top _
  have h := MonoidHom.mem_ker.1 (hm (show (⟨_, hmem⟩ : idealsAwayFrom K ∅) ∈
    m.rayPrincipalIdeals.subgroupOf (idealsAwayFrom K ∅) from ⟨_, h2, rfl⟩))
  rw [Subgroup.coe_subtype, Subgroup.coe_mk, toPrincipalIdeal_eq_iff, Units.val_one,
    ← FractionalIdeal.spanSingleton_one, FractionalIdeal.spanSingleton_eq_spanSingleton] at h
  obtain ⟨u, hu⟩ := h
  have hunit : IsUnit (2 : 𝓞 K) := IsUnit.of_mul_eq_one (u : 𝓞 K) <|
    RingOfIntegers.coe_injective <| by
      rw [map_mul, map_one, mul_comm, map_ofNat]
      simpa only [Units.smul_def, Algebra.smul_def, Units.val_mk0] using hu
  have h2K : ((2 : 𝓞 K) : K) = algebraMap ℚ K 2 := by simp only [map_ofNat]
  rw [isUnit_iff_norm, RingOfIntegers.coe_norm, h2K, Algebra.norm_algebraMap,
    abs_pow, abs_two] at hunit
  exact absurd hunit (ne_of_gt (one_lt_pow₀ one_lt_two Module.finrank_pos.ne'))

omit [NumberField K] in
/-- An element of `K_w`, `w ∣ ∞`, that is positive if `w` is real has `n`-th roots near `1` for all
large `n`. -/
theorem InfinitePlace.Completion.eventually_exists_pow_eq {w : InfinitePlace K} {z : w.Completion}
    (hz : z ≠ 0) (hpos : ∀ hw : w.IsReal, 0 < extensionEmbeddingOfIsReal hw z) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ y : w.Completion, y ^ n = z ∧ ‖y - 1‖ < δ := by
  rcases w.isReal_or_isComplex with hw | hw
  · have h : Tendsto (fun n : ℕ => Real.exp (Real.log (extensionEmbeddingOfIsReal hw z) / n)) atTop
        (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuous_exp.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat _)
    filter_upwards [h.eventually (Metric.ball_mem_nhds 1 hδ), eventually_ne_atTop 0] with n hn h0
    obtain ⟨y, hy⟩ := surjective_extensionEmbeddingOfIsReal hw
      (Real.exp (Real.log (extensionEmbeddingOfIsReal hw z) / n))
    refine ⟨y, (extensionEmbeddingOfIsReal hw).injective ?_, ?_⟩
    · rw [map_pow, hy, ← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h0),
        Real.exp_log (hpos hw)]
    · rwa [← (AddMonoidHomClass.isometry_iff_norm _).1 (isometry_extensionEmbeddingOfIsReal hw),
        map_sub, map_one, hy, ← dist_eq_norm]
  · have h : Tendsto (fun n : ℕ => Complex.exp (Complex.log (extensionEmbedding w z) / n)) atTop
        (𝓝 1) := by
      simpa [Function.comp_def] using
        (Complex.continuous_exp.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat _)
    filter_upwards [h.eventually (Metric.ball_mem_nhds 1 hδ), eventually_ne_atTop 0] with n hn h0
    obtain ⟨y, hy⟩ := surjective_extensionEmbedding_of_isComplex hw
      (Complex.exp (Complex.log (extensionEmbedding w z) / n))
    refine ⟨y, (extensionEmbedding w).injective ?_, ?_⟩
    · rw [map_pow, hy, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h0),
        Complex.exp_log ((map_ne_zero _).2 hz)]
    · rwa [← (AddMonoidHomClass.isometry_iff_norm _).1 (isometry_extensionEmbedding w),
        map_sub, map_one, hy, ← dist_eq_norm]

/-- `|x|_v ≤ N(p_v)^{-k}` if and only if `ord_v(x) ≥ k`. -/
theorem adicAbv_le_pow_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) (k : ℕ) :
    NumberField.HeightOneSpectrum.adicAbv K v x ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ k ↔
      v.valuation K x ≤ WithZero.exp (-(k : ℤ)) := by
  rw [← (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le,
    NumberField.HeightOneSpectrum.adicAbv_def,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change _ ↔ _ ≤ (Ideal.absNorm v.asIdeal : NNReal) ^ (-(k : ℤ))
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← NNReal.coe_le_coe]
  push_cast
  rfl

/-- A totally positive `a ∈ K^×` is near `b^n` at the infinite places for some `n` and some
`b ∈ K_{m,1}` near `1` there, a unit at the primes in `S`. -/
theorem exists_pow_near (S : Finset (HeightOneSpectrum (𝓞 K))) (m : Modulus K) (a : Kˣ)
    (ha : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      0 < InfinitePlace.embedding_of_isReal hw (a : K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : Kˣ) (n : ℕ), b ∈ m.unitsCongrOne ∧ (∀ v ∈ S, v.valuation K (b : K) = 1) ∧
      ∀ w : InfinitePlace K, w ((b : K) - 1) < ε ∧ w ((a / b ^ n : Kˣ) - 1 : K) < ε := by
  classical
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hc (w : InfinitePlace K) (x : K) : ‖algebraMap K w.Completion x‖ = w x := by
    rw [InfinitePlace.Completion.algebraMap_apply, InfinitePlace.Completion.norm_coe]
    rfl
  obtain ⟨n, hn⟩ := (eventually_all.2 fun w : InfinitePlace K =>
    InfinitePlace.Completion.eventually_exists_pow_eq (w := w)
      (z := algebraMap K w.Completion a) ((map_ne_zero _).2 a.ne_zero) (fun hw => by
        rw [InfinitePlace.Completion.algebraMap_apply,
          InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
        exact ha w hw) hε').exists
  choose y hy hy1 using hn
  have hy0 (w) : y w ≠ 0 := fun h => by
    have := hy1 w
    rw [h, zero_sub, norm_neg, norm_one] at this
    exact (this.trans_le (min_le_right _ _)).false
  have hN (v : HeightOneSpectrum (𝓞 K)) : 0 < (Ideal.absNorm v.asIdeal : ℝ)⁻¹ :=
    inv_pos.2 (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos)
  obtain ⟨b, hb, hbw⟩ := ComplementaryLemmas.WeakApproximation.exists_mem (F := K)
    (S ∪ m.finite.support) (a := fun _ => 1)
    (U := fun v => {x | ‖x - 1‖ < (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ max (m.finite v) 1})
    (fun v => (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds <| by
      rw [Set.mem_ofPred_eq, Pi.sub_apply, id_eq, sub_self, norm_zero]
      exact pow_pos (hN v) _)
    (b := y) (W := fun w => {x | ‖x - 1‖ < min ε 1 ∧ ‖algebraMap K w.Completion a / x ^ n - 1‖ < ε})
    (fun w => by
      refine inter_mem ?_ ?_
      · exact (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
          (hy1 w)
      · have : ContinuousAt (fun x => ‖algebraMap K w.Completion a / x ^ n - 1‖) (y w) :=
          ((continuousAt_const.div (continuousAt_id.pow n) (pow_ne_zero n (hy0 w))).sub
            continuousAt_const).norm
        refine this.eventually_lt continuousAt_const ?_
        rw [hy w, div_self ((map_ne_zero _).2 a.ne_zero), sub_self, norm_zero]
        exact hε)
  have hb1 (w : InfinitePlace K) : w (b - 1) < min ε 1 := by
    rw [← hc, map_sub, map_one]
    exact (hbw w).1
  have hb0 : b ≠ 0 := fun h => by
    obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    have := hb1 w
    rw [h, zero_sub, ← hc, map_neg, map_one, norm_neg, norm_one] at this
    exact (this.trans_le (min_le_right _ _)).false
  have hbv (v) (hv : v ∈ S ∪ m.finite.support) :
      v.valuation K (b - 1) ≤ WithZero.exp (-(max (m.finite v) 1 : ℕ) : ℤ) := by
    rw [← adicAbv_le_pow_iff, ← FinitePlace.norm_embedding, map_sub, map_one]
    exact (hb v hv).le
  refine ⟨Units.mk0 b hb0, n, ⟨fun v hv => ?_, fun w hw _ => ?_⟩, fun v hv => ?_, fun w => ⟨?_, ?_⟩⟩
  · refine (hbv v (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hv.ne'))).trans ?_
    rw [WithZero.exp_le_exp]
    omega
  · have h := (hb1 w).trans_le (min_le_right _ _)
    rw [← InfinitePlace.norm_embedding_of_isReal hw, map_sub, map_one, Real.norm_eq_abs,
      abs_lt] at h
    rw [Units.val_mk0]
    linarith
  · have h := Valuation.map_add_eq_of_lt_left (v.valuation K) (x := 1) (y := b - 1) (by
      rw [map_one]
      refine (hbv v (Finset.mem_union_left _ hv)).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega)
    simpa using h
  · exact (hb1 w).trans_le (min_le_left _ _)
  · have h := (hbw w).2
    rw [← map_pow, ← map_div₀, ← map_one (algebraMap K w.Completion), ← map_sub, hc] at h
    simpa using h

/-- A homomorphism that admits a modulus is admissible, for any topology on `G`.
Catalogue: nt-def-admissible-homomorphism-to-a-topological-abelian-group. -/
theorem AdmitsModulus.isAdmissibleHom [TopologicalSpace G]
    {χ : idealsAwayFrom K S →* G} (h : AdmitsModulus χ) : IsAdmissibleHom χ := by
  obtain ⟨m, hS, hm⟩ := h
  exact fun N hN => ⟨m, hS, 1, one_pos, fun a ha _ h => by
    rw [MonoidHom.mem_ker.1 (hm (Subgroup.mem_subgroupOf.2 ⟨a, ha, rfl⟩))]
    exact mem_of_mem_nhds hN⟩

/-- The trivial homomorphism `I^S → G` is admissible for any topology on `G`.
Catalogue: nt-def-admissible-homomorphism-to-a-topological-abelian-group. -/
theorem isAdmissibleHom_one [TopologicalSpace G] : IsAdmissibleHom (1 : idealsAwayFrom K S →* G) :=
  admitsModulus_one.isAdmissibleHom

section Finite

variable {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- For discrete `G` and finite `S`, admissible is the same as admitting a modulus.
Catalogue: nt-def-admissible-homomorphism-to-a-topological-abelian-group. -/
theorem isAdmissibleHom_iff_admitsModulus [TopologicalSpace G] [DiscreteTopology G]
    (χ : idealsAwayFrom K (S : Set (HeightOneSpectrum (𝓞 K))) →* G) :
    IsAdmissibleHom χ ↔ AdmitsModulus χ := by
  classical
  refine ⟨fun h => ?_, AdmitsModulus.isAdmissibleHom⟩
  obtain ⟨m, hS, ε, hε, hm⟩ := h {1} ((isOpen_discrete _).mem_nhds rfl)
  refine ⟨⟨m.finite, {w | w.IsReal}, fun w hw => (Finset.mem_filter.1 hw).2⟩, hS, fun x hx => ?_⟩
  obtain ⟨a, ha, hax⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hx)
  obtain ⟨b, n, hb, hbS, hbw⟩ := exists_pow_near S m a
    (fun w hw => ha.2 w hw (Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩)) hε
  have ham : a ∈ m.unitsCongrOne := ⟨ha.1, fun w hw _ =>
    ha.2 w hw (Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩)⟩
  have hbI : toPrincipalIdeal (𝓞 K) K b ∈ idealsAwayFrom K (S : Set (HeightOneSpectrum (𝓞 K))) :=
    mem_unitsAwayFrom_iff.2 hbS
  have h1 : χ ⟨_, hbI⟩ = 1 := hm b hb (fun w => (hbw w).1) hbI
  have h2 : χ (x / ⟨_, hbI⟩ ^ n) = 1 := by
    have h := hm (a / b ^ n) (div_mem ham (pow_mem hb n)) (fun w => (hbw w).2)
      (by rw [map_div, map_pow, hax]; exact div_mem x.2 (pow_mem hbI n))
    rw [Set.mem_singleton_iff] at h
    rw [← h]
    exact congrArg χ (Subtype.ext (show (x : (FractionalIdeal (𝓞 K)⁰ K)ˣ) /
      toPrincipalIdeal (𝓞 K) K b ^ n = toPrincipalIdeal (𝓞 K) K (a / b ^ n) by
        rw [map_div, map_pow, hax]))
  rwa [map_div, map_pow, h1, one_pow, div_one] at h2

/-- The inclusion `I^∅ → I` is not admissible if `I` is discrete.
Catalogue: nt-def-admissible-homomorphism-to-a-topological-abelian-group. -/
theorem not_isAdmissibleHom_subtype [TopologicalSpace (FractionalIdeal (𝓞 K)⁰ K)ˣ]
    [DiscreteTopology (FractionalIdeal (𝓞 K)⁰ K)ˣ] :
    ¬ IsAdmissibleHom (idealsAwayFrom K ∅).subtype := by
  have h := (isAdmissibleHom_iff_admitsModulus (S := ∅) (idealsAwayFrom K _).subtype).not
  rw [Finset.coe_empty] at h
  exact h.2 not_admitsModulus_subtype

/-- Tate's form of the condition: `χ((a)) ∈ N` for every `a ∈ K^×` near `1` at all places of
`S ∪ S_∞`.
Catalogue: nt-def-admissible-homomorphism-to-a-topological-abelian-group. -/
theorem isAdmissibleHom_iff_forall_lt [TopologicalSpace G]
    (χ : idealsAwayFrom K (S : Set (HeightOneSpectrum (𝓞 K))) →* G) : IsAdmissibleHom χ ↔
      ∀ N ∈ 𝓝 (1 : G), ∃ ε > 0, ∀ a : Kˣ,
        (∀ v ∈ S, NumberField.HeightOneSpectrum.adicAbv K v ((a : K) - 1) < ε) →
          (∀ w : InfinitePlace K, w ((a : K) - 1) < ε) →
            ∀ h : toPrincipalIdeal (𝓞 K) K a ∈ idealsAwayFrom K (S : Set _), χ ⟨_, h⟩ ∈ N := by
  have hN (v : HeightOneSpectrum (𝓞 K)) : 0 < (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ∧
      (Ideal.absNorm v.asIdeal : ℝ)⁻¹ < 1 := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v
    exact ⟨inv_pos.2 (by exact_mod_cast h.pos), inv_lt_one_of_one_lt₀ (by exact_mod_cast h)⟩
  refine forall₂_congr fun N _ => ⟨?_, ?_⟩
  · rintro ⟨m, hS, ε, hε, hm⟩
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ ε ∧ δ ≤ 1 ∧
        ∀ v ∈ S, δ ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ m.finite v := by
      have h2 (c : ℝ) (hc : 0 < c) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ c :=
        nhdsWithin_le_nhds (Iic_mem_nhds hc)
      exact (h2 ε hε).and ((h2 1 one_pos).and
        ((eventually_all_finset S).2 fun v _ => h2 _ (pow_pos (hN v).1 _)))
    obtain ⟨δ, ⟨hδε, hδ1, hδ⟩, h0⟩ := (h1.and self_mem_nhdsWithin).exists
    refine ⟨δ, h0, fun a ha haw h => hm a ⟨fun v hv => ?_, fun w hw _ => ?_⟩
      (fun w => (haw w).trans_le hδε) h⟩
    · have hvS : v ∈ S := hS (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hv.ne'))
      exact (adicAbv_le_pow_iff v _ _).1 ((ha v hvS).le.trans (hδ v hvS))
    · have h := (haw w).trans_le hδ1
      rw [← InfinitePlace.norm_embedding_of_isReal hw, map_sub, map_one, Real.norm_eq_abs,
        abs_lt] at h
      linarith
  · rintro ⟨ε, hε, hχ⟩
    choose k hk using fun v => exists_pow_lt_of_lt_one hε (hN v).2
    refine ⟨⟨Finsupp.indicator S fun v _ => k v + 1, ∅, by simp⟩,
      Finset.coe_subset.2 (Finsupp.support_indicator_subset _ _), ε, hε,
      fun a ha haw h => hχ a (fun v hv => ?_) haw h⟩
    have h1 : (Finsupp.indicator S fun v _ => k v + 1) v = k v + 1 := Finsupp.indicator_of_mem hv _
    have h2 := (adicAbv_le_pow_iff v _ _).2 (ha.1 v (h1 ▸ Nat.succ_pos _))
    refine h2.trans_lt (lt_of_le_of_lt ?_ (hk v))
    exact pow_le_pow_of_le_one (hN v).1.le (hN v).2.le (h1.symm ▸ Nat.le_succ _)

end Finite

/-- The character `I ↦ N(I)^{it}` of `I^S`. -/
def normCharacter (S : Set (HeightOneSpectrum (𝓞 K))) (t : ℝ) : idealsAwayFrom K S →* Circle where
  toFun I := Circle.exp (t * Real.log (FractionalIdeal.absNorm
    ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℚ))
  map_one' := by simp
  map_mul' I J := by
    have h (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) ≠ 0 := by
      exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.2 I.ne_zero
    rw [← Circle.exp_add, ← mul_add, ← Real.log_mul (h _) (h _)]
    simp

/-- `N((a))^{it} = exp(it Σ_w mult(w) log |a|_w)`. -/
theorem normCharacter_apply (S : Set (HeightOneSpectrum (𝓞 K))) (t : ℝ) (a : Kˣ)
    (h : toPrincipalIdeal (𝓞 K) K a ∈ idealsAwayFrom K S) : normCharacter S t ⟨_, h⟩ =
      Circle.exp (t * Real.log (∏ w : InfinitePlace K, w (a : K) ^ w.mult)) := by
  change Circle.exp (t * Real.log (FractionalIdeal.absNorm ((toPrincipalIdeal (𝓞 K) K a :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℚ)) = _
  rw [coe_toPrincipalIdeal, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]

/-- Real example of infinite order: `I ↦ N(I)^{it}` is admissible.
Catalogue: nt-def-admissible-homomorphism-to-a-topological-abelian-group. -/
theorem isAdmissibleHom_normCharacter (S : Set (HeightOneSpectrum (𝓞 K))) (t : ℝ) :
    IsAdmissibleHom (normCharacter S t) := by
  intro N hN
  have h1 : ContinuousAt (fun x : InfinitePlace K → ℝ =>
      Circle.exp (t * Real.log (∏ w, x w ^ w.mult))) 1 := by
    refine Circle.exp.continuous.continuousAt.comp (continuousAt_const.mul
      (ContinuousAt.log
      (continuous_finsetProd _ fun w _ => (continuous_apply w).pow _).continuousAt ?_))
    simp
  have h2 : ∀ᶠ x in 𝓝 (1 : InfinitePlace K → ℝ),
      Circle.exp (t * Real.log (∏ w, x w ^ w.mult)) ∈ N := h1 (by simpa using hN)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨1, fun v hv => absurd hv (by simp [Modulus.finiteSupport]), ε, hε, fun a _ ha hI => ?_⟩
  rw [normCharacter_apply]
  refine h ((dist_pi_lt_iff hε).2 fun w => ?_)
  rw [Pi.one_apply, Real.dist_eq]
  refine lt_of_le_of_lt ?_ (ha w)
  have := w.1.abs_abv_sub_le_abv_sub (a : K) 1
  rwa [map_one] at this

/-- `I ↦ N(I)^{it}` admits no modulus for `t = π/(n log 2)`, `n = [K : ℚ]`: it sends `(2)` to `-1`.
Catalogue: nt-def-admissible-homomorphism-to-a-topological-abelian-group. -/
theorem not_admitsModulus_normCharacter : ¬ AdmitsModulus (normCharacter (K := K) ∅
    (Real.pi / (Module.finrank ℚ K * Real.log 2))) := by
  rintro ⟨m, hS, hm⟩
  have h0 : m.finite = 0 := Finsupp.support_eq_empty.1 (Finset.coe_eq_empty.1
    (Set.subset_empty_iff.1 hS))
  have h2 : Units.mk0 (2 : K) two_ne_zero ∈ m.unitsCongrOne := show _ ∧ _ from
    ⟨fun v hv => absurd hv (by rw [h0]; exact lt_irrefl 0), fun w hw _ => by
      rw [Units.val_mk0, map_ofNat]; exact two_pos⟩
  have hmem : toPrincipalIdeal (𝓞 K) K (Units.mk0 2 two_ne_zero) ∈ idealsAwayFrom K ∅ := by
    rw [idealsAwayFrom_empty]; exact Subgroup.mem_top _
  have h := MonoidHom.mem_ker.1 (hm (show (⟨_, hmem⟩ : idealsAwayFrom K ∅) ∈
    m.rayPrincipalIdeals.subgroupOf (idealsAwayFrom K ∅) from ⟨_, h2, rfl⟩))
  have h3 : ((|Algebra.norm ℚ ((Units.mk0 (2 : K) two_ne_zero : Kˣ) : K)| : ℚ) : ℝ) =
      2 ^ Module.finrank ℚ K := by
    rw [Units.val_mk0, show (2 : K) = algebraMap ℚ K 2 by rw [map_ofNat], Algebra.norm_algebraMap,
      abs_pow, abs_two]
    norm_num
  rw [normCharacter_apply, InfinitePlace.prod_eq_abs_norm, h3, Real.log_pow, div_mul_cancel₀ _
    (mul_pos (Nat.cast_pos.2 Module.finrank_pos) (Real.log_pos one_lt_two)).ne'] at h
  exact Circle.exp_pi_ne_one h

/-- `id(a) = p_v` for a finite idèle that is a uniformiser at `v` and a unit elsewhere.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
theorem FiniteIdeleGroup.fractionalIdeal_eq_primeIdealUnit (a : FiniteIdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K)) (hv : Valued.v (a.1 v : v.adicCompletion K) = WithZero.exp (-1))
    (hw : ∀ w ≠ v, a.1 w ∈ (Submonoid.ofClass (w.adicCompletionIntegers K)).units) :
    fractionalIdeal a = primeIdealUnit v := by
  show ∏ᶠ w, primeIdealUnit w ^ (-WithZero.log (Valued.v (a.1 w : w.adicCompletion K))) = _
  rw [finprod_eq_single _ v fun w hwv => by
    rw [adicCompletionIntegers.mem_units_iff_valued_eq_one.1 (hw w hwv), WithZero.log_one,
      neg_zero, zpow_zero], hv, WithZero.log_exp, neg_neg, zpow_one]

/-- `id(a) = 1` for a finite idèle with every component a unit.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
theorem FiniteIdeleGroup.fractionalIdeal_eq_one (a : FiniteIdeleGroup K)
    (h : ∀ v, a.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units) :
    fractionalIdeal a = 1 := by
  show ∏ᶠ w, primeIdealUnit w ^ (-WithZero.log (Valued.v (a.1 w : w.adicCompletion K))) = 1
  refine (finprod_congr fun w => ?_).trans finprod_one
  rw [adicCompletionIntegers.mem_units_iff_valued_eq_one.1 (h w), WithZero.log_one, neg_zero,
    zpow_zero]

/-- The projection `C_m → C_m` is the identity.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
theorem Modulus.rayClassGroupMap_self (m : Modulus K) (h : m ∣ m) :
    Modulus.rayClassGroupMap h = MonoidHom.id _ :=
  MonoidHom.ext fun x => QuotientGroup.induction_on x fun _ => rfl

/-- An element of `lim_m C_m` is a compatible family: `π_{n,m}(x_n) = x_m` for `m ∣ n`.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
theorem rayClassGroupMap_apply_of_mem_rayClassLimit {x : ∀ m : Modulus K, m.rayClassGroup}
    (hx : x ∈ rayClassLimit K) {m n : Modulus K} (h : m ∣ n) :
    Modulus.rayClassGroupMap h (x n) = x m :=
  hx h

/-- `ψ_m` sends an idèle that is a uniformiser at `v ∤ m` and `1` elsewhere to the class of `p_v`.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
theorem IdeleGroup.RayClassLimitHom.apply_uniformizer (ψ : IdeleGroup.RayClassLimitHom K)
    (m : Modulus K) (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ m.finiteSupport) (a : IdeleGroup K)
    (hinf : ∀ w, a.1 w = 1) (hπ : Valued.v (a.2.1 v : v.adicCompletion K) = WithZero.exp (-1))
    (h1 : ∀ u ≠ v, a.2.1 u = 1) :
    (ψ.toHom a).1 m = QuotientGroup.mk (⟨primeIdealUnit v, Subgroup.subset_closure ⟨v, hv, rfl⟩⟩ :
      idealsAwayFrom K m.finiteSupport) :=
  ψ.map_of_trivialAt m a _ hinf (fun u hu => h1 u fun e => hv (e ▸ hu))
    (FiniteIdeleGroup.fractionalIdeal_eq_primeIdealUnit a.2 v hπ fun u hu => by
      rw [h1 u hu]; exact one_mem _).symm

/-- `ψ_m` kills the unit idèles that are `1` at `S(m) ∪ S_∞`.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
theorem IdeleGroup.RayClassLimitHom.apply_eq_one_of_units
    (ψ : IdeleGroup.RayClassLimitHom K) (m : Modulus K) (a : IdeleGroup K)
    (hinf : ∀ w, a.1 w = 1) (hS : ∀ v ∈ m.finiteSupport, a.2.1 v = 1)
    (hU : ∀ v, a.2.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units) :
    (ψ.toHom a).1 m = 1 :=
  (ψ.map_of_trivialAt m a 1 hinf hS (FiniteIdeleGroup.fractionalIdeal_eq_one a.2 hU).symm).trans rfl

end NumberField

end
