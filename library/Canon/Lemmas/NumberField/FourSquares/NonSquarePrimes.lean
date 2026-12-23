import Canon.Lemmas.NumberField.FourSquares.NormIndex
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Places at which a given nonsquare is no square

A nonsquare of a number field is a nonsquare modulo infinitely many primes: otherwise almost every
prime would split in the quadratic extension and the Dedekind zeta function of that extension
would have a double pole at `1`.
-/

open IsDedekindDomain WithZero NumberField Filter Topology
open scoped ENNReal

namespace NumberField.LocalSquares

variable (K : Type*) [Field K] [NumberField K]

/-- The term `N(v)^(-s)` of a prime. -/
noncomputable def primeWeight (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) : ℝ≥0∞ :=
  ENNReal.ofReal ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s))

/-- The term of a product of primes. -/
noncomputable def weight (s : ℝ) (m : Multiset (HeightOneSpectrum (𝓞 K))) : ℝ≥0∞ :=
  (m.map (primeWeight K s)).prod

/-- The zeta sum over products of primes in a set. -/
noncomputable def zetaSum (s : ℝ) (P : HeightOneSpectrum (𝓞 K) → Prop) : ℝ≥0∞ :=
  ∑' m : {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, P v}, weight K s m.1

variable {K}

/-- Terms are multiplicative. -/
theorem weight_add (s : ℝ) (a b : Multiset (HeightOneSpectrum (𝓞 K))) :
    weight K s (a + b) = weight K s a * weight K s b := by
  simp [weight]

/-- The term of a product of primes in terms of the norm of the product. -/
theorem weight_eq (s : ℝ) (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    weight K s m =
      ENNReal.ofReal ((Ideal.absNorm (m.map HeightOneSpectrum.asIdeal).prod : ℝ) ^ (-s)) := by
  induction m using Multiset.induction with
  | empty => simp [weight]
  | cons v m ih =>
    simp only [weight, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [ih, map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rfl

/-- Splitting the primes into two sets bounds the zeta sum by the product. -/
theorem zetaSum_le_mul (s : ℝ) {P Q R : HeightOneSpectrum (𝓞 K) → Prop}
    (h : ∀ v, P v → Q v ∨ R v) : zetaSum K s P ≤ zetaSum K s Q * zetaSum K s R := by
  classical
  let f : {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, P v} →
      {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, Q v} ×
        {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, R v} := fun m =>
    (⟨m.1.filter Q, fun v hv => (Multiset.mem_filter.1 hv).2⟩,
      ⟨m.1.filter fun v => ¬ Q v, fun v hv => by
        obtain ⟨hvm, hvQ⟩ := Multiset.mem_filter.1 hv
        exact (h v (m.2 v hvm)).resolve_left hvQ⟩)
  have hf : Function.Injective f := fun a b hab => by
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hab
    exact Subtype.ext (by rw [← Multiset.filter_add_not Q a.1, hab.1, hab.2,
      Multiset.filter_add_not])
  calc zetaSum K s P = ∑' m, weight K s (f m).1.1 * weight K s (f m).2.1 :=
        tsum_congr fun m => by rw [← weight_add, Multiset.filter_add_not]
    _ ≤ ∑' p : {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, Q v} ×
        {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, R v},
        weight K s p.1.1 * weight K s p.2.1 :=
        ENNReal.tsum_comp_le_tsum_of_injective hf fun p => weight K s p.1.1 * weight K s p.2.1
    _ = _ := by rw [ENNReal.tsum_prod', zetaSum, zetaSum, ← ENNReal.tsum_mul_right]
                simp_rw [← ENNReal.tsum_mul_left]

/-- The term of a prime is less than one and decreases in the exponent. -/
theorem primeWeight_le {s : ℝ} (hs : 1 ≤ s) (v : HeightOneSpectrum (𝓞 K)) :
    primeWeight K s v ≤ primeWeight K 1 v ∧ primeWeight K 1 v < 1 := by
  have hN : 1 < Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 :=
      Ideal.absNorm_eq_one_iff.not.2 v.isPrime.ne_top
    omega
  have hN' : (1 : ℝ) < Ideal.absNorm v.asIdeal := Nat.one_lt_cast.2 hN
  refine ⟨ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hN'.le (by linarith)), ?_⟩
  rw [primeWeight, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
  exact Real.rpow_lt_one_of_one_lt_of_neg hN' (by norm_num)

/-- Over finitely many primes the zeta sum stays bounded. -/
theorem zetaSum_finset_le (B : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : ℝ, 1 ≤ s → zetaSum K s (· ∈ B) ≤ C := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨1, ENNReal.one_ne_top, fun s _ => ?_⟩
    rw [zetaSum, tsum_eq_single (⟨0, by simp⟩ : {m : Multiset (HeightOneSpectrum (𝓞 K)) //
      ∀ v ∈ m, v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K)))}) fun m hm => absurd (Subtype.ext
      (Multiset.eq_zero_of_forall_notMem fun v hv => Finset.notMem_empty v (m.2 v hv))) hm]
    simp [weight]
  | insert v B _ ih =>
    obtain ⟨C, hC, hle⟩ := ih
    refine ⟨(1 - primeWeight K 1 v)⁻¹ * C, ENNReal.mul_ne_top ?_ hC, fun s hs => ?_⟩
    · simpa [tsub_eq_zero_iff_le, not_le] using (primeWeight_le le_rfl v).2
    refine (zetaSum_le_mul s (Q := (· = v)) (R := (· ∈ B)) fun w hw => Finset.mem_insert.1 hw).trans
      (mul_le_mul' ?_ (hle s hs))
    rw [← ENNReal.tsum_geometric]
    let g : {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ w ∈ m, w = v} → ℕ := fun m => m.1.card
    have hg : Function.Injective g := fun a b hab => Subtype.ext (by
      rw [Multiset.eq_replicate_card.2 a.2, Multiset.eq_replicate_card.2 b.2]
      exact congrArg (Multiset.replicate · v) hab)
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hg _)
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [weight, Multiset.eq_replicate_card.2 m.2, Multiset.map_replicate, Multiset.prod_replicate]
    exact pow_le_pow_left' (primeWeight_le hs v).1 _

/-- The coefficients of the Dedekind zeta function. -/
noncomputable def idealCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

/-- The zeta sum over all products of primes is the Dirichlet series of the ideal counts. -/
theorem zetaSum_true (s : ℝ) :
    zetaSum K s (fun _ => True) =
      ∑' n : ℕ, if n = 0 then 0 else (idealCount K n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ (-s)) := by
  classical
  have hprod0 : ∀ m : Multiset (HeightOneSpectrum (𝓞 K)),
      (m.map HeightOneSpectrum.asIdeal).prod ≠ 0 := fun m => by
    rw [ne_eq, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    rintro ⟨v, -, hv⟩
    exact v.ne_bot hv
  let e : {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, True} ≃
      {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0} := Equiv.ofBijective
    (fun m => ⟨(m.1.map HeightOneSpectrum.asIdeal).prod,
      fun h => hprod0 m.1 (Ideal.absNorm_eq_zero_iff.1 h)⟩) (by
    constructor
    · intro a b hab
      have h := congrArg (fun I : {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0} =>
        UniqueFactorizationMonoid.normalizedFactors I.1) hab
      simp only at h
      rw [UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (fun p hp => by
          obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hp; exact v.prime),
        UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (fun p hp => by
          obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hp; exact v.prime)] at h
      exact Subtype.ext (Multiset.map_injective HeightOneSpectrum.asIdeal_injective h)
    · rintro ⟨I, hI⟩
      have hI0 : I ≠ ⊥ := fun h => hI (by simp [h])
      have hf : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors I,
          ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal = p := fun p hp =>
        have hp' := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
        ⟨⟨p, Ideal.isPrime_of_prime hp', hp'.ne_zero⟩, rfl⟩
      choose v hv using hf
      refine ⟨⟨(UniqueFactorizationMonoid.normalizedFactors I).attach.map fun p => v p.1 p.2,
        fun _ _ => trivial⟩, Subtype.ext ?_⟩
      simp only [Multiset.map_map, Function.comp_def, hv]
      rw [Multiset.attach_map_val, Ideal.prod_normalizedFactors_eq_self hI0])
  calc zetaSum K s (fun _ => True)
      = ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0},
          ENNReal.ofReal ((Ideal.absNorm I.1 : ℝ) ^ (-s)) := by
        rw [zetaSum, ← e.tsum_eq]
        exact tsum_congr fun m => weight_eq s m.1
    _ = ∑' I : Ideal (𝓞 K), if Ideal.absNorm I = 0 then 0
          else ENNReal.ofReal ((Ideal.absNorm I : ℝ) ^ (-s)) := by
        exact (tsum_subtype {I : Ideal (𝓞 K) | Ideal.absNorm I ≠ 0}
          fun I => ENNReal.ofReal ((Ideal.absNorm I : ℝ) ^ (-s))).trans
          (tsum_congr fun I => by by_cases h : Ideal.absNorm I = 0 <;> simp [h])
    _ = _ := by
        rw [← (Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => Ideal.absNorm I)).tsum_eq,
          ENNReal.tsum_sigma']
        refine tsum_congr fun n => ?_
        have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
          (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
        have := Fintype.ofFinite {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
        rw [tsum_fintype]
        simp only [Equiv.sigmaFiberEquiv_apply]
        rw [Finset.sum_congr rfl (fun I _ => by rw [I.2])]
        simp [idealCount, Nat.card_eq_fintype_card]

/-- Near `1` the zeta sum is `r / (s - 1)` for a positive `r`. -/
theorem exists_residue :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ s in 𝓝[>] (1 : ℝ),
      ENNReal.ofReal (r / (2 * (s - 1))) ≤ zetaSum K s (fun _ => True) ∧
        zetaSum K s (fun _ => True) ≤ ENNReal.ofReal (2 * r / (s - 1)) := by
  classical
  have hr := dedekindZeta_residue_pos K
  have ht : Tendsto (fun s : ℝ => ((s - 1) * dedekindZeta K s).re) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
    have := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    rw [Complex.ofReal_re] at this
    exact this
  refine ⟨_, hr, ?_⟩
  filter_upwards [ht.eventually (Ioo_mem_nhds (half_lt_self hr) (lt_two_mul_self hr)),
    self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  obtain ⟨hlo, hhi⟩ := hs
  set a : ℕ → ℝ := fun n => if n = 0 then 0 else (idealCount K n : ℝ) * (n : ℝ) ^ (-s) with ha
  have hterm : ∀ n, LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ))
      (s : ℂ) n = (a n : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha]
    · rw [LSeries.term_of_ne_zero hn, ha]
      simp only [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n)]
      rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp [idealCount]
  have hz : dedekindZeta K (s : ℂ) = ((∑' n, a n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [hz] at hlo hhi
  norm_cast at hlo hhi
  have hsum : Summable a := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h, mul_zero] at hlo
    linarith
  have hnn : ∀ n, 0 ≤ a n := fun n => by
    simp only [ha]; split_ifs <;> positivity
  have hZ : zetaSum K s (fun _ => True) = ENNReal.ofReal (∑' n, a n) := by
    rw [zetaSum_true, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    refine tsum_congr fun n => ?_
    simp only [ha]
    split_ifs
    · simp
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hZ]
  have hs0 : 0 < s - 1 := sub_pos.2 hs1
  constructor <;> apply ENNReal.ofReal_le_ofReal
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ hs0]; linarith

/-- A nonsquare is no square at some place prime to `2` outside any finite set, at which it is a
unit. -/
theorem exists_nonsquare_place {u : Kˣ} (hu : ¬ IsSquare (u : K))
    (B : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ v ∉ B, v.valuation K 2 = 1 ∧ v.valuation K (u : K) = 1 ∧ u ∉ localSquares v := by
  classical
  obtain ⟨T₂, hT₂⟩ := exists_finset_valuation_eq_one (K := K) (m := 2) two_ne_zero
  obtain ⟨T, hT⟩ := exists_finset_valuation_eq_one (K := K) u.ne_zero
  set B' := B ∪ T₂ ∪ T with hB'
  by_contra! hall
  have hsq : ∀ v ∉ B', u ∈ localSquares v := by
    intro v hv
    simp only [hB', Finset.mem_union, not_or] at hv
    exact hall v hv.1.1 (hT₂ v hv.1.2) (hT v hv.2)
  obtain ⟨M, _, _, _, ⟨D⟩⟩ := exists_quadraticData hu
  choose w₀ hw₀ using QuadraticData.exists_below_eq (K := K) (M := M)
  have hne : ∀ v ∉ B', D.conj (w₀ v) ≠ w₀ v := fun v hv =>
    D.conj_ne u.ne_zero _ (by rw [hw₀, Units.mk0_val]; exact hsq v hv)
  have hnorm : ∀ v ∉ B', ∀ w : HeightOneSpectrum (𝓞 M), QuadraticData.below (K := K) w = v →
      Ideal.absNorm w.asIdeal ≤ Ideal.absNorm v.asIdeal := by
    intro v hv w hw
    obtain ⟨hv1, hv2⟩ : v.valuation K 2 = 1 ∧ v.valuation K (u : K) = 1 := by
      simp only [hB', Finset.mem_union, not_or] at hv
      exact ⟨hT₂ v hv.1.2, hT v hv.2⟩
    obtain ⟨Y, hY⟩ := hsq v hv
    set J := D.j * algebraMap K M Y with hJ
    have hclose : w.valuation M (J ^ 2 - 1) < 1 := by
      have e : J ^ 2 - 1 = algebraMap K M ((u : K) * Y ^ 2 - 1) := by
        rw [hJ, mul_pow, D.sq_j, map_sub, map_mul, map_pow, map_one]
      rw [e, QuadraticData.valuation_algebraMap (K := K), hw]
      exact pow_lt_one₀ zero_le (hY.trans_le (valuation_four_le_one v))
        (QuadraticData.ram_pos _).ne'
    obtain ⟨ε, hε, hJε⟩ : ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ w.valuation M (J - algebraMap K M ε) < 1 := by
      by_contra! h
      rw [show J ^ 2 - 1 = (J - algebraMap K M 1) * (J - algebraMap K M (-1)) by simp; ring,
        map_mul] at hclose
      exact hclose.not_ge (one_le_mul (h 1 (Or.inl rfl)) (h (-1) (Or.inr rfl)))
    have hpull : ∀ k : K, w.valuation M (algebraMap K M k) ≤ 1 → v.valuation K k ≤ 1 := by
      intro k h
      rw [QuadraticData.valuation_algebraMap (K := K), hw] at h
      exact (pow_le_one_iff (QuadraticData.ram_pos _).ne').1 h
    have hYv : v.valuation K Y = 1 := by
      have := valuation_eq_one_of_close v hY
      rw [map_mul, hv2, one_mul, map_pow] at this
      exact (pow_eq_one_iff.1 this).resolve_right two_ne_zero
    have hY0 : Y ≠ 0 := fun h => by simp [h] at hYv
    have hj1 : w.valuation M D.j = 1 := by
      have : w.valuation M D.j ^ 2 = 1 := by
        rw [← map_pow, D.sq_j, QuadraticData.valuation_algebraMap (K := K), hw, hv2, one_pow]
      exact (pow_eq_one_iff.1 this).resolve_right two_ne_zero
    have hsurj : Function.Surjective
        ((Ideal.Quotient.mk w.asIdeal).comp (algebraMap (𝓞 K) (𝓞 M))) := by
      intro c
      obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨y, z, hm⟩ := D.coords (m : M)
      have hσm : w.valuation M (D.σ (m : M)) ≤ 1 := w.valuation_le_one (D.σO m)
      have hm1 : w.valuation M (m : M) ≤ 1 := w.valuation_le_one m
      have h2K : w.valuation M (2 : M) = 1 := by
        rw [← map_ofNat (algebraMap K M) 2, QuadraticData.valuation_algebraMap (K := K), hw, hv1,
          one_pow]
      have hy : v.valuation K y ≤ 1 := by
        refine hpull y ?_
        have h := (w.valuation M).map_add_le hm1 hσm
        rw [hm, D.σ_coords, add_add_sub_cancel, ← two_mul, map_mul, h2K, one_mul] at h
        exact h
      have hz : v.valuation K z ≤ 1 := by
        refine hpull z ?_
        have h := (w.valuation M).map_sub_le hm1 hσm
        rw [hm, D.σ_coords, add_sub_sub_cancel, ← two_mul, map_mul, h2K, one_mul, map_mul, hj1,
          mul_one] at h
        exact h
      obtain ⟨a, ha⟩ := exists_integer_residue v (x := y + z * ε / Y) (by
        refine (v.valuation K).map_add_le hy ?_
        rw [map_div₀, map_mul, hYv, div_one]
        rcases hε with rfl | rfl <;> simpa using hz)
      refine ⟨a, ?_⟩
      rw [RingHom.comp_apply, Ideal.Quotient.eq, ← valuation_algebraMap_lt_one (K := M),
        map_sub, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M,
        IsScalarTower.algebraMap_apply (𝓞 K) K M]
      show w.valuation M (algebraMap K M (algebraMap (𝓞 K) K a) - (m : M)) < 1
      have e : algebraMap K M (algebraMap (𝓞 K) K a) - (m : M)
          = algebraMap K M (algebraMap (𝓞 K) K a - (y + z * ε / Y))
            - algebraMap K M (z / Y) * (J - algebraMap K M ε) := by
        rw [hm, hJ]
        simp only [map_sub, map_add, map_mul, map_div₀]
        have : algebraMap K M Y ≠ 0 := by simpa using hY0
        field_simp
        ring
      rw [e]
      refine (w.valuation M).map_sub_lt ?_ ?_
      · rw [QuadraticData.valuation_algebraMap (K := K), hw]
        exact pow_lt_one₀ zero_le ha (QuadraticData.ram_pos _).ne'
      · rw [map_mul]
        refine (mul_le_of_le_one_left' ?_).trans_lt hJε
        rw [QuadraticData.valuation_algebraMap (K := K), hw, map_div₀, hYv, div_one]
        exact pow_le_one' hz _
    have hle : v.asIdeal ≤ RingHom.ker
        ((Ideal.Quotient.mk w.asIdeal).comp (algebraMap (𝓞 K) (𝓞 M))) := fun r hr => by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      rw [← hw] at hr
      exact hr
    have := finite_residue v
    show Nat.card (𝓞 M ⧸ w.asIdeal) ≤ Nat.card (𝓞 K ⧸ v.asIdeal)
    exact Nat.card_le_card_of_surjective (Ideal.Quotient.lift v.asIdeal _ hle)
      (Ideal.Quotient.lift_surjective_of_surjective _ hle hsurj)
  -- pairs of good products embed among the products of the extension
  have hsquare : ∀ s : ℝ, 0 ≤ s → zetaSum K s (· ∉ B') * zetaSum K s (· ∉ B') ≤
      zetaSum M s (fun _ => True) := by
    intro s hs
    let G := {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, v ∉ B'}
    let f : G × G → {m : Multiset (HeightOneSpectrum (𝓞 M)) // ∀ v ∈ m, True} := fun p =>
      ⟨p.1.1.map w₀ + p.2.1.map fun v => D.conj (w₀ v), fun _ _ => trivial⟩
    let isFirst : HeightOneSpectrum (𝓞 M) → Prop := fun w => w₀ (QuadraticData.below (K := K) w) = w
    have hfirst : ∀ v, isFirst (w₀ v) := fun v => by simp [isFirst, hw₀]
    have hsecond : ∀ v ∉ B', ¬ isFirst (D.conj (w₀ v)) := fun v hv h => by
      simp only [isFirst, D.below_conj, hw₀] at h
      exact hne v hv h.symm
    have hf : Function.Injective f := fun p q hpq => by
      have e := congrArg (fun m : {m : Multiset (HeightOneSpectrum (𝓞 M)) // ∀ v ∈ m, True} =>
        ((m.1.filter isFirst).map (QuadraticData.below (K := K)),
          (m.1.filter fun w => ¬ isFirst w).map (QuadraticData.below (K := K)))) hpq
      have hA : ∀ a b : G, (((a.1.map w₀ + b.1.map fun v => D.conj (w₀ v)).filter isFirst).map
          (QuadraticData.below (K := K))) = a.1 ∧
          (((a.1.map w₀ + b.1.map fun v => D.conj (w₀ v)).filter fun w => ¬ isFirst w).map
          (QuadraticData.below (K := K))) = b.1 := by
        intro a b
        have ha1 : (a.1.map w₀).filter isFirst = a.1.map w₀ :=
          Multiset.filter_eq_self.2 fun w hw => by
            obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hw; exact hfirst v
        have ha2 : ((a.1.map w₀).filter fun w => ¬ isFirst w) = 0 :=
          Multiset.filter_eq_nil.2 fun w hw => by
            obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hw; exact not_not.2 (hfirst v)
        have hb1 : (b.1.map fun v => D.conj (w₀ v)).filter isFirst = 0 :=
          Multiset.filter_eq_nil.2 fun w hw => by
            obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hw; exact hsecond v (b.2 v hv)
        have hb2 : ((b.1.map fun v => D.conj (w₀ v)).filter fun w => ¬ isFirst w)
            = b.1.map fun v => D.conj (w₀ v) :=
          Multiset.filter_eq_self.2 fun w hw => by
            obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hw; exact hsecond v (b.2 v hv)
        simp [Multiset.filter_add, ha1, ha2, hb1, hb2, D.below_conj, hw₀]
      simp only [f, hA, Prod.mk.injEq] at e
      exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)
    have hmono : ∀ (g : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 M)),
        (∀ v, QuadraticData.below (K := K) (g v) = v) → ∀ m : G,
          weight K s m.1 ≤ weight M s (m.1.map g) := by
      intro g hg m
      rw [weight, weight, Multiset.map_map]
      refine Multiset.prod_map_le_prod_map _ _ fun v hv => ?_
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ?_
        (Nat.cast_le.2 (hnorm v (m.2 v hv) _ (hg v))) (neg_nonpos.2 hs))
      exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 (g v).ne_bot))
    calc zetaSum K s (· ∉ B') * zetaSum K s (· ∉ B')
        = ∑' p : G × G, weight K s p.1.1 * weight K s p.2.1 := by
          rw [ENNReal.tsum_prod', zetaSum, ← ENNReal.tsum_mul_right]
          simp_rw [← ENNReal.tsum_mul_left]
          rfl
      _ ≤ ∑' p : G × G, weight M s (f p).1 := ENNReal.tsum_le_tsum fun p => by
          rw [weight_add]
          exact mul_le_mul' (hmono w₀ hw₀ p.1)
            (hmono (fun v => D.conj (w₀ v)) (fun v => by rw [D.below_conj, hw₀]) p.2)
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hf fun m => weight M s m.1
  obtain ⟨C, hC, hCle⟩ := zetaSum_finset_le B'
  obtain ⟨rK, hrK, hK⟩ := exists_residue (K := K)
  obtain ⟨rM, hrM, hM⟩ := exists_residue (K := M)
  set c : ℝ := C.toReal with hc
  have hδ : 0 < rK ^ 2 / (8 * rM * c ^ 2 + 1) := by positivity
  have hev : ∀ᶠ s in 𝓝[>] (1 : ℝ), s - 1 < rK ^ 2 / (8 * rM * c ^ 2 + 1) := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [gt_mem_nhds (lt_add_of_pos_right (1 : ℝ) hδ)] with s hs
    linarith
  obtain ⟨s, ⟨⟨hKlo, -⟩, -, hMhi⟩, hsδ, hs1⟩ :=
    ((hK.and hM).and (hev.and self_mem_nhdsWithin)).exists
  have hs1' : 1 < s := hs1
  have hs0 : 0 < s - 1 := sub_pos.2 hs1'
  have hsplit : zetaSum K s (fun _ => True) ≤ zetaSum K s (· ∉ B') * C :=
    (zetaSum_le_mul s (Q := (· ∉ B')) (R := (· ∈ B')) fun v _ => (em (v ∈ B')).symm).trans
      (mul_le_mul' le_rfl (hCle s hs1'.le))
  have hchain : ENNReal.ofReal ((rK / (2 * (s - 1))) ^ 2) ≤
      ENNReal.ofReal (2 * rM / (s - 1) * c ^ 2) := by
    calc ENNReal.ofReal ((rK / (2 * (s - 1))) ^ 2)
        = ENNReal.ofReal (rK / (2 * (s - 1))) * ENNReal.ofReal (rK / (2 * (s - 1))) := by
          rw [sq, ENNReal.ofReal_mul (by positivity)]
      _ ≤ (zetaSum K s (· ∉ B') * C) * (zetaSum K s (· ∉ B') * C) :=
          mul_le_mul' (hKlo.trans hsplit) (hKlo.trans hsplit)
      _ = (zetaSum K s (· ∉ B') * zetaSum K s (· ∉ B')) * (C * C) := by ring
      _ ≤ ENNReal.ofReal (2 * rM / (s - 1)) * (C * C) :=
          mul_le_mul' ((hsquare s (by linarith)).trans hMhi) le_rfl
      _ = _ := by
          rw [ENNReal.ofReal_mul (p := 2 * rM / (s - 1)) (by positivity), sq c,
            ENNReal.ofReal_mul (ENNReal.toReal_nonneg), hc, ENNReal.ofReal_toReal hC]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hchain
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hs0] at hreal
  rw [lt_div_iff₀ (by positivity)] at hsδ
  nlinarith [mul_pos hs0 hs0]

end NumberField.LocalSquares
