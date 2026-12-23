import Canon.NumberTheory.ClassFieldTheory.SIdele
import Canon.NumberTheory.ClassFieldTheory.RayClassField
import Canon.NumberTheory.ClassFieldTheory.IdeleNorm.Sanity
import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.Analysis.AbsoluteValue.Equivalence

noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField

namespace NumberField.SIdeleSanity

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- An archimedean place takes the value `2` at `2`. -/
theorem apply_two_of_isInfinitePlace {w : AbsoluteValue K ℝ} (h : IsInfinitePlace w) :
    w 2 = 2 := by
  have h1 : w ((2 : ℕ) : K) = ((2 : ℕ) : ℝ) :=
    InfinitePlace.map_natCast (⟨w, h⟩ : InfinitePlace K) 2
  exact_mod_cast h1

/-- A finite place is not archimedean. -/
theorem not_isInfinitePlace_of_isFinitePlace {w : AbsoluteValue K ℝ} (hf : IsFinitePlace w) :
    ¬ IsInfinitePlace w := fun hi => by
  have h1 : w (1 + 1) ≤ max (w 1) (w 1) := FinitePlace.add_le (⟨w, hf⟩ : FinitePlace K) 1 1
  rw [map_one, max_self, one_add_one_eq_two, apply_two_of_isInfinitePlace hi] at h1
  norm_num at h1

/-- At an archimedean place `1 ∈ O_v` and `2 ∉ O_v`: there `O_v` is not a ring.
Catalogue: nt-def-normalized-absolute-value-at-a-place. -/
theorem one_mem_two_not_mem_integer {p : Place K} (hp : IsInfinitePlace p.1) :
    (1 : K) ∈ p.integer ∧ (2 : K) ∉ p.integer := by
  refine ⟨show p.normalizedAbs 1 ≤ 1 by rw [map_one], ?_⟩
  show ¬ p.normalizedAbs 2 ≤ 1
  rw [Place.normalizedAbs_apply, dif_pos hp, apply_two_of_isInfinitePlace hp, not_le]
  exact one_lt_pow₀ one_lt_two InfinitePlace.mult_ne_zero

/-- At a finite place `O_v` is closed under addition (it is the valuation ring of `v`).
Catalogue: nt-def-normalized-absolute-value-at-a-place. -/
theorem add_mem_integer {p : Place K} (hp : IsFinitePlace p.1) {x y : K}
    (hx : x ∈ p.integer) (hy : y ∈ p.integer) : x + y ∈ p.integer := by
  have hn := not_isInfinitePlace_of_isFinitePlace hp
  change p.normalizedAbs x ≤ 1 at hx
  change p.normalizedAbs y ≤ 1 at hy
  show p.normalizedAbs (x + y) ≤ 1
  rw [Place.normalizedAbs_apply, dif_neg hn, pow_one] at hx hy ⊢
  exact (FinitePlace.add_le (⟨p.1, hp⟩ : FinitePlace K) x y).trans (max_le hx hy)

/-- For an infinite place `w` of `L`, `D_w` is Mathlib's stabiliser of `w` in `Gal(L/k)`.
Catalogue: nt-def-decomposition-group-5. -/
theorem decompositionGroup_eq_stabilizer {k L : Type*} [Field k] [Field L] [Algebra k L]
    (w : InfinitePlace L) : w.1.decompositionGroup k = MulAction.stabilizer (L ≃ₐ[k] L) w := by
  ext σ
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    refine InfinitePlace.ext _ _ fun x => ?_
    rw [InfinitePlace.smul_apply]
    have := (show ∀ x, w.1 (σ x) = w.1 x from h) (σ.symm x)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  · refine fun h => show ∀ x, w.1 (σ x) = w.1 x from fun x => ?_
    have := congrArg (fun u : InfinitePlace L => u (σ x)) h
    simp only [InfinitePlace.smul_apply, AlgEquiv.symm_apply_apply] at this
    exact this.symm

/-- Changing the extension `w` to `σ • w` conjugates `D_w` by `σ`.
Catalogue: nt-def-decomposition-group-5. -/
theorem decompositionGroup_smul {k L : Type*} [Field k] [Field L] [Algebra k L]
    (σ : L ≃ₐ[k] L) (w : InfinitePlace L) :
    (σ • w).1.decompositionGroup k =
      (w.1.decompositionGroup k).map (MulAut.conj σ).toMonoidHom := by
  rw [decompositionGroup_eq_stabilizer, decompositionGroup_eq_stabilizer,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj]

/-- The valuation subring `{x ∈ L : w x ≤ 1}` of a nonarchimedean absolute value. -/
def valuationSubringOfIsNonarchimedean {L : Type*} [Field L] (w : AbsoluteValue L ℝ)
    (hw : IsNonarchimedean w) : ValuationSubring L where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    show w (a * b) ≤ 1
    rw [map_mul]
    exact mul_le_one₀ ha (w.nonneg b) hb
  one_mem' := by show w 1 ≤ 1; rw [map_one]
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by show w 0 ≤ 1; rw [map_zero]; exact zero_le_one
  neg_mem' {a} ha := by show w (-a) ≤ 1; rw [AbsoluteValue.map_neg]; exact ha
  mem_or_inv_mem' x := by
    rcases le_total (w x) 1 with h | h
    · exact Or.inl h
    · right
      show w x⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h

open scoped Pointwise in
/-- At a nonarchimedean `w` nontrivial on `k`, `D_w` is Mathlib's decomposition subgroup of the
valuation subring `{x : w x ≤ 1}`. (Nontriviality on `k` is needed: for `w` trivial on `k`, an
automorphism may preserve `{w ≤ 1}` while rescaling `w`.)
Catalogue: nt-def-decomposition-group-5. -/
theorem decompositionGroup_eq_decompositionSubgroup {k L : Type*} [Field k] [Field L]
    [Algebra k L] (w : AbsoluteValue L ℝ) (hw : IsNonarchimedean w)
    (hk : (w.comp (algebraMap k L).injective).IsNontrivial) :
    w.decompositionGroup k = (valuationSubringOfIsNonarchimedean w hw).decompositionSubgroup k := by
  set A := valuationSubringOfIsNonarchimedean w hw
  ext σ
  show (∀ x, w (σ x) = w x) ↔ σ • A = A
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    show w (σ.symm x) ≤ 1 ↔ w x ≤ 1
    have := h (σ.symm x)
    rw [AlgEquiv.apply_symm_apply] at this
    rw [← this]
  · have hA : ∀ x, w (σ x) ≤ 1 ↔ w x ≤ 1 := fun x => by
      have h1 : σ • x ∈ σ • A ↔ σ⁻¹ • σ • x ∈ A :=
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
      rw [h, inv_smul_smul] at h1
      exact h1
    let v := w.comp (f := (σ : L ≃+* L).toRingHom) σ.injective
    have heq : v.IsEquiv w := fun x y => by
      rcases eq_or_ne y 0 with rfl | hy
      · simp only [map_zero]
        rw [AbsoluteValue.nonpos_iff, AbsoluteValue.nonpos_iff]
      · have e1 : v x ≤ v y ↔ v (x / y) ≤ 1 := by rw [map_div₀, div_le_one (v.pos hy)]
        have e2 : w x ≤ w y ↔ w (x / y) ≤ 1 := by rw [map_div₀, div_le_one (w.pos hy)]
        rw [e1, e2]
        exact hA (x / y)
    obtain ⟨c, -, hcw⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 heq
    obtain ⟨a, ha0, ha1⟩ := hk
    have hpos : 0 < w (algebraMap k L a) :=
      w.pos ((map_ne_zero_iff _ (algebraMap k L).injective).2 ha0)
    have hc : c = 1 := by
      have h2 := congrFun hcw (algebraMap k L a)
      have hva : v (algebraMap k L a) = w (algebraMap k L a) := congrArg w (σ.commutes a)
      rw [hva] at h2
      have hl := congrArg Real.log h2
      rw [Real.log_rpow hpos] at hl
      exact mul_right_cancel₀ (Real.log_ne_zero_of_pos_of_ne_one hpos ha1)
        (hl.trans (one_mul _).symm)
    intro x
    have := congrFun hcw x
    rw [hc, Real.rpow_one] at this
    exact this

variable (K) in
omit [NumberField K] in
/-- For `S` the set of all primes, `K_S = K^s`.
Catalogue: nt-def-maximal-extension-unramified-outside-s-and-g-s. -/
theorem maximalExtensionRamifiedIn_univ : maximalExtensionRamifiedIn K Set.univ = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hfd : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
  have hle : IntermediateField.adjoin K {x} ≤ maximalExtensionRamifiedIn K Set.univ :=
    le_iSup_of_le (IntermediateField.adjoin K {x}) <| le_iSup_of_le hfd <|
      le_iSup_of_le (fun v hv => (hv (Set.mem_univ v)).elim) <|
        le_iSup_of_le (fun w hw => (hw (Set.mem_univ _)).elim) le_rfl
  exact hle (IntermediateField.mem_adjoin_simple_self K x)

omit [NumberField K] in
/-- `K_S` grows with `S`.
Catalogue: nt-def-maximal-extension-unramified-outside-s-and-g-s. -/
theorem maximalExtensionRamifiedIn_mono {S T : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    maximalExtensionRamifiedIn K S ≤ maximalExtensionRamifiedIn K T :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_le fun hS =>
    le_iSup_of_le (fun v hv => hS v fun hvS => hv (h hvS)) le_rfl

variable (K) in
omit [NumberField K] in
/-- For `S` the set of all primes, `G_S ≅ G_K = Gal(K^s/K)`.
Catalogue: nt-def-maximal-extension-unramified-outside-s-and-g-s. -/
theorem nonempty_galoisGroupRamifiedIn_univ :
    Nonempty (GaloisGroupRamifiedIn K Set.univ ≃*
      (SeparableClosure K ≃ₐ[K] SeparableClosure K)) :=
  ⟨AlgEquiv.autCongr ((IntermediateField.equivOfEq (maximalExtensionRamifiedIn_univ K)).trans
    IntermediateField.topEquiv)⟩

/-- `ℤ → 𝓞 ℚ` is surjective. -/
theorem algebraMap_int_ratRingOfIntegers_surjective :
    Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
  intro x
  refine ⟨Rat.ringOfIntegersEquiv x, ?_⟩
  rw [show algebraMap ℤ (𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm.toRingHom from
    RingHom.ext_int _ _]
  exact Rat.ringOfIntegersEquiv.symm_apply_apply x

/-- The ramification index of a prime of `𝓞 L` over `𝓞 ℚ` is the one over `ℤ`. -/
theorem ramificationIdx_ratRingOfIntegers {L : Type*} [Field L] [Algebra ℚ L]
    (q : Ideal (𝓞 L)) [q.IsPrime] : q.ramificationIdx (𝓞 ℚ) = q.ramificationIdx ℤ := by
  have hI : (q.under ℤ).map (algebraMap ℤ (Localization.AtPrime q)) =
      (q.under (𝓞 ℚ)).map (algebraMap (𝓞 ℚ) (Localization.AtPrime q)) := by
    rw [← Ideal.under_under (B := 𝓞 ℚ) q, Ideal.under,
      IsScalarTower.algebraMap_eq ℤ (𝓞 ℚ) (Localization.AtPrime q), ← Ideal.map_map,
      Ideal.map_comap_of_surjective _ algebraMap_int_ratRingOfIntegers_surjective]
  rw [Ideal.ramificationIdx_def, Ideal.ramificationIdx_def, hI]

/-- `ℚ_{S_∞} = ℚ` (Minkowski): every finite extension of `ℚ` unramified at all finite primes is
`ℚ`, so `K_S` excludes every nontrivial extension for `K = ℚ`, `S = S_∞`.
Catalogue: nt-def-maximal-extension-unramified-outside-s-and-g-s. -/
theorem maximalExtensionRamifiedIn_rat_empty :
    maximalExtensionRamifiedIn ℚ (∅ : Set (HeightOneSpectrum (𝓞 ℚ))) = ⊥ := by
  unfold maximalExtensionRamifiedIn maximalUnramifiedOutside
  refine eq_bot_iff.2 (iSup_le fun L => iSup_le fun hfd => iSup_le fun hL => iSup_le fun _ => ?_)
  have : NumberField L := NumberField.of_module_finite ℚ L
  have h1 : Module.finrank ℚ L = 1 := by
    by_contra H
    obtain ⟨P, hP, hPu⟩ := NumberField.exists_not_isUnramifiedAt_int (K := L) (𝒪 := 𝓞 L) H
    have hP0 : P.under (𝓞 ℚ) ≠ ⊥ := fun h0 =>
      Ideal.IsMaximal.ne_bot_of_isIntegral_int P (Ideal.eq_bot_of_comap_eq_bot h0)
    have := hL ⟨P.under (𝓞 ℚ), inferInstance, hP0⟩ (Set.notMem_empty _) P hP.isPrime ⟨rfl⟩
    rw [ramificationIdx_ratRingOfIntegers, Ideal.ramificationIdx_eq_one_iff] at this
    exact hPu this
  exact (IntermediateField.finrank_eq_one_iff.1 h1).le

variable (K) in
/-- For `S = S_∞` (finite part `∅`) the ring of `S`-integers `R_{K,S}` is
`𝓞_K`, the bottom `𝓞_K`-subalgebra of `K` (Mathlib's `IsDedekindDomain.integer_empty`).
Catalogue: nt-def-ring-of-s-integers. -/
theorem integer_empty_eq_bot : (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K = ⊥ :=
  IsDedekindDomain.integer_empty (𝓞 K) K

variable (K) in
/-- `E_{K,S} ≅ R_{K,S}^×`: the `S`-units are the units of the `S`-integers
(Mathlib's `Set.unitEquivUnitsInteger`).
Catalogue: nt-def-ring-of-s-integers. -/
theorem nonempty_unit_mulEquiv_units_integer (S : Set (HeightOneSpectrum (𝓞 K))) :
    Nonempty (S.unit K ≃* (S.integer K)ˣ) :=
  ⟨S.unitEquivUnitsInteger K⟩

variable (K) in
/-- For `S` all primes every prime `ℓ` lies in `P`: `K(ζ_{ℓ^m}) ⊆ K^s = K_S` and
`[ℚ(ζ_{ℓ^m}) : ℚ] = ℓ^{m-1}(ℓ-1)` divides `[K : ℚ] [K(ζ_{ℓ^m}) : K]`.
Catalogue: nt-def-the-set-of-primes-p-for-the-pair-k-s. -/
theorem prime_mem_primesDividingDegreeRamifiedIn_univ {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ℓ ∈ primesDividingDegreeRamifiedIn K Set.univ := by
  refine ⟨hℓ, fun n => ?_⟩
  obtain ⟨d, a, hda, ha⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Module.finrank_pos (R := ℚ) (M := K)).ne' ℓ hℓ.one_lt.ne'
  have hm : 0 < ℓ ^ (n + d + 1) := pow_pos hℓ.pos _
  have : NeZero ((ℓ ^ (n + d + 1) : ℕ) : K) := ⟨by exact_mod_cast hm.ne'⟩
  obtain ⟨ζ, hζ⟩ :=
    HasEnoughRootsOfUnity.exists_primitiveRoot (SeparableClosure K) (ℓ ^ (n + d + 1))
  set L := IntermediateField.adjoin K {ζ}
  have hζi : IsIntegral K ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hfd : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hζi
  refine ⟨L, by rw [maximalExtensionRamifiedIn_univ]; exact le_top, hfd, ?_⟩
  have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) = ℓ ^ (n + d) * (ℓ - 1) := by
    rw [IntermediateField.adjoin.finrank (hζ.isIntegral hm).tower_top,
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ hm, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime_pow_succ hℓ]
  have h2 : IntermediateField.adjoin ℚ {ζ} ≤ L.restrictScalars ℚ :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self K ζ)
  have h3 : Module.finrank ℚ (L.restrictScalars ℚ) =
      Module.finrank ℚ K * Module.finrank K L :=
    (Module.finrank_mul_finrank ℚ K L).symm
  have h4 := IntermediateField.finrank_dvd_of_le_right h2
  rw [h1, h3, ha] at h4
  have h5 : ℓ ^ d * ℓ ^ n ∣ ℓ ^ d * (a * Module.finrank K L) := by
    rw [← pow_add, add_comm, ← mul_assoc]
    exact (Dvd.intro _ rfl).trans h4
  exact (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hda)).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hℓ.pos d) h5)

omit [NumberField K] in
/-- `P` grows with `S` (because `K_S` does).
Catalogue: nt-def-the-set-of-primes-p-for-the-pair-k-s. -/
theorem primesDividingDegreeRamifiedIn_mono {S T : Set (HeightOneSpectrum (𝓞 K))}
    (h : S ⊆ T) : primesDividingDegreeRamifiedIn K S ⊆ primesDividingDegreeRamifiedIn K T :=
  fun _ ⟨hℓ, hn⟩ => ⟨hℓ, fun n =>
    let ⟨L, hL, hfd, hd⟩ := hn n
    ⟨L, hL.trans (maximalExtensionRamifiedIn_mono h), hfd, hd⟩⟩

omit [NumberField K] in
/-- `1 ∉ P`: `P` consists of primes.
Catalogue: nt-def-the-set-of-primes-p-for-the-pair-k-s. -/
theorem one_not_mem_primesDividingDegreeRamifiedIn (S : Set (HeightOneSpectrum (𝓞 K))) :
    1 ∉ primesDividingDegreeRamifiedIn K S := fun h => Nat.not_prime_one h.1

/-- `J_{K,S} ∩ U_{K,S} = 1`.
Catalogue: nt-def-s-id-le-group-j-f-s. -/
theorem sIdeles_inf_sUnitIdeles (S : Set (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.sIdeles S ⊓ IdeleGroup.sUnitIdeles S = ⊥ := by
  refine eq_bot_iff.2 fun a ha => ?_
  obtain ⟨hJ, h1, h2, -⟩ := Subgroup.mem_inf.1 ha
  exact (Subgroup.mem_bot).2 <| Prod.ext (funext h1) <| Subtype.ext <| funext fun v => by
    by_cases hv : v ∈ S
    exacts [h2 v hv, hJ v hv]

/-- For `S` all primes, `J_{K,S} = J_K`.
Catalogue: nt-def-s-id-le-group-j-f-s. -/
theorem sIdeles_univ : IdeleGroup.sIdeles (Set.univ : Set (HeightOneSpectrum (𝓞 K))) = ⊤ :=
  eq_top_iff.2 fun _ _ v hv => (hv (Set.mem_univ v)).elim

/-- `sProj` is the identity on `J_{K,S}`.
Catalogue: nt-def-s-id-le-group-j-f-s. -/
theorem sProj_of_mem {S : Set (HeightOneSpectrum (𝓞 K))} {a : IdeleGroup K}
    (ha : a ∈ IdeleGroup.sIdeles S) : (IdeleGroup.sProj S a : IdeleGroup K) = a := by
  classical
  refine Prod.ext rfl <| Subtype.ext <| funext fun v => ?_
  show (if v ∈ S then a.2.1 v else 1) = a.2.1 v
  split_ifs with hv
  · rfl
  · exact (ha v hv).symm

/-- For `S` all primes, `U_{K,S} = 1`.
Catalogue: nt-def-u-f-s-id-les-integral-and-trivial-outside-s. -/
theorem sUnitIdeles_univ :
    IdeleGroup.sUnitIdeles (Set.univ : Set (HeightOneSpectrum (𝓞 K))) = ⊥ :=
  eq_bot_iff.2 fun _ ⟨h1, h2, _⟩ => (Subgroup.mem_bot).2 <|
    Prod.ext (funext h1) <| Subtype.ext <| funext fun v => h2 v (Set.mem_univ v)

/-- `E_{K,S} → J_{K,S}` is injective (`S_∞ ≠ ∅`).
Catalogue: nt-def-s-id-le-class-group-c-f-s. -/
theorem sUnitEmbedding_injective (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (IdeleGroup.sUnitEmbedding (K := K) S) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have := congrArg (fun a : IdeleGroup.sIdeles S => ((a : IdeleGroup K).1 w : w.Completion)) hx
  change algebraMap K w.Completion ((x : Kˣ) : K) = 1 at this
  exact Subtype.ext <| Units.ext <| (algebraMap K w.Completion).injective
    (by rw [this, show (((1 : S.unit K) : Kˣ) : K) = 1 from rfl, map_one])

variable (K) in
/-- For `S` all primes, `C_{K,S} ≅ C_K`: `J_{K,all} = J_K` and `E_{K,all} = K^×` embeds as the
principal idèles.
Catalogue: nt-def-s-id-le-class-group-c-f-s. -/
theorem nonempty_sIdeleClassGroup_univ :
    Nonempty (SIdeleClassGroup K Set.univ ≃* IdeleClassGroup K) := by
  refine ⟨QuotientGroup.congr _ _
    ((MulEquiv.subgroupCongr sIdeles_univ).trans Subgroup.topEquiv) ?_⟩
  have hmem (a : IdeleGroup K) : a ∈ IdeleGroup.sIdeles Set.univ := by
    rw [sIdeles_univ]; trivial
  ext a
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (sProj_of_mem (hmem _)).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨IdeleGroup.sUnitEmbedding Set.univ ⟨x, fun v hv => (hv (Set.mem_univ v)).elim⟩,
      ⟨_, rfl⟩, sProj_of_mem (hmem _)⟩

/-- The finite component of a principal idèle at a prime where its valuation is `1`
is a unit of `O_v`. -/
theorem principal_mem_units {x : Kˣ} {v : HeightOneSpectrum (𝓞 K)}
    (h : v.valuation K (x : K) = 1) :
    (IdeleGroup.principal K x).2.1 v ∈
      (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  refine ⟨?_, ?_⟩
  · show Valued.v ((x : K) : v.adicCompletion K) ≤ 1
    rw [valuedAdicCompletion_eq_valuation', h]
  · show Valued.v (((x⁻¹ : Kˣ) : K) : v.adicCompletion K) ≤ 1
    rw [valuedAdicCompletion_eq_valuation', Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]

/-- `E_{K,S}` dies in `C_S(K)`: the image of `(x)_{w ∈ S}` in `C_K / U_{K,S}` is `1`, since
`x` is principal and its components outside `S` are units (Milne's map `C_{K,S} → C_S(K)`).
Catalogue: nt-def-c-s-f-c-f-u-f-s. -/
theorem mk_sUnitEmbedding_sIdeleClassQuotient (S : Set (HeightOneSpectrum (𝓞 K)))
    (x : S.unit K) :
    (QuotientGroup.mk (QuotientGroup.mk
      ((IdeleGroup.sUnitEmbedding S x : IdeleGroup.sIdeles S) : IdeleGroup K) :
        IdeleClassGroup K) : SIdeleClassQuotient K S) = 1 := by
  classical
  set p := IdeleGroup.principal K (x : Kˣ)
  set a : IdeleGroup K := ((IdeleGroup.sUnitEmbedding S x : IdeleGroup.sIdeles S) : IdeleGroup K)
  have hu : a⁻¹ * p ∈ IdeleGroup.sUnitIdeles S := by
    refine ⟨fun w => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · show (p.1 w)⁻¹ * p.1 w = 1
      exact inv_mul_cancel _
    · show (if v ∈ S then p.2.1 v else 1)⁻¹ * p.2.1 v = 1
      rw [if_pos hv, inv_mul_cancel]
    · show (if v ∈ S then p.2.1 v else 1)⁻¹ * p.2.1 v ∈ _
      rw [if_neg hv, inv_one, one_mul]
      exact principal_mem_units (x.2 v hv)
  have hp : (QuotientGroup.mk p : IdeleClassGroup K) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩
  have ha : (QuotientGroup.mk a : IdeleClassGroup K) =
      (QuotientGroup.mk (a⁻¹ * p) : IdeleClassGroup K)⁻¹ := by
    rw [QuotientGroup.mk_mul, hp, mul_one, QuotientGroup.mk_inv, inv_inv]
  rw [ha, QuotientGroup.mk_inv, inv_eq_one]
  exact (QuotientGroup.eq_one_iff _).2 ⟨_, hu, rfl⟩

variable (K) in
/-- For `S` all primes, `C_S(K) ≅ C_K`.
Catalogue: nt-def-c-s-f-c-f-u-f-s. -/
theorem nonempty_sIdeleClassQuotient_univ :
    Nonempty (SIdeleClassQuotient K Set.univ ≃* IdeleClassGroup K) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (by rw [sUnitIdeles_univ, Subgroup.map_bot])).trans
    QuotientGroup.quotientBot⟩

variable (K) in
/-- The image in `C_K` of the identity component of `J_K` lies in `D_K`.
Catalogue: nt-def-identity-components-d-s-f-and-d-f. -/
theorem image_connectedComponent_subset_identityComponent :
    QuotientGroup.mk '' connectedComponent (1 : IdeleGroup K) ⊆
      IdeleClassGroup.identityComponent K := by
  have h := (QuotientGroup.continuous_mk (N := (IdeleGroup.principal K).range)
    ).image_connectedComponent_subset 1
  rw [QuotientGroup.mk_one] at h
  exact h

/-- `D_K` maps into `D_S(K)` under `C_K → C_S(K)`.
Catalogue: nt-def-identity-components-d-s-f-and-d-f. -/
theorem image_identityComponent_subset (S : Set (HeightOneSpectrum (𝓞 K))) :
    QuotientGroup.mk '' IdeleClassGroup.identityComponent K ⊆
      SIdeleClassQuotient.identityComponent K S := by
  have h := (QuotientGroup.continuous_mk
    (N := (IdeleGroup.sUnitIdeles S).map (QuotientGroup.mk' (IdeleGroup.principal K).range))
    ).image_connectedComponent_subset 1
  rw [QuotientGroup.mk_one] at h
  exact h

/-- `E_S ⊆ R_S^×`: every element of `E_S` lies in `R_S`.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem mem_sIntegersLimit_of_mem_sUnitsLimit {S : Set (HeightOneSpectrum (𝓞 K))}
    {x : (SeparableClosure K)ˣ} (hx : x ∈ sUnitsLimit K S) :
    (x : SeparableClosure K) ∈ sIntegersLimit K S := by
  unfold sUnitsLimit at hx
  refine Subgroup.iSup_induction _
    (C := fun y : (SeparableClosure K)ˣ => (y : SeparableClosure K) ∈ sIntegersLimit K S)
    hx (fun F y hy => ?_) (by rw [Units.val_one]; exact one_mem _)
    (fun y z hy hz => by rw [Units.val_mul]; exact mul_mem hy hz)
  obtain ⟨z, hz, rfl⟩ := hy
  exact (le_iSup (fun F : FiniteSubext K S =>
    ((primesAbove F.1 S).integer F.1).toSubring.map F.1.val.toRingHom) F)
    ⟨(z : F.1), fun v hv => (hz v hv).le, rfl⟩

/-- `E_S ⊆ J_S` (the `S`-units enter through `J_{F,S}`, not the diagonal of `J_F`).
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleDirectLimit.sUnits_le_sIdeles {S : Set (HeightOneSpectrum (𝓞 K))}
    (J : IdeleDirectLimit K S) : J.sUnits ≤ J.sIdeles :=
  iSup_mono fun _ => by
    rintro _ ⟨y, -, rfl⟩
    exact ⟨y, y.2, rfl⟩

/-- Every prime of `𝓞 F` lies over a prime of `𝓞 K`, so `S_F` is every prime of
`𝓞 F` when `S` is every prime of `𝓞 K`. -/
theorem primesAbove_univ (F : Type*) [Field F] [NumberField F] [Algebra K F] :
    primesAbove F (Set.univ : Set (HeightOneSpectrum (𝓞 K))) = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  have h0 : w.asIdeal.under (𝓞 K) ≠ ⊥ := fun h => w.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)
  exact ⟨⟨w.asIdeal.under (𝓞 K), inferInstance, h0⟩, Set.mem_univ _, ⟨rfl⟩⟩

/-- For `S` all primes, `J_S` is the whole limit `J` (Milne: `J_S = J^s`).
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleDirectLimit.sIdeles_univ (J : IdeleDirectLimit K Set.univ) : J.sIdeles = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨F, a, rfl⟩ := J.exists_eq x
  refine Subgroup.mem_iSup_of_mem F ⟨a, ?_, rfl⟩
  rw [primesAbove_univ, NumberField.SIdeleSanity.sIdeles_univ]
  trivial

/-- For `S` all primes, `U_S = 1`.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleDirectLimit.sUnitIdeles_univ (J : IdeleDirectLimit K Set.univ) :
    J.sUnitIdeles = ⊥ :=
  iSup_eq_bot.2 fun F => by
    rw [primesAbove_univ, NumberField.SIdeleSanity.sUnitIdeles_univ, Subgroup.map_bot]

/-- The limit `J` is not the trivial group (the trivial cocone is excluded): `-1 ∈ J_F` for
`F = K` stays `≠ 1` in `J`.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleDirectLimit.nontrivial {S : Set (HeightOneSpectrum (𝓞 K))}
    (J : IdeleDirectLimit K S) : Nontrivial J.carrier := by
  obtain ⟨F₀⟩ : Nonempty (FiniteSubext K S) := ⟨⟨⊥, bot_le, inferInstance⟩⟩
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F₀.1))
  refine ⟨⟨J.ι F₀ (IdeleGroup.principal F₀.1 (-1)), 1, fun h => ?_⟩⟩
  have h1 := congrArg (fun a : IdeleGroup F₀.1 => ((a.1 w : (w.Completion)ˣ) : w.Completion))
    ((map_eq_one_iff _ (J.injective F₀)).1 h)
  change algebraMap F₀.1 w.Completion (-1) = 1 at h1
  rw [map_neg, map_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two] at h1
  have : CharZero w.Completion :=
    charZero_of_injective_algebraMap (algebraMap F₀.1 w.Completion).injective
  exact two_ne_zero h1

namespace IdeleGroup

open NumberField.IdeleGroup

/-- The infinite component of `(a)_{w ∈ S}` is `a`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-def-s-id-le-class-group-c-f-s. -/
theorem sUnitEmbedding_inf (S : Set (HeightOneSpectrum (𝓞 K))) (x : S.unit K)
    (w : InfinitePlace K) :
    ((sUnitEmbedding S x : IdeleGroup K).1 w : w.Completion) =
      algebraMap K w.Completion ((x : Kˣ) : K) := rfl

open Classical in
/-- The finite component of `(a)_{w ∈ S}` at `v`: `a` for `v ∈ S`, `1` otherwise.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-def-s-id-le-class-group-c-f-s. -/
theorem sUnitEmbedding_fin (S : Set (HeightOneSpectrum (𝓞 K))) (x : S.unit K)
    (v : HeightOneSpectrum (𝓞 K)) :
    ((sUnitEmbedding S x : IdeleGroup K).2.1 v : v.adicCompletion K) =
      if v ∈ S then (((x : Kˣ) : K) : v.adicCompletion K) else 1 := by
  by_cases hv : v ∈ S
  · rw [if_pos hv]
    exact congrArg Units.val (if_pos hv)
  · rw [if_neg hv]
    exact congrArg Units.val (if_neg hv)

section Map

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- `F_v → L_w` carries `O_v` into `O_w`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem adicCompletionMap_mem_integers (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] {x : v.adicCompletion F}
    (hx : x ∈ v.adicCompletionIntegers F) :
    adicCompletionMap v w x ∈ w.adicCompletionIntegers L := by
  have hO : IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
    Valued.isOpen_integer _
  have hC : IsClosed
      (adicCompletionMap v w ⁻¹' (w.adicCompletionIntegers L : Set (w.adicCompletion L))) :=
    (Valued.isClosed_integer _).preimage (continuous_adicCompletionMap v w)
  have hsub := (denseRange_algebraMap (R := 𝓞 F) (K := F) v).open_subset_closure_inter hO hx
  refine closure_minimal ?_ hC hsub
  rintro _ ⟨hk, k, rfl⟩
  change Valued.v ((k : F) : v.adicCompletion F) ≤ 1 at hk
  show Valued.v (adicCompletionMap v w (k : v.adicCompletion F)) ≤ 1
  rw [valuedAdicCompletion_eq_valuation'] at hk
  rw [adicCompletionMap_coe, valuedAdicCompletion_eq_valuation', ← valuation_liesOver L v w]
  exact pow_le_one' hk _

/-- `F_v → L_w` carries `O_v^×` into `O_w^×`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem adicCompletionMap_mem_units (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] {x : (v.adicCompletion F)ˣ}
    (hx : x ∈ (Submonoid.ofClass (v.adicCompletionIntegers F)).units) :
    Units.map (adicCompletionMap v w : v.adicCompletion F →* w.adicCompletion L) x ∈
      (Submonoid.ofClass (w.adicCompletionIntegers L)).units :=
  ⟨adicCompletionMap_mem_integers v w hx.1, adicCompletionMap_mem_integers v w hx.2⟩

/-- The infinite components of the idèle map.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem map_inf (a : IdeleGroup F) (w : InfinitePlace L) :
    ((map F L a).1 w : w.Completion) =
      LiesOver.completionMap (v := w.comap (algebraMap F L)) (w := w)
        (a.1 (w.comap (algebraMap F L)) : (w.comap (algebraMap F L)).Completion) := by
  rfl

/-- The finite components of the idèle map.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem map_fin (a : IdeleGroup F) (w : HeightOneSpectrum (𝓞 L)) :
    ((map F L a).2.1 w : w.adicCompletion L) =
      adicCompletionMap (w.under (𝓞 F)) w
        (a.2.1 (w.under (𝓞 F)) : (w.under (𝓞 F)).adicCompletion F) := by
  rfl

/-- The finite components of the idèle map, as units.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem map_fin_units (a : IdeleGroup F) (w : HeightOneSpectrum (𝓞 L)) :
    (map F L a).2.1 w = Units.map (adicCompletionMap (w.under (𝓞 F)) w :
      (w.under (𝓞 F)).adicCompletion F →* w.adicCompletion L) (a.2.1 (w.under (𝓞 F))) :=
  Units.ext (map_fin a w)

/-- `F_w → L_u` at an infinite place extends `F → L`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem completionMap_algebraMap {v : InfinitePlace F} {w : InfinitePlace L} [w.LiesOver v]
    (x : F) : LiesOver.completionMap (v := v) (w := w) (algebraMap F v.Completion x) =
      algebraMap L w.Completion (algebraMap F L x) := by
  have h : algebraMap F v.Completion x = ((WithAbs.toAbs v.1 x : WithAbs v.1) : v.Completion) :=
    rfl
  rw [h, LiesOver.completionMap_coe]
  rfl

end Map

end IdeleGroup

section Primes

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra K F]
  [Algebra K L] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- For `K ⊆ F ⊆ L`, a prime `w` of `L` lies over `S` iff `w ∩ 𝓞_F` does.
See more: milne-adt, §4, p. 48, prose.
Catalogue: nt-def-maximal-extension-unramified-outside-s-and-g-s. -/
theorem under_mem_primesAbove_iff [Algebra F L] [IsScalarTower K F L]
    (w : HeightOneSpectrum (𝓞 L)) : w.under (𝓞 F) ∈ primesAbove F S ↔ w ∈ primesAbove L S := by
  have h : (w.under (𝓞 F)).asIdeal.under (𝓞 K) = w.asIdeal.under (𝓞 K) := by
    show Ideal.comap _ (Ideal.comap _ w.asIdeal) = Ideal.comap _ w.asIdeal
    rw [Ideal.comap_comap]
    congr 1
    ext x
    exact (IsScalarTower.algebraMap_apply K F L (x : K)).symm
  exact ⟨fun ⟨v, hv, hlo⟩ => ⟨v, hv, ⟨hlo.over.trans h⟩⟩,
    fun ⟨v, hv, hlo⟩ => ⟨v, hv, ⟨hlo.over.trans h.symm⟩⟩⟩

variable (φ : F →+* L) (hφ : ∀ r : K, φ (algebraMap K F r) = algebraMap K L r)
include hφ

/-- A `K`-embedding `F → L` carries `R_{F,S_F}` into `R_{L,S_L}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem map_mem_integer_primesAbove {x : F} (hx : x ∈ (primesAbove F S).integer F) :
    φ x ∈ (primesAbove L S).integer L := by
  letI := φ.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun r => (hφ r).symm
  intro w hw
  rw [show φ x = algebraMap F L x from rfl, ← valuation_liesOver L (w.under (𝓞 F)) w]
  exact pow_le_one' (hx _ fun h => hw ((under_mem_primesAbove_iff w).1 h)) _

/-- A `K`-embedding `F → L` carries `E_{F,S_F}` into `E_{L,S_L}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem map_mem_unit_primesAbove {x : Fˣ} (hx : x ∈ (primesAbove F S).unit F) :
    Units.map φ.toMonoidHom x ∈ (primesAbove L S).unit L := by
  letI := φ.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun r => (hφ r).symm
  intro w hw
  rw [Units.coe_map, show φ.toMonoidHom (x : F) = algebraMap F L x from rfl,
    ← valuation_liesOver L (w.under (𝓞 F)) w,
    hx _ fun h => hw ((under_mem_primesAbove_iff w).1 h), one_pow]

/--The idèle map of a `K`-embedding `F → L` carries `J_{F,S_F}` into `J_{L,S_L}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleGroup.mapOfRingHom_mem_sIdeles {a : IdeleGroup F}
    (ha : a ∈ IdeleGroup.sIdeles (primesAbove F S)) :
    IdeleGroup.mapOfRingHom φ a ∈ IdeleGroup.sIdeles (primesAbove L S) := by
  letI := φ.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun r => (hφ r).symm
  intro w hw
  show IdeleGroup.map F L a |>.2.1 w = 1
  rw [IdeleGroup.map_fin_units, ha _ fun h => hw ((under_mem_primesAbove_iff w).1 h), map_one]

/--The idèle map of a `K`-embedding `F → L` carries `U_{F,S_F}` into `U_{L,S_L}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleGroup.mapOfRingHom_mem_sUnitIdeles {a : IdeleGroup F}
    (ha : a ∈ IdeleGroup.sUnitIdeles (primesAbove F S)) :
    IdeleGroup.mapOfRingHom φ a ∈ IdeleGroup.sUnitIdeles (primesAbove L S) := by
  letI := φ.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun r => (hφ r).symm
  show IdeleGroup.map F L a ∈ _
  refine ⟨fun w => Units.ext ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [IdeleGroup.map_inf, ha.1]
    simp only [Units.val_one, map_one]
  · rw [IdeleGroup.map_fin_units, ha.2.1 _ ((under_mem_primesAbove_iff w).2 hw), map_one]
  · rw [IdeleGroup.map_fin_units]
    exact IdeleGroup.adicCompletionMap_mem_units _ w
      (ha.2.2 _ fun h => hw ((under_mem_primesAbove_iff w).1 h))

/--The idèle map of a `K`-embedding `φ : F → L` sends `(a)_{w ∈ S_F}` to `(φ a)_{w ∈ S_L}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleGroup.mapOfRingHom_sUnitEmbedding (x : (primesAbove F S).unit F) :
    IdeleGroup.mapOfRingHom φ (IdeleGroup.sUnitEmbedding (primesAbove F S) x : IdeleGroup F) =
      (IdeleGroup.sUnitEmbedding (primesAbove L S)
        ⟨Units.map φ.toMonoidHom x, map_mem_unit_primesAbove φ hφ x.2⟩ : IdeleGroup L) := by
  letI := φ.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun r => (hφ r).symm
  show IdeleGroup.map F L _ = _
  refine Prod.ext (funext fun w => Units.ext ?_) (Subtype.ext (funext fun w => Units.ext ?_))
  · rw [IdeleGroup.map_inf, IdeleGroup.sUnitEmbedding_inf, IdeleGroup.sUnitEmbedding_inf,
      Units.coe_map]
    exact IdeleGroup.completionMap_algebraMap _
  · rw [IdeleGroup.map_fin, IdeleGroup.sUnitEmbedding_fin, IdeleGroup.sUnitEmbedding_fin,
      Units.coe_map]
    by_cases hw : w ∈ primesAbove L S
    · rw [if_pos ((under_mem_primesAbove_iff w).2 hw), if_pos hw, adicCompletionMap_coe]
      rfl
    · rw [if_neg fun h => hw ((under_mem_primesAbove_iff w).1 h), if_neg hw, map_one]

end Primes

/-- Two elements of `J` come from one `J_F`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleLimit.exists_of₂ {S : Set (HeightOneSpectrum (𝓞 K))} (x y : IdeleLimit K S) :
    ∃ F a b, IdeleLimit.of F a = x ∧ IdeleLimit.of F b = y := by
  obtain ⟨F, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x y
  exact ⟨F, a, b, rfl, rfl⟩

/-- `D_K` is preconnected (it is the connected component of `1`, not all of `C_K`).
Catalogue: nt-def-identity-components-d-s-f-and-d-f. -/
theorem isPreconnected_identityComponent :
    IsPreconnected (IdeleClassGroup.identityComponent K) :=
  isPreconnected_connectedComponent

/-- `D_S(K)` is preconnected.
Catalogue: nt-def-identity-components-d-s-f-and-d-f. -/
theorem isPreconnected_sIdeleClassQuotient_identityComponent
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsPreconnected (SIdeleClassQuotient.identityComponent K S) :=
  isPreconnected_connectedComponent

variable (K) in
/-- For `S` all primes, `C_K → C_S(K)` is the isomorphism `C_K ≅ C_{all}(K)` (a homeomorphism:
`U_{K,all} = 1`), and it carries `D_K` onto `D_{all}(K)`.
Catalogue: nt-def-identity-components-d-s-f-and-d-f. -/
theorem image_identityComponent_univ :
    QuotientGroup.mk '' IdeleClassGroup.identityComponent K =
      SIdeleClassQuotient.identityComponent K Set.univ := by
  have hN : (IdeleGroup.sUnitIdeles (Set.univ : Set (HeightOneSpectrum (𝓞 K)))).map
      (QuotientGroup.mk' (IdeleGroup.principal K).range) = ⊥ := by
    rw [sUnitIdeles_univ, Subgroup.map_bot]
  have hinj : Function.Injective
      (QuotientGroup.mk : IdeleClassGroup K → SIdeleClassQuotient K Set.univ) := fun a b h => by
    have := QuotientGroup.eq.1 h
    rw [hN, Subgroup.mem_bot, inv_mul_eq_one] at this
    exact this
  let e := Equiv.ofBijective _ ⟨hinj, QuotientGroup.mk_surjective⟩
  have hc : Continuous e.symm := continuous_coinduced_dom.2
    (continuous_id.congr fun x => (e.symm_apply_apply x).symm)
  refine (image_identityComponent_subset Set.univ).antisymm fun y hy => ?_
  have h := hc.image_connectedComponent_subset (1 : SIdeleClassQuotient K Set.univ)
  have h1 : e.symm 1 = 1 := e.symm_apply_eq.2 rfl
  have := h ⟨y, hy, rfl⟩
  rw [h1] at this
  exact ⟨e.symm y, this, e.apply_symm_apply y⟩

/-- `σ ∈ G_S` fixing `F ⊆ K_S` pointwise fixes `ι_F(J_F)`: `σ • ι_F a = ι_F a`.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleLimit.smul_of_of_forall_eq {S : Set (HeightOneSpectrum (𝓞 K))}
    (σ : GaloisGroupRamifiedIn K S) (F : FiniteSubext K S)
    (hσ : ∀ x : F.1, ((σ (IntermediateField.inclusion F.2.1 x) : maximalExtensionRamifiedIn K S) :
      SeparableClosure K) = x)
    (a : IdeleGroup F.1) : σ • IdeleLimit.of F a = IdeleLimit.of F a := by
  have h : FiniteSubext.galoisImage σ F ≤ F := fun _ hy => by
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    have hx : FiniteSubext.galoisMap σ F x = (x : SeparableClosure K) := hσ x
    rw [hx]
    exact x.2
  calc σ • IdeleLimit.of F a = IdeleLimit.of (FiniteSubext.galoisImage σ F)
        (IdeleLimit.galoisIdele σ F a) := rfl
    _ = IdeleLimit.of F (ideleTransition K S _ F h (IdeleLimit.galoisIdele σ F a)) :=
        (DirectLimit.mk_apply (f := ideleTransition K S) _ F _ h).symm
    _ = IdeleLimit.of F (IdeleGroup.mapOfRingHom
          ((IntermediateField.inclusion (h : (FiniteSubext.galoisImage σ F).1 ≤ F.1)).toRingHom.comp
            (FiniteSubext.galoisRingHom σ F)) a) :=
        congrArg (IdeleLimit.of F) (IdeleGroup.functoriality.map_comp _ _ a)
    _ = IdeleLimit.of F (IdeleGroup.mapOfRingHom (RingHom.id F.1) a) :=
        congrArg (fun ψ => IdeleLimit.of F (IdeleGroup.mapOfRingHom ψ a))
          (RingHom.ext fun x => Subtype.ext (hσ x))
    _ = IdeleLimit.of F a :=
        congrArg (IdeleLimit.of F) (IdeleGroup.functoriality.map_id _ (fun _ => rfl) a)

/-- `J_S` is `G_S`-stable: `σ • J_S ⊆ J_S`.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleLimit.smul_mem_sIdeles {S : Set (HeightOneSpectrum (𝓞 K))}
    (σ : GaloisGroupRamifiedIn K S) {x : IdeleLimit K S} (hx : x ∈ (ideleDirectLimit K S).sIdeles) :
    σ • x ∈ (ideleDirectLimit K S).sIdeles :=
  (σ • (⟨x, hx⟩ : (ideleDirectLimit K S).sIdeles)).2

/-- `J_S → C_S` is `G_S`-equivariant.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleLimit.mk_smul {S : Set (HeightOneSpectrum (𝓞 K))} (σ : GaloisGroupRamifiedIn K S)
    (x : (ideleDirectLimit K S).sIdeles) :
    (QuotientGroup.mk (σ • x) : (ideleDirectLimit K S).SIdeleClassGroup) =
      σ • (QuotientGroup.mk x : (ideleDirectLimit K S).SIdeleClassGroup) := rfl

/-- The idèle map of `φ : F → L` sends the principal idèle of `u ∈ F^×` to that of
`φ u`. -/
theorem IdeleGroup.mapOfRingHom_principal {F L : Type*} [Field F] [NumberField F] [Field L]
    [NumberField L] (φ : F →+* L) (u : Fˣ) :
    IdeleGroup.mapOfRingHom φ (IdeleGroup.principal F u) =
      IdeleGroup.principal L (Units.map φ.toMonoidHom u) := by
  let _ := φ.toAlgebra
  show IdeleGroup.map F L _ = _
  refine Prod.ext (funext fun w => Units.ext ?_) (Subtype.ext (funext fun w => Units.ext ?_))
  · rw [IdeleGroup.map_inf]
    exact IdeleGroup.completionMap_algebraMap _
  · rw [IdeleGroup.map_fin]
    exact adicCompletionMap_coe _ w _

/-- Principal idèles are equivariant: `σ • ι_F(u) = ι_{σF}(σ|_F u)` for `u ∈ F^×` (the trivial
action fails this: `σ|_F u ≠ u` for some `σ`, `u` as soon as `F ≠ K`).
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem IdeleLimit.smul_of_principal {S : Set (HeightOneSpectrum (𝓞 K))}
    (σ : GaloisGroupRamifiedIn K S) (F : FiniteSubext K S) (u : F.1ˣ) :
    σ • IdeleLimit.of F (IdeleGroup.principal F.1 u) =
      IdeleLimit.of (FiniteSubext.galoisImage σ F) (IdeleGroup.principal _
        (Units.map (FiniteSubext.galoisRingHom σ F).toMonoidHom u)) :=
  congrArg (IdeleLimit.of (FiniteSubext.galoisImage σ F))
    (IdeleGroup.mapOfRingHom_principal (FiniteSubext.galoisRingHom σ F) u)

/-- The actions on `E_S` and on `R_S` agree along `E_S ⊆ R_S`: both are `σ` on `K_S`.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem smul_sUnitsLimit_eq_smul_sIntegersLimit {S : Set (HeightOneSpectrum (𝓞 K))}
    (σ : GaloisGroupRamifiedIn K S) (x : sUnitsLimit K S) :
    (((σ • x : sUnitsLimit K S) : (SeparableClosure K)ˣ) : SeparableClosure K) =
      ((σ • (⟨_, mem_sIntegersLimit_of_mem_sUnitsLimit x.2⟩ : sIntegersLimit K S) :
        sIntegersLimit K S) : SeparableClosure K) :=
  rfl

/-- The action on `R_S` is not trivial: for `K = ℚ` and `S` all primes, a square root `i` of `-1`
lies in `R_S`, and some `σ ∈ G_S` moves it.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem exists_smul_sIntegersLimit_ne :
    ∃ (σ : GaloisGroupRamifiedIn ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))))
      (x : sIntegersLimit ℚ Set.univ), σ • x ≠ x := by
  have hE := maximalExtensionRamifiedIn_univ ℚ
  have : IsSepClosure ℚ (SeparableClosure ℚ) :=
    separableClosure.isSepClosure (F := ℚ) (E := AlgebraicClosure ℚ)
  have : IsGalois ℚ (SeparableClosure ℚ) := IsSepClosure.isGalois
  obtain ⟨i, hi⟩ := IsSepClosed.exists_root
    (Polynomial.X ^ 2 - Polynomial.C (-1) : Polynomial (SeparableClosure ℚ))
    (by rw [Polynomial.degree_X_pow_sub_C two_pos]; exact two_ne_zero)
    (Polynomial.separable_X_pow_sub_C _ two_ne_zero (neg_ne_zero.2 one_ne_zero))
  have hi2 : i ^ 2 = -1 := by
    rwa [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hi
  obtain ⟨τ, hτ⟩ : ∃ τ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ, τ i ≠ i := by
    by_contra! h
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed i).2 h)
    have h0 : algebraMap ℚ (SeparableClosure ℚ) (q ^ 2 + 1) = 0 := by
      rw [map_add, map_pow, map_one, hq, hi2, neg_add_cancel]
    have hq0 : q ^ 2 + 1 = 0 := (map_eq_zero_iff _ (algebraMap ℚ _).injective).1 h0
    nlinarith [sq_nonneg q]
  let σ : GaloisGroupRamifiedIn ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) :=
    (IntermediateField.equivOfEq hE).trans (IntermediateField.topEquiv.trans
      (τ.trans (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hE.symm))))
  let F : FiniteSubext ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) :=
    ⟨IntermediateField.adjoin ℚ {i}, by rw [hE]; exact le_top,
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)⟩
  have hx : i ∈ sIntegersLimit ℚ Set.univ :=
    (le_iSup (fun F : FiniteSubext ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) =>
      ((primesAbove F.1 Set.univ).integer F.1).toSubring.map F.1.val.toRingHom) F)
      ⟨⟨i, IntermediateField.mem_adjoin_simple_self ℚ i⟩,
        fun w hw => absurd (by rw [primesAbove_univ]; trivial) hw, rfl⟩
  exact ⟨σ, ⟨i, hx⟩, fun h => hτ (congrArg Subtype.val h)⟩

/-- Milne's `J^s = lim_→ J_F` for `K = ℚ` and `S` every prime (`ℚ_S = ℚ^s`): the direct limit of
the idèle groups of the number fields `F ⊆ ℚ^s` along the transition maps `J_F → J_{F'}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def ratIdeleDirectLimitUniv : IdeleDirectLimit ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) :=
  ideleDirectLimit ℚ Set.univ

/-- The system of `ratIdeleDirectLimitUniv` is not a single point: some finite `F ⊆ ℚ_S` has
`F ≠ ℚ` (`2 ∣ [F : ℚ]`, since `2 ∈ P(ℚ, all)`).
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem exists_finiteSubext_univ_ne_bot :
    ∃ F : FiniteSubext ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))), F.1 ≠ ⊥ := by
  obtain ⟨L, hL, hfd, hd⟩ :=
    (prime_mem_primesDividingDegreeRamifiedIn_univ ℚ Nat.prime_two).2 1
  refine ⟨⟨L, hL, hfd⟩, fun (h : L = ⊥) => ?_⟩
  rw [h, IntermediateField.finrank_bot, pow_one] at hd
  exact absurd (Nat.le_of_dvd one_pos hd) (by norm_num)

/-- The idèle maps `φ_* : J_F → J_L` of ring maps `φ : F → L` of number fields in `Type`, with
the functor laws `id_* = id` and `ψ_* ∘ φ_* = (ψ ∘ φ)_*`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def ratFunctoriality : IdeleGroup.Functoriality.{0} :=
  IdeleGroup.functoriality

/-- `ratFunctoriality` is not the trivial family: `id_*` sends the idèle `-1 ∈ J_ℚ` to `-1 ≠ 1`.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem ratFunctoriality_map_ne_one :
    ratFunctoriality.map (RingHom.id ℚ) (IdeleGroup.principal ℚ (-1)) ≠ 1 := by
  rw [ratFunctoriality.map_id (RingHom.id ℚ) (fun _ => rfl)]
  intro h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
  have h1 := congrArg (fun a : IdeleGroup ℚ => ((a.1 w : (w.Completion)ˣ) : w.Completion)) h
  change algebraMap ℚ w.Completion (-1) = 1 at h1
  rw [map_neg, map_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two] at h1
  have : CharZero w.Completion :=
    charZero_of_injective_algebraMap (algebraMap ℚ w.Completion).injective
  exact two_ne_zero h1

/-- A square root `i` of `-1` in `ℚ^s` (separably closed, `2 ≠ 0`).
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def ratSqrtNegOne : SeparableClosure ℚ :=
  (IsSepClosed.exists_eq_mul_self (-1 : SeparableClosure ℚ)).choose

theorem ratSqrtNegOne_mul_self : ratSqrtNegOne * ratSqrtNegOne = -1 :=
  (IsSepClosed.exists_eq_mul_self (-1 : SeparableClosure ℚ)).choose_spec.symm

/-- `ℚ(i) ⊆ ℚ^s = ℚ_S` for `S` every prime, a finite subextension of degree `2`.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def ratGaussianSubext : FiniteSubext ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) :=
  ⟨IntermediateField.adjoin ℚ {ratSqrtNegOne},
    (maximalExtensionRamifiedIn_univ ℚ).symm ▸ le_top,
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)⟩

/-- The bottom finite subextension `ℚ ⊆ ℚ_S`.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def ratBotSubext : FiniteSubext ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) :=
  ⟨⊥, bot_le, inferInstance⟩

/-- `ℚ(i) ≠ ℚ`: `i ∉ ℚ`, since a rational square is not `-1`.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
theorem ratGaussianSubext_ne_bot : ratGaussianSubext.1 ≠ ⊥ := by
  intro h
  have hi : ratSqrtNegOne ∈ (⊥ : IntermediateField ℚ (SeparableClosure ℚ)) :=
    h ▸ IntermediateField.mem_adjoin_simple_self ℚ ratSqrtNegOne
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hi
  have h1 : algebraMap ℚ (SeparableClosure ℚ) (q * q) = algebraMap ℚ _ (-1) := by
    rw [map_mul, hq, ratSqrtNegOne_mul_self, map_neg, map_one]
  have h2 := (algebraMap ℚ (SeparableClosure ℚ)).injective h1
  nlinarith [mul_self_nonneg q]

/-- Milne's restriction maps `J_{ℚ,S} → J_{ℚ(i),S}`, `U_{ℚ,S} → U_{ℚ(i),S}`,
`E_{ℚ,S} → E_{ℚ(i),S}`, `R_{ℚ,S} → R_{ℚ(i),S}` along the inclusion `ℚ ⊆ ℚ(i)` inside
`ℚ_S = ℚ^s`, `S` every prime.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def ratGaussianRestriction :
    FiniteSubext.Restriction (F := ratBotSubext) (L := ratGaussianSubext)
      (IntermediateField.inclusion (show ratBotSubext.1 ≤ ratGaussianSubext.1 from bot_le)) :=
  FiniteSubext.restriction _

end NumberField.SIdeleSanity
