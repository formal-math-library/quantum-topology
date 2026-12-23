import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith

/-!
# Complete local rings: residue fields and square-zero extensions

* A module is Hausdorff and complete for a nilpotent ideal.
* For local rings `R` and `S`, the map `R → S/𝔪_S` of an `R`-algebra `S` is surjective exactly
  when `R → S` is local and induces a bijection of residue fields.
* For a commutative local ring `R` with maximal ideal `𝔪` and an `R`-module `M`, the square-zero
  extension `R ⊕ M` is local with maximal ideal `𝔪 ⊕ M`, its residue field is that of `R`, and
  `(𝔪 ⊕ M)^n ⊆ 𝔪^n ⊕ 𝔪^(n-1) M`; so `(𝔪 ⊕ M)^(n+1) = 0` if `𝔪^n = 0`. If `R ⊕ M` is noetherian,
  then `M` is a finitely generated `R`-module.
* A local ring with a positive integer in its maximal ideal and a homomorphism to an ordered
  field is not complete (Hensel's lemma for `X² + X + n`); so the localisation of `ℤ` at `2` is
  not complete.
* The power series ring `R⟦X⟧` is complete for `(X)`, and is not a finitely generated `R`-module.
-/

open IsLocalRing

/-- A module is Hausdorff and complete for an ideal `I` with `I ^ n = 0`. -/
theorem IsAdicComplete.of_pow_eq_bot {R : Type*} [CommRing R] {I : Ideal R} (M : Type*)
    [AddCommGroup M] [Module R M] {n : ℕ} (h : I ^ n = ⊥) : IsAdicComplete I M where
  haus' x hx := by simpa [h, SModEq.zero] using hx n
  prec' {f} hf := by
    refine ⟨f n, fun m ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hf hmn
    · have := hf hnm
      rw [h, Submodule.bot_smul, SModEq.bot] at this
      rw [this]

/-- For local rings `R` and `S` with `S` an `R`-algebra, the map `R → S/𝔪_S` is surjective exactly
when `R → S` is a local homomorphism inducing a bijection `R/𝔪_R → S/𝔪_S`. -/
theorem IsLocalRing.surjective_mk_algebraMap_iff (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing R] [IsLocalRing S] :
    (Function.Surjective fun x : R ↦ Ideal.Quotient.mk (maximalIdeal S) (algebraMap R S x)) ↔
      ∃ _ : IsLocalHom (algebraMap R S),
        Function.Bijective (ResidueField.map (algebraMap R S)) := by
  refine ⟨fun hs ↦ ?_, fun ⟨_, _, hsurj⟩ y ↦ ?_⟩
  · have hker : RingHom.ker ((residue S).comp (algebraMap R S)) = maximalIdeal R :=
      ker_eq_maximalIdeal _ hs
    have hloc : IsLocalHom (algebraMap R S) := ⟨fun a ha ↦ by
      by_contra hna
      have hmem : a ∈ RingHom.ker ((residue S).comp (algebraMap R S)) :=
        hker ▸ (mem_maximalIdeal a).2 hna
      rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff] at hmem
      exact (mem_maximalIdeal _).1 hmem ha⟩
    refine ⟨hloc, (ResidueField.map _).injective, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hs y
    exact ⟨residue R x, hx⟩
  · obtain ⟨z, rfl⟩ := hsurj y
    obtain ⟨x, rfl⟩ := residue_surjective z
    exact ⟨x, rfl⟩

namespace TrivSqZeroExt

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- If `R ⊕ M` is noetherian, then `M` is a finitely generated `R`-module: generators of the
ideal `0 ⊕ M` generate `M` over `R`, since `M` kills it. -/
theorem finite_of_isNoetherianRing [IsNoetherianRing (TrivSqZeroExt R M)] : Module.Finite R M := by
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg _).1 ‹_› (RingHom.ker (fstHom R R M))
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨snd '' (s : Set (TrivSqZeroExt R M)), s.finite_toSet.image _, top_unique fun m _ ↦ ?_⟩
  have key : ∀ x ∈ Ideal.span (s : Set (TrivSqZeroExt R M)),
      x.fst = 0 ∧ x.snd ∈ Submodule.span R (snd '' (s : Set (TrivSqZeroExt R M))) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      refine ⟨?_, Submodule.subset_span ⟨x, hx, rfl⟩⟩
      have : x ∈ RingHom.ker (fstHom R R M) := hs ▸ Submodule.subset_span hx
      simpa [RingHom.mem_ker] using this
    | zero => simp
    | add x y _ _ hx hy => exact ⟨by simp [hx.1, hy.1], by simpa using add_mem hx.2 hy.2⟩
    | smul a x _ hx =>
      refine ⟨by simp [hx.1], ?_⟩
      simpa [hx.1] using Submodule.smul_mem _ a.fst hx.2
  have hm : inr m ∈ Ideal.span (s : Set (TrivSqZeroExt R M)) := by
    rw [hs, RingHom.mem_ker]
    simp
  simpa using (key _ hm).2

variable [IsLocalRing R]

/-- The square-zero extension `R ⊕ M` of a local ring `R` is local. -/
instance isLocalRing : IsLocalRing (TrivSqZeroExt R M) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    simpa only [isUnit_iff_isUnit_fst, fst_sub, fst_one] using
      IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst

/-- The maximal ideal of `R ⊕ M` is `𝔪 ⊕ M`. -/
theorem mem_maximalIdeal_iff {x : TrivSqZeroExt R M} :
    x ∈ maximalIdeal (TrivSqZeroExt R M) ↔ x.fst ∈ maximalIdeal R := by
  simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]

/-- The residue field of `R ⊕ M` is the image of `R`. -/
theorem surjective_mk_maximalIdeal_inl : Function.Surjective fun r : R ↦
    Ideal.Quotient.mk (maximalIdeal (TrivSqZeroExt R M)) (inl r) := fun y ↦ by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x.fst, Ideal.Quotient.eq.2 (mem_maximalIdeal_iff.2 (by simp))⟩

/-- `(𝔪 ⊕ M)^n ⊆ 𝔪^n ⊕ 𝔪^(n-1) M`. -/
theorem fst_mem_and_snd_mem_of_mem_maximalIdeal_pow {n : ℕ} {x : TrivSqZeroExt R M}
    (hx : x ∈ maximalIdeal (TrivSqZeroExt R M) ^ n) :
    x.fst ∈ maximalIdeal R ^ n ∧ x.snd ∈ (maximalIdeal R ^ (n - 1) • ⊤ : Submodule R M) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz ↦ ?_) (fun y z hy hz ↦ ?_)
    · obtain ⟨h1, h2⟩ := ih hy
      have hz' := mem_maximalIdeal_iff.1 hz
      refine ⟨by rw [fst_mul, pow_succ]; exact Ideal.mul_mem_mul h1 hz', ?_⟩
      rw [snd_mul, op_smul_eq_smul, Nat.add_sub_cancel]
      refine add_mem (Submodule.smul_mem_smul h1 Submodule.mem_top) ?_
      have h3 : z.fst • y.snd ∈ (maximalIdeal R ^ (n - 1 + 1) • ⊤ : Submodule R M) := by
        rw [pow_succ', mul_smul]
        exact Submodule.smul_mem_smul hz' h2
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) h3
    · exact ⟨add_mem hy.1 hz.1, add_mem hy.2 hz.2⟩

/-- If `𝔪^n = 0` in `R`, then `(𝔪 ⊕ M)^(n+1) = 0` in `R ⊕ M`. -/
theorem maximalIdeal_pow_succ_eq_bot {n : ℕ} (h : maximalIdeal R ^ n = ⊥) :
    maximalIdeal (TrivSqZeroExt R M) ^ (n + 1) = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  obtain ⟨h1, h2⟩ := fst_mem_and_snd_mem_of_mem_maximalIdeal_pow hx
  rw [Nat.add_sub_cancel, h, Submodule.bot_smul, Submodule.mem_bot] at h2
  have h1' := Ideal.pow_le_pow_right (Nat.le_succ n) h1
  rw [h, Ideal.mem_bot] at h1'
  exact ext h1' h2

end TrivSqZeroExt

/-- A local ring containing a positive integer `n` in its maximal ideal and admitting a ring
homomorphism to an ordered field is not complete for its maximal ideal: by Hensel's lemma the
polynomial `X² + X + n` would have a root, and it has none in an ordered field. -/
theorem IsLocalRing.not_isAdicComplete_of_natCast_mem_maximalIdeal {A K : Type*} [CommRing A]
    [IsLocalRing A] [Field K] [LinearOrder K] [IsStrictOrderedRing K] (φ : A →+* K) {n : ℕ}
    (hn : 0 < n) (h : (n : A) ∈ maximalIdeal A) : ¬ IsAdicComplete (maximalIdeal A) A := by
  intro hc
  obtain ⟨a, ha, -⟩ := HenselianRing.is_henselian (I := maximalIdeal A)
    (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (n : A)) (by monicity!) 0
    (by simpa using h) (by simp)
  have h0 : φ a ^ 2 + φ a + n = 0 := by
    have := congrArg φ ha
    simpa using this
  have hn' : (1 : K) ≤ n := by exact_mod_cast hn
  nlinarith [sq_nonneg (φ a + 1 / 2)]

/-- The ideal `(2)` of `ℤ` is prime. -/
instance Int.isPrime_span_two : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two

/-- The localisation `ℤ_(2)` of `ℤ` at the prime `2` is not complete for its maximal ideal:
`2` lies in the maximal ideal, and `ℤ_(2)` maps to `ℚ`. -/
theorem Int.not_isAdicComplete_localization_span_two :
    ¬ IsAdicComplete (maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))
      (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  have hφ : ∀ y : (Ideal.span {(2 : ℤ)}).primeCompl, IsUnit (Int.castRingHom ℚ y) := fun y ↦ by
    refine IsUnit.mk0 _ ?_
    have : (y : ℤ) ≠ 0 := fun h0 ↦ y.2 (h0 ▸ Submodule.zero_mem _)
    simpa using this
  refine IsLocalRing.not_isAdicComplete_of_natCast_mem_maximalIdeal
    (IsLocalization.lift hφ) (n := 2) two_pos ?_
  have := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Localization.AtPrime (Ideal.span {(2 : ℤ)})) (Ideal.span {(2 : ℤ)}) 2).2
    (Ideal.mem_span_singleton_self 2)
  simpa using this

namespace PowerSeries

/-- The power series ring `R⟦X⟧` is Hausdorff and complete for the ideal `(X)`: the limit of a
Cauchy sequence `f` has the `i`-th coefficient of `f (i + 1)` as its `i`-th coefficient. -/
theorem isAdicComplete_span_X (R : Type*) [CommRing R] :
    IsAdicComplete (Ideal.span {(X : R⟦X⟧)}) R⟦X⟧ where
  haus' f hf := by
    ext n
    have := hf (n + 1)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, X_pow_dvd_iff] at this
    simpa using this n (Nat.lt_succ_self n)
  prec' {f} hf := by
    refine ⟨mk fun i ↦ coeff i (f (i + 1)), fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro m hm
    have := hf (show m + 1 ≤ n from hm)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, X_pow_dvd_iff] at this
    have := this m (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero] at this
    rw [map_sub, coeff_mk, sub_eq_zero, this]

/-- The power series ring over a field is Hausdorff and complete for its maximal ideal `(X)`. -/
theorem isAdicComplete_maximalIdeal (k : Type*) [Field k] :
    IsAdicComplete (maximalIdeal k⟦X⟧) k⟦X⟧ :=
  maximalIdeal_eq_span_X (k := k) ▸ isAdicComplete_span_X k

/-- The residue field of the power series ring `k⟦X⟧` over a field is the image of `k`. -/
theorem surjective_mk_maximalIdeal_algebraMap (k : Type*) [Field k] : Function.Surjective
    fun c : k ↦ Ideal.Quotient.mk (maximalIdeal k⟦X⟧) (algebraMap k k⟦X⟧ c) := fun y ↦ by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨constantCoeff f, Ideal.Quotient.eq.2 ?_⟩
  rw [maximalIdeal_eq_span_X, Ideal.mem_span_singleton, X_dvd_iff]
  simp

/-- The power series ring over a nonzero ring is not a finitely generated module: the powers of
`X` are linearly independent. -/
theorem not_finite (R : Type*) [CommRing R] [Nontrivial R] : ¬ Module.Finite R R⟦X⟧ := fun _ ↦ by
  have hli : LinearIndependent R fun n : ℕ ↦ (X : R⟦X⟧) ^ n :=
    linearIndependent_iff'.2 fun s g hg i hi ↦ by
      have := congrArg (coeff i) hg
      simpa [coeff_X_pow, Finset.sum_ite_eq, hi] using this
  exact absurd hli.finite (not_finite_iff_infinite.2 inferInstance)

end PowerSeries
