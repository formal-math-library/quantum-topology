import Canon.NumberTheory.ClassFieldTheory.SplitPrime
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open NumberField ValuativeRel Polynomial

namespace AlgebraicGeometry

open CategoryTheory

/-- The underlying scheme of `μ_n` over `Spec R` is affine with coordinate ring the group algebra
`R[ℤ/nℤ] = R[X]/(X^n - 1)` (fails if the group `ℤ/nℤ` is replaced, e.g. by `ℤ`, which gives
`𝔾_m`). -/
theorem rootsOfUnityScheme_left (R : CommRingCat) (n : ℕ) : (rootsOfUnityScheme R n).X.left =
    Spec (CommRingCat.of (MonoidAlgebra R (Multiplicative (ZMod n)))) := rfl

/-- `μ_n` over `Spec R` is affine. -/
theorem isAffine_rootsOfUnityScheme (R : CommRingCat) (n : ℕ) :
    IsAffine (rootsOfUnityScheme R n).X.left := by
  rw [rootsOfUnityScheme_left]
  infer_instance

/-- Over a nonzero ring `R`, `μ_n → Spec R` is an isomorphism (`μ_n` is the trivial group scheme)
exactly when `n = 1`: `R[ℤ/nℤ]` is `R` iff `ℤ/nℤ` is trivial (fails if `ℤ/nℤ` is replaced by `ℤ`,
i.e. `𝔾_m`, or by `ℤ/1ℤ` for every `n`). -/
theorem isIso_rootsOfUnityScheme_hom_iff (R : CommRingCat) [Nontrivial R] (n : ℕ) :
    IsIso (rootsOfUnityScheme R n).X.hom ↔ n = 1 := by
  rw [show IsIso (rootsOfUnityScheme R n).X.hom ↔ IsIso (Spec.map (CommRingCat.ofHom
      (algebraMap R (MonoidAlgebra R (Multiplicative (ZMod n)))))) from Iff.rfl,
    isIso_SpecMap_iff, CommRingCat.hom_ofHom, MonoidAlgebra.coe_algebraMap,
    Algebra.algebraMap_self, RingHom.coe_id, Function.comp_id]
  constructor
  · intro hb
    by_contra hn
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
    obtain ⟨a, ha⟩ := exists_ne (1 : Multiplicative (ZMod n))
    obtain ⟨r, hr⟩ := hb.2 (MonoidAlgebra.single a 1)
    have h := congrArg (fun x => x.coeff a) hr
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne ha] at h
    exact zero_ne_one h
  · rintro rfl
    refine ⟨MonoidAlgebra.single_right_injective, fun f => ⟨f.coeff 1, ?_⟩⟩
    rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_single]
    exact Finsupp.ext fun a => by rw [Subsingleton.elim a 1, Finsupp.single_eq_same]

/-- `μ_2` over `𝔽_2` is not reduced: in `𝔽_2[ℤ/2ℤ] = 𝔽_2[X]/(X^2 - 1)` the element `X - 1` is
nonzero with `(X - 1)^2 = X^2 - 1 = 0`. This separates `μ_n` from the constant group scheme
`(ℤ/nℤ)_R = Spec R^(ℤ/nℤ)`, which is reduced over a field (fails if the group algebra `R[ℤ/nℤ]`
is replaced by the function algebra `R^(ℤ/nℤ)`, or `ℤ/nℤ` by `ℤ`). -/
theorem not_isReduced_rootsOfUnityScheme_zmod_two :
    ¬ AlgebraicGeometry.IsReduced (rootsOfUnityScheme (CommRingCat.of (ZMod 2)) 2).X.left := by
  rw [rootsOfUnityScheme_left, affine_isReduced_iff]
  intro h
  set g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg : g ≠ 1 := by decide
  have hsq : (MonoidAlgebra.single g (1 : ZMod 2) - 1) ^ 2 = 0 := by
    rw [sq, sub_mul, mul_sub, mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      mul_one, show g * g = 1 from by decide, ← MonoidAlgebra.one_def]
    have h2 : (2 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) = 0 := by
      have h := map_ofNat (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2)
        (Multiplicative (ZMod 2)))) 2
      rwa [show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero, eq_comm] at h
    linear_combination (1 - MonoidAlgebra.single g (1 : ZMod 2)) * h2
  have h0 := congrArg (fun x => x.coeff g) (_root_.IsReduced.eq_zero _ ⟨2, hsq⟩)
  simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
    Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, ne_eq, hg, not_false_eq_true,
    Finsupp.single_eq_of_ne, sub_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply, one_ne_zero] at h0

end AlgebraicGeometry

/-- `Ẑ` is torsion-free: `k x = 0` with `k ≠ 0` forces `x = 0` (fails for the full product
`∏ ℤ/nℤ`, where `(1 at n = 2, 0 elsewhere)` is `2`-torsion). -/
theorem profiniteIntegers_eq_zero_of_natCast_mul_eq_zero (k : ℕ) (x : profiniteIntegers)
    (hk : k ≠ 0) (h : (k : profiniteIntegers) * x = 0) : x = 0 := by
  obtain ⟨x, hx⟩ := x
  refine Subtype.ext (funext fun d => ?_)
  show x d = 0
  obtain ⟨N, hN⟩ : ∃ N : ℕ+, (N : ℕ) = k * d := ⟨⟨k, Nat.pos_of_ne_zero hk⟩ * d, rfl⟩
  have hdvd : (d : ℕ) ∣ N := hN ▸ dvd_mul_left _ _
  have h0 : (k : ZMod N) * x N = 0 :=
    congrArg (fun y : profiniteIntegers => (y : ∀ n : ℕ+, ZMod n) N) h
  rw [← hx d N hdvd, ← ZMod.natCast_zmod_val (x N), ZMod.castHom_apply, ZMod.cast_natCast hdvd,
    ZMod.natCast_eq_zero_iff]
  rw [← ZMod.natCast_zmod_val (x N), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hk) ((dvd_of_eq hN.symm).trans h0)

/-- `Ẑ` is compact (fails if the index `n = 0`, `ℤ/0ℤ = ℤ` discrete, is allowed). -/
theorem compactSpace_profiniteIntegers : CompactSpace profiniteIntegers := by
  have hc : IsClosed (profiniteIntegers : Set (∀ n : ℕ+, ZMod n)) := by
    have : (profiniteIntegers : Set (∀ n : ℕ+, ZMod n)) =
        ⋂ (d : ℕ+) (n : ℕ+) (h : (d : ℕ) ∣ n), {x | ZMod.castHom h (ZMod d) (x n) = x d} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact Iff.rfl
    rw [this]
    exact isClosed_iInter fun d => isClosed_iInter fun n => isClosed_iInter fun h =>
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply d)
  exact isCompact_iff_compactSpace.mp hc.isCompact

namespace profiniteIntegers

section Padic

variable (p : ℕ) [hp : Fact p.Prime]

/-- The index `p ^ k` as a positive natural number. -/
def primePow (k : ℕ) : ℕ+ := ⟨p ^ k, pow_pos hp.out.pos k⟩

/-- The projection `Ẑ → ℤ/p^kℤ`. -/
def toZModPrimePow (k : ℕ) : profiniteIntegers →+* ZMod (p ^ k) :=
  (Pi.evalRingHom (fun n : ℕ+ => ZMod n) (primePow p k)).comp profiniteIntegers.subtype

/-- The projections `Ẑ → ℤ/p^kℤ` are compatible with the reductions. -/
theorem toZModPrimePow_compat (k₁ k₂ : ℕ) (h : k₁ ≤ k₂) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k₁))).comp (toZModPrimePow p k₂) =
      toZModPrimePow p k₁ := by
  ext x
  exact x.2 (primePow p k₁) (primePow p k₂) (pow_dvd_pow p h)

/-- The projection `Ẑ → ℤ_p = lim_k ℤ/p^kℤ`. -/
def toPadicInt : profiniteIntegers →+* ℤ_[p] :=
  PadicInt.lift (toZModPrimePow_compat p)

/-- `Ẑ → ℤ_p` is compatible with the projections to `ℤ/p^kℤ` (fails for the full product
`∏ ℤ/nℤ`, which has no such ring homomorphism: the definition of `toPadicInt` needs the
compatibility of the coordinates at `p^k₁ ∣ p^k₂`). -/
theorem toZModPow_toPadicInt (k : ℕ) (x : profiniteIntegers) :
    PadicInt.toZModPow k (toPadicInt p x) = (x : ∀ n : ℕ+, ZMod n) (primePow p k) :=
  RingHom.congr_fun (PadicInt.lift_spec (toZModPrimePow_compat p) k) x

/-- `Ẑ → ℤ_p` is continuous for the profinite topology of `Ẑ` and the `p`-adic topology. -/
theorem continuous_toPadicInt : Continuous (toPadicInt p) := by
  rw [Metric.continuous_iff']
  intro x ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  have hc : Continuous fun y : profiniteIntegers => (y : ∀ n : ℕ+, ZMod n) (primePow p k) :=
    (continuous_apply _).comp continuous_subtype_val
  have ho := hc.isOpen_preimage {(x : ∀ n : ℕ+, ZMod n) (primePow p k)} (isOpen_discrete _)
  filter_upwards [ho.mem_nhds (Set.mem_singleton _)] with y hy
  refine lt_of_le_of_lt ?_ hk
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, toZModPow_toPadicInt, toZModPow_toPadicInt]
  exact sub_eq_zero_of_eq hy

end Padic

/-- The primes of `Nat.Primes` are prime, as a `Fact` for `ℤ_[p]`. -/
theorem fact_prime_primes (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

attribute [local instance] fact_prime_primes

/-- The map `Ẑ → ∏_p ℤ_p` is injective: an element of `Ẑ` is determined by its coordinates at
prime powers, by the Chinese remainder theorem (fails for the full product `∏ ℤ/nℤ`, whose
coordinate at `6` is independent of those at `2` and `3`). -/
theorem injective_pi_toPadicInt :
    Function.Injective (RingHom.pi fun p : Nat.Primes => toPadicInt (p : ℕ)) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  refine Subtype.ext (funext fun n => ?_)
  show (z : ∀ n : ℕ+, ZMod n) n = 0
  rw [← ZMod.natCast_zmod_val ((z : ∀ n : ℕ+, ZMod n) n), ZMod.natCast_eq_zero_iff]
  by_cases hv : ((z : ∀ n : ℕ+, ZMod n) n).val = 0
  · rw [hv]
    exact dvd_zero _
  refine (Nat.factorization_prime_le_iff_dvd n.ne_zero hv).1 fun q hq => ?_
  have : Fact q.Prime := ⟨hq⟩
  set k := (n : ℕ).factorization q
  have hdvd : (primePow q k : ℕ) ∣ n := Nat.ordProj_dvd n q
  have h0 : (z : ∀ n : ℕ+, ZMod n) (primePow q k) = 0 := by
    rw [← toZModPow_toPadicInt, show toPadicInt q z = 0 from congrFun hz ⟨q, hq⟩, map_zero]
    rfl
  rw [← z.2 _ _ hdvd, ← ZMod.natCast_zmod_val ((z : ∀ n : ℕ+, ZMod n) n), ZMod.castHom_apply,
    ZMod.cast_natCast hdvd, ZMod.natCast_eq_zero_iff] at h0
  exact (hq.pow_dvd_iff_le_factorization hv).1 h0

end profiniteIntegers

/-- `lim_n μ_n(ℤ)` is trivial: `ζ_n = ζ_{2n}^2` and every unit of `ℤ` squares to `1` (fails if
the compatibility `ζ_{nm}^m = ζ_n` is dropped). -/
theorem rootsOfUnityLimit_int_eq_bot : rootsOfUnityLimit ℤ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨-, h2⟩ := hx
  rw [Subgroup.mem_bot]
  funext n
  have h : x (n * 2) ^ 2 = x n := h2 n 2
  rw [Int.units_sq] at h
  exact h.symm

/-- `lim_n μ_n(ℂ)` is non-trivial: `(exp(2πi/n))_n` is a compatible system (fails if the
transition maps `ζ ↦ ζ^m` are replaced by the identity). -/
theorem exists_ne_one_mem_rootsOfUnityLimit_complex : ∃ x ∈ rootsOfUnityLimit ℂ, x ≠ 1 := by
  refine ⟨fun n => Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / ((n : ℕ) : ℂ)))
    (Complex.exp_ne_zero _), ⟨fun n => ?_, fun n m => ?_⟩, ?_⟩
  · rw [mem_rootsOfUnity]
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    exact (Complex.isPrimitiveRoot_exp n n.ne_zero).pow_eq_one
  · ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hm : ((m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.ne_zero
    rw [PNat.mul_coe, Nat.cast_mul]
    field_simp
  · intro h
    have := congrArg (fun x : ℕ+ → ℂˣ => ((x 2 : ℂˣ) : ℂ)) h
    simp only [Units.val_mk0, Pi.one_apply, Units.val_one] at this
    exact (Complex.isPrimitiveRoot_exp 2 two_ne_zero).ne_one one_lt_two
      (by simpa only [Nat.cast_ofNat, PNat.val_ofNat] using this)

/-- Degenerate case `F = F⁺`: every prime splits completely, `Spl_{F/F} = {primes}` (fails if the
count `[F : F⁺]` is replaced by the source's `2`, or primality is dropped). -/
theorem splitPrimes_self (F : Type*) [Field F] [NumberField F] :
    splitPrimes F F = {q | q.Prime} := by
  ext q
  refine ⟨fun h => h.1, fun h => ⟨h, fun v _ => ?_⟩⟩
  trans ({v.asIdeal} : Set (Ideal (𝓞 F))).ncard
  · congr 1
    ext P
    simp only [Ideal.primesOver, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hP⟩
      exact (hP.over.trans (Ideal.ext fun _ => Iff.rfl)).symm
    · rintro rfl
      exact ⟨v.isPrime, ⟨Ideal.ext fun _ => Iff.rfl⟩⟩
  rw [Set.ncard_singleton]
  exact (Module.finrank_self (𝓞 F)).symm

/-- A prime `v` of `F⁺` over `q ∈ Spl_{F/F⁺}` is unramified in `F`: by `Σ e f = [F : F⁺]` and
`#{P | v} = [F : F⁺]`, every `e(P | v) = 1`. The argument uses that `v` splits completely and
does not go through under a weaker splitting hypothesis. -/
theorem ramificationIdx_eq_one_of_mem_splitPrimes {Fp F : Type*} [Field Fp] [NumberField Fp]
    [Field F] [NumberField F] [Algebra Fp F] {q : ℕ} (hq : q ∈ splitPrimes Fp F)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 Fp)) (hv : (q : 𝓞 Fp) ∈ v.asIdeal)
    (P : v.asIdeal.primesOver (𝓞 F)) : P.1.ramificationIdx (𝓞 Fp) = 1 := by
  classical
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 F)
  rw [← hq.2 v hv, Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones] at hsum
  have hle : ∀ P ∈ (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 F))),
      1 ≤ P.1.ramificationIdx (𝓞 Fp) * P.1.inertiaDeg (𝓞 Fp) := fun P _ =>
    Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Ideal.ramificationIdx_pos _ _).ne' (Ideal.inertiaDeg_pos _ _).ne')
  exact Nat.eq_one_of_mul_eq_one_right
    ((Finset.sum_eq_sum_iff_of_le hle).1 hsum.symm P (Finset.mem_univ _)).symm

/-- The eigenvalues of a diagonal `2 × 2` matrix. -/
theorem roots_charpoly_diagonal_fin_two {k : Type*} [Field k] (d : Fin 2 → k) :
    (Matrix.diagonal d).charpoly.roots = {d 0} + {d 1} := by
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_two,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]

/-- The eigenvalue of the `1 × 1` identity matrix. -/
theorem roots_charpoly_one_fin_one {k : Type*} [Field k] :
    (1 : Matrix (Fin 1) (Fin 1) k).charpoly.roots = {1} := by
  rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal, Fin.prod_univ_one, roots_X_sub_C]

/-- `diag(1, -1)` over `ℂ` is decomposed generic for `q = 2`: the ratios are `-1 ∉ {1, 2}`. -/
theorem isDecomposedGeneric_diagonal_one_neg_one :
    Matrix.IsDecomposedGeneric 2 (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.IsDecomposedGeneric, roots_charpoly_diagonal_fin_two]
  refine ⟨by norm_num [Multiset.singleton_add], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Multiset.mem_add, Multiset.mem_singleton]
  rintro x (rfl | rfl) y (rfl | rfl) h <;> first | exact absurd rfl h | norm_num

/-- `diag(1, 2)` over `ℂ` is not decomposed generic for `q = 2`: the ratio `2 / 1` is `q` (fails
if the condition `λ_a / λ_b ≠ q` is dropped). -/
theorem not_isDecomposedGeneric_diagonal_one_two :
    ¬ Matrix.IsDecomposedGeneric 2 (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.IsDecomposedGeneric, roots_charpoly_diagonal_fin_two]
  rintro ⟨-, h⟩
  refine h 2 ?_ 1 ?_ (by norm_num) (by norm_num) <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Multiset.singleton_add, Multiset.mem_cons, Multiset.mem_singleton, OfNat.ofNat_ne_one,
      OfNat.one_ne_ofNat, or_true, or_false]

/-- The `2 × 2` identity matrix is not decomposed generic for any `q`: its eigenvalue `1` is
repeated (fails if distinctness of the eigenvalues is dropped). -/
theorem not_isDecomposedGeneric_one_fin_two {k : Type*} [Field k] [IsAlgClosed k] (q : ℕ) :
    ¬ Matrix.IsDecomposedGeneric q (1 : Matrix (Fin 2) (Fin 2) k) := by
  rw [Matrix.IsDecomposedGeneric, ← Matrix.diagonal_one, roots_charpoly_diagonal_fin_two]
  rintro ⟨h, -⟩
  simp only [Multiset.singleton_add, Multiset.nodup_cons, Multiset.mem_singleton,
    not_true_eq_false, Multiset.nodup_singleton, and_true] at h

section Galois

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  (k : Type*) [Field k] [IsAlgClosed k]

/-- Degenerate case: the trivial character of `Gal(L̄/L)` is decomposed generic (one eigenvalue,
no pair to compare). -/
theorem isDecomposedGeneric_one_fin_one :
    IsNonarchimedeanLocalField.IsDecomposedGeneric L
      (1 : Gal(AlgebraicClosure L/L) →* Matrix.GeneralLinearGroup (Fin 1) k) := by
  refine ⟨by simp only [MonoidHom.ker_one, Subgroup.coe_top, isOpen_univ], fun Q _ =>
    ⟨by simp only [MonoidHom.ker_one, le_top], fun σ _ => ?_⟩⟩
  rw [MonoidHom.one_apply, Units.val_one, Matrix.IsDecomposedGeneric, roots_charpoly_one_fin_one]
  exact ⟨Multiset.nodup_singleton 1, fun x hx y hy hxy =>
    absurd ((Multiset.mem_singleton.1 hx).trans (Multiset.mem_singleton.1 hy).symm) hxy⟩

/-- If an arithmetic Frobenius exists, the trivial `2`-dimensional representation is not
decomposed generic (its Frobenius eigenvalue `1` is repeated). -/
theorem not_isDecomposedGeneric_one_fin_two_of_isArithFrobAt
    (Q : Ideal (integralClosure 𝒪[L] (AlgebraicClosure L))) (hQ : Q.IsMaximal)
    (σ : Gal(AlgebraicClosure L/L)) (H : IsArithFrobAt 𝒪[L] σ Q) :
    ¬ IsNonarchimedeanLocalField.IsDecomposedGeneric L
      (1 : Gal(AlgebraicClosure L/L) →* Matrix.GeneralLinearGroup (Fin 2) k) := by
  rintro ⟨-, h⟩
  have := ((h Q hQ).2 σ H)
  rw [MonoidHom.one_apply, Units.val_one] at this
  exact not_isDecomposedGeneric_one_fin_two _ this

variable {L k}

/-- A decomposed generic representation takes the same value on any two arithmetic Frobenius
elements at `Q`, so `ρ(Frob)` is well defined (fails if unramifiedness is dropped). -/
theorem IsNonarchimedeanLocalField.IsDecomposedGeneric.map_eq_of_isArithFrobAt {n : Type*}
    [Fintype n] [DecidableEq n]
    {ρ : Gal(AlgebraicClosure L/L) →* Matrix.GeneralLinearGroup n k}
    (h : IsNonarchimedeanLocalField.IsDecomposedGeneric L ρ)
    (Q : Ideal (integralClosure 𝒪[L] (AlgebraicClosure L))) (hQ : Q.IsMaximal)
    {σ σ' : Gal(AlgebraicClosure L/L)} (H : IsArithFrobAt 𝒪[L] σ Q)
    (H' : IsArithFrobAt 𝒪[L] σ' Q) : ρ σ = ρ σ' := by
  have := (h.2 Q hQ).1 (H.mul_inv_mem_inertia H')
  rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this

end Galois

end
