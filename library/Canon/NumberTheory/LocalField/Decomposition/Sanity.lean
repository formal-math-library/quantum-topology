import Canon.NumberTheory.LocalField.Decomposition
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Topology.Algebra.Ring.Basic

open Polynomial Filter Topology

/-- In the `p`-adic topology on `ℚ` (that of `WithAbs (Rat.AbsoluteValue.padic p)`), the powers
`p^n` tend to `0`.
Catalogue: nt-def-p-adic-topology. -/
theorem Rat.tendsto_pow_padicTopology (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => WithAbs.toAbs (Rat.AbsoluteValue.padic p) ((p : ℚ) ^ n)) atTop (𝓝 0) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [WithAbs.norm_toAbs_eq, map_pow, Rat.AbsoluteValue.padic_eq_padicNorm,
    padicNorm.padicNorm_p hp, Rat.cast_inv, Rat.cast_natCast]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by positivity))
    (inv_lt_one_of_one_lt₀ hp')

/-- The transported absolute value `σ(w)` takes at `σ(x)` the value `w` takes at `x`.
Catalogue: nt-con-galois-action-on-absolute-values-primes-of-l-above-v. -/
theorem AbsoluteValue.smul_apply_smul {G R S : Type*} [Group G] [Semiring R]
    [MulSemiringAction G R] [Semiring S] [PartialOrder S] (g : G) (w : AbsoluteValue R S) (x : R) :
    (g • w) (g • x) = w x := by
  rw [AbsoluteValue.smul_apply, inv_smul_smul]

/-- For `σ ∈ Gal(L/K)` the absolute value `σ(w)` lies over the same absolute value of `K` as `w`:
the action preserves the set of absolute values of `L` above a fixed `v`.
Catalogue: nt-con-galois-action-on-absolute-values-primes-of-l-above-v. -/
theorem AbsoluteValue.comp_algebraMap_smul {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (w : AbsoluteValue L ℝ) :
    (σ • w).comp (algebraMap K L).injective = w.comp (algebraMap K L).injective := by
  ext x
  change w (σ⁻¹ • algebraMap K L x) = w (algebraMap K L x)
  rw [AlgEquiv.smul_def, AlgEquiv.commutes]

/-- In the trivial extension `S = R` every nonzero prime is totally ramified (`e = n = 1`).
Catalogue: nt-def-totally-ramified. -/
theorem Ideal.isTotallyRamifiedIn_self {R : Type*} [CommRing R] [Nontrivial R] (p : Ideal R)
    [hp : p.IsPrime] (h0 : p ≠ ⊥) : p.IsTotallyRamifiedIn R := by
  refine ⟨h0, p, hp, ⟨?_⟩, ?_⟩
  · rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  · rw [Algebra.algebraMap_self, Ideal.map_id, Module.finrank_self, pow_one]

/-- The zero ideal is not totally ramified, even in the trivial extension.
Catalogue: nt-def-totally-ramified. -/
theorem Ideal.not_isTotallyRamifiedIn_bot : ¬ (⊥ : Ideal ℤ).IsTotallyRamifiedIn ℤ :=
  fun h => h.1 rfl

/-- `ℤ[i] ≅ ℤ²` as a `ℤ`-module, `a + bi ↦ (a, b)`. -/
def GaussianInt.equivProd : GaussianInt ≃ₗ[ℤ] ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun q := ⟨q.1, q.2⟩
  map_add' _ _ := rfl
  map_smul' n z := by
    simp only [zsmul_eq_mul, Zsqrtd.re_smul, Zsqrtd.im_smul, RingHom.id_apply, Prod.smul_mk,
      smul_eq_mul]
  left_inv _ := rfl
  right_inv _ := rfl

/-- `[ℚ(i) : ℚ] = 2`: `ℤ[i]` has rank `2` over `ℤ`. -/
theorem GaussianInt.finrank_eq_two : Module.finrank ℤ GaussianInt = 2 := by
  rw [GaussianInt.equivProd.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- `3` is inert in `ℤ[i]` (`3 ≡ 3 mod 4`), so it is not totally ramified: `3ℤ[i]` is prime, not
the square of a prime.
Catalogue: nt-def-totally-ramified. -/
theorem Ideal.not_isTotallyRamifiedIn_three_gaussianInt :
    ¬ (Ideal.span {(3 : ℤ)}).IsTotallyRamifiedIn GaussianInt := by
  rintro ⟨-, P, hP, -, hmap⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : Prime (3 : GaussianInt) := by
    simpa only [Nat.cast_ofNat] using
      GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by norm_num)
  rw [Ideal.map_span, Set.image_singleton, map_ofNat, GaussianInt.finrank_eq_two] at hmap
  have hQ : (Ideal.span {(3 : GaussianInt)}).IsPrime :=
    (Ideal.span_singleton_prime h3.ne_zero).2 h3
  have hle : P ≤ Ideal.span {(3 : GaussianInt)} := by
    have := hQ.mul_le.1 (le_of_eq (by rw [hmap, sq]) : P * P ≤ _)
    exact this.elim id id
  have hge : Ideal.span {(3 : GaussianInt)} ≤ P := hmap ▸ Ideal.pow_le_self two_ne_zero
  have hPeq : P = Ideal.span {(3 : GaussianInt)} := le_antisymm hle hge
  rw [hPeq, Ideal.span_singleton_pow] at hmap
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hmap ▸ Ideal.mem_span_singleton_self _ :
    (3 : GaussianInt) ∈ Ideal.span {(3 : GaussianInt) ^ 2})
  have hc' : (3 : GaussianInt) * 1 = 3 * (3 * c) := by linear_combination hc
  exact h3.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ h3.ne_zero hc').symm)

/-- `2` is totally ramified in `ℤ[i]`: `2 = -i (1 + i)^2`, so `2ℤ[i] = (1 + i)^2` with `(1 + i)`
prime and `[ℚ(i) : ℚ] = 2`.
Catalogue: nt-def-totally-ramified. -/
theorem Ideal.two_isTotallyRamifiedIn_gaussianInt :
    (Ideal.span {(2 : ℤ)}).IsTotallyRamifiedIn GaussianInt := by
  set π : GaussianInt := ⟨1, 1⟩
  have hnorm : π.norm = 2 := by decide
  have hirr : Irreducible π := by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := (Zsqrtd.norm_eq_one_iff' (by norm_num) π).2 hu
      rw [hnorm] at this; exact absurd this (by norm_num)
    · have h2 : a.norm * b.norm = 2 := by rw [← Zsqrtd.norm_mul, ← hab, hnorm]
      have ha := GaussianInt.norm_nonneg a
      have hb := GaussianInt.norm_nonneg b
      have : a.norm = 1 ∨ b.norm = 1 := by
        have h2' : (a.norm.natAbs) * (b.norm.natAbs) = 2 := by
          rw [← Int.natAbs_mul, h2]; rfl
        rcases (Nat.prime_two.eq_one_or_self_of_dvd _ ⟨_, h2'.symm⟩) with h | h
        · left; omega
        · right; rw [h] at h2'; omega
      rcases this with h | h
      · exact Or.inl ((Zsqrtd.norm_eq_one_iff' (by norm_num) a).1 h)
      · exact Or.inr ((Zsqrtd.norm_eq_one_iff' (by norm_num) b).1 h)
  have hprime : Prime π := hirr.prime
  have hP : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have hsq : (2 : GaussianInt) = π ^ 2 * (-⟨0, 1⟩ : GaussianInt) := by decide
  have hunit : IsUnit (-⟨0, 1⟩ : GaussianInt) :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num) _).1 (by decide)
  have hmap : (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ GaussianInt) = Ideal.span {π} ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.span_singleton_pow, hsq]
    exact Ideal.span_singleton_mul_right_unit hunit _
  refine ⟨by simp, Ideal.span {π}, hP, ⟨?_⟩, by rw [hmap, GaussianInt.finrank_eq_two]⟩
  have h2p : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  have hmax : (Ideal.span {(2 : ℤ)}).IsMaximal := IsPrime.to_maximal_ideal (by simp)
  show _ = Ideal.comap (algebraMap ℤ GaussianInt) _
  refine hmax.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.comap _)) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_ofNat, hsq]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) 2 two_pos)

/-- For a unit `g` (here `g = 1`, no irreducible factor) the ideal `(𝔭, h(α))` is the whole ring.
Catalogue: nt-con-computing-decomposition-and-inertia-groups-via-hensel-s-lemm. -/
theorem Ideal.ofFactorMod_one {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R)
    (α : S) : p.ofFactorMod α 1 = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← map_one (aeval (R := R) α)]
  refine Ideal.mem_map_of_mem _ ?_
  rw [RingHom.mem_ker, RingHom.comp_apply, map_one, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- For `S = ℤ[X]`, `α = X`, `p = 3` and `g = X̄ ∈ 𝔽₃[X]`, the ideal `(3, X)`: it contains `3` and
`X` and is proper.
Catalogue: nt-con-computing-decomposition-and-inertia-groups-via-hensel-s-lemm. -/
theorem Ideal.ofFactorMod_three_X :
    (3 : ℤ[X]) ∈ (Ideal.span {(3 : ℤ)}).ofFactorMod (X : ℤ[X]) X ∧
      (X : ℤ[X]) ∈ (Ideal.span {(3 : ℤ)}).ofFactorMod (X : ℤ[X]) X ∧
      (1 : ℤ[X]) ∉ (Ideal.span {(3 : ℤ)}).ofFactorMod (X : ℤ[X]) X := by
  set I : Ideal ℤ := Ideal.span {(3 : ℤ)}
  set K := RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(X : (ℤ ⧸ I)[X])})).comp
    (mapRingHom (Ideal.Quotient.mk I)))
  have hmem : ∀ f : ℤ[X], f ∈ I.ofFactorMod (X : ℤ[X]) X ↔ f ∈ K := by
    intro f
    have hK : I.ofFactorMod (X : ℤ[X]) X = K := by
      refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun h hh => ?_) fun h hh => ?_
      · rw [Ideal.mem_comap, aeval_X_left_apply]; exact hh
      · have := Ideal.mem_map_of_mem (aeval (X : ℤ[X])) hh
        rw [aeval_X_left_apply] at this
        exact this
    rw [hK]
  have hker : ∀ f : ℤ[X], f ∈ K ↔ ((f.map (Ideal.Quotient.mk I)).coeff 0 = 0) := by
    intro f
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, coe_mapRingHom, X_dvd_iff]
  have h3 : Ideal.Quotient.mk I 3 = 0 := Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mem_span_singleton_self _)
  refine ⟨(hmem _).2 ((hker _).2 ?_), (hmem _).2 ((hker _).2 ?_), fun h => ?_⟩
  · rw [show (3 : ℤ[X]) = C 3 from rfl, map_C, coeff_C_zero, h3]
  · rw [map_X, coeff_X_zero]
  · rw [hmem, hker, Polynomial.map_one, coeff_one_zero, ← map_one (Ideal.Quotient.mk I),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    norm_num at h
