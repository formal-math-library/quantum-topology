import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# A trivial connection extends uniquely

Over the polynomial ring `R = k[X_i]` of a field of characteristic zero with fraction field `K`,
a finitely generated submodule of `K^ι` that is stable under the partial derivatives and spans
over `K` is `R^ι`. So a flat bundle on affine space which is trivial off a divisor, as the
cohomology of the fusion family over the pairs of points is, is trivial, its horizontal vectors
are the constant ones, and they map isomorphically to every fibre.

The partial derivatives of `K` are any derivations restricting to those of `R`; they exist.

* `exists_derivation_algebraMap`: they exist.
* `exists_algebraMap_eq_of_forall_derivative`: a fraction whose repeated derivatives have
  bounded denominators is a polynomial.
* `exists_C_eq_of_forall_derivation_eq_zero`: horizontal fractions are constants.
* `mem_iff_of_derivation_stable`: the lattice is the standard one.
-/

open MvPolynomial

namespace SatakeCategory

variable {k : Type*} [Field k] [CharZero k] {σ : Type*}

/-- A polynomial that is not a constant has a non-zero partial derivative of smaller degree. -/
theorem exists_pderiv_ne_zero {p : MvPolynomial σ k} (hp : p.totalDegree ≠ 0) :
    ∃ i, pderiv i p ≠ 0 ∧ (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨m, hm, hm0⟩ : ∃ m ∈ p.support, m ≠ 0 := by
    by_contra! h
    exact hp ((totalDegree_eq_zero_iff σ p).2 fun m hm i => by rw [h m hm]; rfl)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0
  have hsplit : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (by simpa using hi)))
  have hne : pderiv i p ≠ 0 := by
    intro h
    have := congrArg (coeff (m - Finsupp.single i 1)) h
    rw [coeff_pderiv, hsplit, coeff_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact (mem_support_iff.1 hm) h
    · exact Nat.cast_add_one_ne_zero _ h
  refine ⟨i, hne, (Finset.sup_lt_iff (Nat.pos_of_ne_zero hp)).2 fun n hn => ?_⟩
  have hn' : n + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hn ⊢
    rw [coeff_pderiv] at hn
    exact left_ne_zero_of_mul hn
  have := le_totalDegree hn'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at this
  exact Nat.lt_of_succ_le this

variable {K : Type*} [Field K] [Algebra (MvPolynomial σ k) K]
  [IsFractionRing (MvPolynomial σ k) K]

omit [CharZero k] in
/-- The partial derivatives extend to derivations of the fraction field. -/
theorem exists_derivation_algebraMap [Algebra k K] [IsScalarTower k (MvPolynomial σ k) K]
    (i : σ) : ∃ d : Derivation k K K,
      ∀ p, d (algebraMap (MvPolynomial σ k) K p) = algebraMap _ K (pderiv i p) := by
  let D' : Derivation k (MvPolynomial σ k) K :=
    (Algebra.linearMap (MvPolynomial σ k) K).compDer (pderiv i)
  let f := KaehlerDifferential.map k k (MvPolynomial σ k) K
  let S := nonZeroDivisors (MvPolynomial σ k)
  have : IsLocalizedModule S f := KaehlerDifferential.isLocalizedModule_map k (MvPolynomial σ k) K S
  have hu : ∀ s : S, IsUnit (algebraMap (MvPolynomial σ k) (Module.End (MvPolynomial σ k) K) s) :=
    fun s => (IsLocalizedModule.map_units (Algebra.linearMap (MvPolynomial σ k) K) s)
  let g := IsLocalizedModule.lift S f D'.liftKaehlerDifferential hu
  refine ⟨(g.extendScalarsOfIsLocalization S K).compDer (KaehlerDifferential.D k K), fun p => ?_⟩
  have h := IsLocalizedModule.lift_apply S f D'.liftKaehlerDifferential hu
    (KaehlerDifferential.D k (MvPolynomial σ k) p)
  rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D] at h
  exact h

variable {L : Type*} [CommSemiring L] [Algebra L K] (d : σ → Derivation L K K)
  (hd : ∀ i p, d i (algebraMap (MvPolynomial σ k) K p) = algebraMap _ K (pderiv i p))

include hd

/-- A fraction whose repeated derivatives have bounded denominators is a polynomial: a pole along
an irreducible divisor gets strictly worse under some derivative. -/
theorem exists_algebraMap_eq_of_forall_derivative {f : MvPolynomial σ k} (hf : f ≠ 0)
    (S : Set K) (hS : ∀ i, ∀ h ∈ S, d i h ∈ S)
    (hb : ∀ h ∈ S, ∃ r, algebraMap (MvPolynomial σ k) K f * h = algebraMap (MvPolynomial σ k) K r)
    {h : K} (hh : h ∈ S) : ∃ r, algebraMap (MvPolynomial σ k) K r = h := by
  set φ := algebraMap (MvPolynomial σ k) K with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  set a := IsFractionRing.num (MvPolynomial σ k) h
  set b := (IsFractionRing.den (MvPolynomial σ k) h : MvPolynomial σ k)
  have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hab : h * φ b = φ a := by
    rw [← IsFractionRing.mk'_num_den' (MvPolynomial σ k) h]
    exact div_mul_cancel₀ _ fun h0 => hb0 (hinj (h0.trans (map_zero φ).symm))
  by_cases hu : IsUnit b
  · obtain ⟨u, hu'⟩ := hu
    refine ⟨a * ↑u⁻¹, ?_⟩
    rw [map_mul, ← hab, mul_assoc, ← hu', ← map_mul, Units.mul_inv, map_one, mul_one]
  obtain ⟨p, hp, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hu hb0
  have hprime : Prime p := hp.prime
  obtain ⟨s, hs, hns⟩ :=
    (FiniteMultiplicity.of_prime_left hprime hb0).exists_eq_pow_mul_and_not_dvd
  set e := multiplicity p b
  have he : e ≠ 0 := fun h0 => hns (by rw [h0, pow_zero, one_mul] at hs; exact hs ▸ hpb)
  have hna : ¬p ∣ a := fun ha =>
    hprime.not_isUnit (IsFractionRing.num_den_reduced (MvPolynomial σ k) h ha hpb)
  have hdeg : p.totalDegree ≠ 0 := fun h0 => by
    have hp' := totalDegree_eq_zero_iff_eq_C.1 h0
    rw [hp'] at hprime
    refine hprime.not_isUnit (IsUnit.map C (isUnit_iff_ne_zero.2 fun hc => hprime.ne_zero ?_))
    rw [hc, map_zero]
  obtain ⟨i, hi, hlt⟩ := exists_pderiv_ne_zero hdeg
  have hni : ¬p ∣ pderiv i p := by
    rintro ⟨c, hc⟩
    rw [hc] at hi hlt
    rw [totalDegree_mul_of_isDomain hprime.ne_zero (right_ne_zero_of_mul hi)] at hlt
    omega
  have key : ∀ n : ℕ, ∃ g ∈ S, ∃ a s, ¬p ∣ a ∧ ¬p ∣ s ∧
      g * φ (p ^ (e + n) * s) = φ a := by
    intro n
    induction n with
    | zero => exact ⟨h, hh, a, s, hna, hns, by rw [add_zero, ← hs]; exact hab⟩
    | succ n ih =>
      obtain ⟨g, hg, a, s, ha, hs, hgs⟩ := ih
      obtain ⟨m, hm⟩ : ∃ m, e + n = m + 1 := ⟨e + n - 1, by omega⟩
      refine ⟨d i g, hS i g hg, p * (s * pderiv i a - a * pderiv i s) -
        C ((m + 1 : ℕ) : k) * (a * s * pderiv i p), s * s, ?_, ?_, ?_⟩
      · intro hdvd
        rw [dvd_sub_right (dvd_mul_right _ _), IsUnit.dvd_mul_left
          (IsUnit.map C (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 m.succ_ne_zero)))] at hdvd
        exact hni (((hprime.dvd_mul.1 hdvd).resolve_left
          (hprime.not_dvd_mul ha hs)))
      · exact hprime.not_dvd_mul hs hs
      · have hd' := congrArg (d i) hgs
        rw [(d i).leibniz, hd, hd, pderiv_mul, pderiv_pow, smul_eq_mul, smul_eq_mul, hm,
          Nat.add_sub_cancel] at hd'
        rw [hm] at hgs
        rw [show e + (n + 1) = m + 2 by omega]
        simp only [map_add, map_sub, map_mul, map_pow, map_natCast] at hd' hgs ⊢
        linear_combination (φ p * φ s) * hd' -
          ((m + 1 : ℕ) * φ (pderiv i p) * φ s + φ p * φ (pderiv i s)) * hgs
  obtain ⟨M, hM⟩ : FiniteMultiplicity p f := FiniteMultiplicity.of_prime_left hprime hf
  obtain ⟨g, hg, a', s', ha', -, hgs⟩ := key (M + 1)
  obtain ⟨r, hr⟩ := hb g hg
  refine (hM ((pow_dvd_pow p (Nat.le_add_left (M + 1) e)).trans
    (hprime.pow_dvd_of_dvd_mul_right (e + (M + 1)) ha' ⟨r * s', hinj ?_⟩))).elim
  rw [map_mul, ← hgs, map_mul, map_mul, map_mul, ← hr]
  ring

/-- A fraction killed by all the partial derivatives is a constant. -/
theorem exists_C_eq_of_forall_derivation_eq_zero {h : K} (hh : ∀ i, d i h = 0) :
    ∃ c : k, algebraMap (MvPolynomial σ k) K (C c) = h := by
  obtain ⟨r, rfl⟩ : ∃ r, algebraMap (MvPolynomial σ k) K r = h := by
    refine exists_algebraMap_eq_of_forall_derivative d hd (nonZeroDivisors.coe_ne_zero
      (IsFractionRing.den (MvPolynomial σ k) h)) {0, h} ?_ ?_ (Or.inr rfl)
    · rintro i x (rfl | rfl)
      · exact Or.inl (map_zero _)
      · exact Or.inl (hh i)
    · rintro x (rfl | rfl)
      · exact ⟨0, by simp⟩
      · refine ⟨IsFractionRing.num (MvPolynomial σ k) x, ?_⟩
        refine (congrArg (_ * ·) (IsFractionRing.mk'_num_den' (MvPolynomial σ k) x)).symm.trans
          (mul_div_cancel₀ _ fun h0 => nonZeroDivisors.coe_ne_zero
            (IsFractionRing.den (MvPolynomial σ k) x)
            (IsFractionRing.injective (MvPolynomial σ k) K (h0.trans (map_zero _).symm)))
  refine ⟨r.coeff 0, congrArg _ (totalDegree_eq_zero_iff_eq_C.1 ?_).symm⟩
  by_contra h0
  obtain ⟨i, hi, -⟩ := exists_pderiv_ne_zero h0
  exact hi (IsFractionRing.injective (MvPolynomial σ k) K
    ((hd i r).symm.trans ((hh i).trans (map_zero _).symm)))

/-- A finitely generated `k[X_i]`-lattice in `K^ι` stable under the partial derivatives is the
standard lattice: a trivial connection has no other extension across a divisor. -/
theorem mem_iff_of_derivation_stable {ι : Type*} [Finite ι] [DecidableEq ι]
    (M : Submodule (MvPolynomial σ k) (ι → K)) (hfg : M.FG)
    (hst : ∀ i, ∀ x ∈ M, (fun j => d i (x j)) ∈ M)
    (hspan : ∀ j, ∃ p : MvPolynomial σ k, p ≠ 0 ∧ p • (Pi.single j 1 : ι → K) ∈ M)
    (x : ι → K) : x ∈ M ↔ ∀ j, ∃ r, algebraMap (MvPolynomial σ k) K r = x j := by
  classical
  have := Fintype.ofFinite ι
  set φ := algebraMap (MvPolynomial σ k) K with hφ
  have hone : ∀ j, (Pi.single j 1 : ι → K) ∈ M := by
    intro j
    obtain ⟨p, hp, hpM⟩ := hspan j
    induction hn : p.totalDegree using Nat.strong_induction_on generalizing p with
    | h n ih =>
      by_cases h0 : p.totalDegree = 0
      · have hc : p.coeff 0 ≠ 0 := fun hc => hp (by
          rw [totalDegree_eq_zero_iff_eq_C.1 h0, hc, map_zero])
        have := M.smul_mem (C (p.coeff 0)⁻¹) hpM
        rwa [smul_smul, totalDegree_eq_zero_iff_eq_C.1 h0, coeff_C, if_pos rfl, ← map_mul,
          inv_mul_cancel₀ hc, map_one, one_smul] at this
      obtain ⟨i, hi, hlt⟩ := exists_pderiv_ne_zero h0
      refine ih _ (hn ▸ hlt) _ hi ?_ rfl
      convert hst i _ hpM using 1
      funext j'
      by_cases hj : j' = j
      · subst hj
        simpa [Algebra.smul_def] using (hd i p).symm
      · simp [Algebra.smul_def, hj]
  refine ⟨fun hx j => ?_, fun hx => ?_⟩
  · obtain ⟨f, hf⟩ : ∃ f : MvPolynomial σ k, f ≠ 0 ∧ ∀ y ∈ M, ∀ j, ∃ r, φ f * y j = φ r := by
      obtain ⟨T, rfl⟩ := hfg
      obtain ⟨⟨f, hf⟩, hfT⟩ := IsLocalization.exist_integer_multiples
        (nonZeroDivisors (MvPolynomial σ k)) (T ×ˢ (Finset.univ : Finset ι))
        (fun z => z.1 z.2)
      refine ⟨f, nonZeroDivisors.ne_zero hf, fun y hy => ?_⟩
      induction hy using Submodule.span_induction with
      | mem y hy =>
        intro j
        obtain ⟨r, hr⟩ := hfT (y, j) (Finset.mem_product.2 ⟨hy, Finset.mem_univ j⟩)
        exact ⟨r, (Algebra.smul_def f (y j)).symm.trans hr.symm⟩
      | zero => exact fun j => ⟨0, by simp⟩
      | add y z _ _ hy hz =>
        intro j
        obtain ⟨r, hr⟩ := hy j
        obtain ⟨r', hr'⟩ := hz j
        exact ⟨r + r', by simp [mul_add, hr, hr']⟩
      | smul c y _ hy =>
        intro j
        obtain ⟨r, hr⟩ := hy j
        exact ⟨c * r, by rw [Pi.smul_apply, Algebra.smul_def, ← hφ, mul_left_comm, hr, map_mul]⟩
    exact exists_algebraMap_eq_of_forall_derivative d hd hf.1 {z | ∃ y ∈ M, y j = z}
      (by rintro i _ ⟨y, hy, rfl⟩; exact ⟨_, hst i y hy, rfl⟩)
      (by rintro _ ⟨y, hy, rfl⟩; exact hf.2 y hy j) ⟨x, hx, rfl⟩
  · choose r hr using hx
    have hsum : x = ∑ j, r j • (Pi.single j 1 : ι → K) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def, ← hr, hφ]
    rw [hsum]
    exact M.sum_mem fun j _ => M.smul_mem _ (hone j)

end SatakeCategory
