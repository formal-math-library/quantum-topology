import Canon.Lemmas.LanglandsTheory.HalfTwist.RootAlgebra
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Invertible modules of order two over polynomial rings

Let `S` be a reduced ring that contains the rational numbers. An invertible module over `S[σ]` with
a perfect pairing into `S[σ]` has a vector of square one, if it has one with a square that is one at
zero. This square has a root, first as a power series. Over the residue fields of `S` polynomial
rings are factorial, so there the root is a polynomial that divides the vector; this bounds its
degree.

## Main results

* `SatakeTheory.MainEquivalence.exists_sq_eq_and_dvd`: the root.
* `SatakeTheory.MainEquivalence.exists_square_eq_one`: the vector.
-/

universe u

open MvPolynomial
open LanglandsTheory.RootAlgebra (exists_sum_eq_one pairing_comm pairing_smul)

namespace SatakeTheory.MainEquivalence

/-- Power series that are one at zero are squares. -/
theorem exists_sq_eq_of_constantCoeff {S σ : Type*} [CommRing S] [Algebra ℚ S]
    {f : MvPowerSeries σ S} (hf : f.constantCoeff = 1) :
    ∃ h : MvPowerSeries σ S, h ^ 2 = f ∧ h.constantCoeff = 1 := by
  have ha : PowerSeries.HasSubst (f - 1) := .of_constantCoeff_zero (by simp [hf])
  have h₁ : PowerSeries.subst (f - 1) (1 : PowerSeries S) = 1 := by
    simpa using PowerSeries.subst_C (a := f - 1) (1 : S)
  refine ⟨(PowerSeries.binomialSeries S (2⁻¹ : ℚ)).subst (f - 1), ?_, ?_⟩
  · rw [sq, ← PowerSeries.subst_mul ha, ← PowerSeries.binomialSeries_add,
      show (2⁻¹ + 2⁻¹ : ℚ) = (1 : ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one,
      PowerSeries.subst_add ha, PowerSeries.subst_X ha, h₁]
    ring
  · have h := PowerSeries.constantCoeff_subst_eq_zero (a := f - 1) (by simp [hf])
      (PowerSeries.binomialSeries S (2⁻¹ : ℚ) - 1) (by simp)
    rwa [PowerSeries.subst_sub ha, h₁, map_sub, map_one, sub_eq_zero] at h

/-- In a factorial ring a symmetric family of rank one whose values generate the ring is a family of
products, up to one unit. -/
theorem exists_eq_mul_sq {D ι : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    {c : ι → ι → D} (hc : Ideal.span (Set.range (Function.uncurry c)) = ⊤) {f : D} (hf : f ≠ 0)
    (a : ι → D) (ha : ∀ y z, a y * a z = f * c y z) :
    ∃ (v : Dˣ) (d : D), f = v * d ^ 2 ∧ ∀ y, d ∣ a y := by
  induction f using (wellFounded_dvdNotUnit (α := D)).induction generalizing a with
  | _ f ih =>
    by_cases hu : IsUnit f
    · exact ⟨hu.unit, 1, by simp, fun y => one_dvd _⟩
    obtain ⟨π, hπ, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hf
    have hp := hπ.prime
    choose b hb using fun y => hp.dvd_of_dvd_pow (n := 2)
      (sq (a y) ▸ ha y y ▸ hd.mul_right _ : π ∣ a y ^ 2)
    have hd₂ : ∀ r ∈ Ideal.span (Set.range (Function.uncurry c)), π ^ 2 ∣ f * r := fun r hr => by
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨⟨y, z⟩, rfl⟩ := hr
        exact ⟨b y * b z, by rw [Function.uncurry_apply_pair, ← ha, hb, hb z]; ring⟩
      | zero => simp
      | add r s _ _ hr hs => rw [mul_add]; exact hr.add hs
      | smul s r _ hr => rw [smul_eq_mul, mul_left_comm]; exact hr.mul_left _
    obtain ⟨g, hg⟩ := mul_one f ▸ hd₂ 1 (hc ▸ Submodule.mem_top)
    have hg₀ : g ≠ 0 := fun h => hf (by rw [hg, h, mul_zero])
    have hgf : DvdNotUnit g f := ⟨hg₀, π ^ 2,
      fun h => hp.not_isUnit ((isUnit_pow_iff two_ne_zero).1 h), by rw [hg, mul_comm]⟩
    obtain ⟨v, d, hv, h⟩ := ih g hgf hg₀ b fun y z =>
      mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) (by
        rw [← mul_assoc (π ^ 2) g, ← hg, ← ha, hb, hb z]; ring)
    exact ⟨v, π * d, by rw [hg, hv]; ring, fun y => hb y ▸ mul_dvd_mul_left π (h y)⟩

section Reduced

variable {S σ : Type*} [CommRing S] [IsReduced S] [Finite σ]

/-- A power series over a reduced ring is a polynomial, if it is one of bounded degree over each
residue field. -/
theorem exists_coe_eq {n : ℕ} {h : MvPowerSeries σ S}
    (H : ∀ p : PrimeSpectrum S, ∃ g : MvPolynomial σ p.asIdeal.ResidueField,
      g.totalDegree ≤ n ∧ (g : MvPowerSeries σ p.asIdeal.ResidueField) = h.map (algebraMap S _)) :
    ∃ g : MvPolynomial σ S, (g : MvPowerSeries σ S) = h := by
  refine ⟨h.truncTotal (n + 1), MvPowerSeries.ext fun m => ?_⟩
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with hm
  · rfl
  refine (IsNilpotent.eq_zero (nilpotent_iff_mem_prime.2 fun J hJ => ?_)).symm
  obtain ⟨g, hg, hgh⟩ := H ⟨J, hJ⟩
  rw [← Ideal.algebraMap_residueField_eq_zero, ← MvPowerSeries.coeff_map, ← hgh,
    MvPolynomial.coeff_coe]
  exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by rw [← Finsupp.degree_apply]; omega)

/-- A factor of a polynomial in power series over a reduced ring is a polynomial, if the other
factor divides the polynomial over each residue field. -/
theorem exists_coe_eq_of_mul_eq {x y : MvPowerSeries σ S} {a : MvPolynomial σ S} (hxy : x * y = a)
    (hy : y.constantCoeff = 1)
    (H : ∀ p : PrimeSpectrum S, ∃ d : MvPolynomial σ p.asIdeal.ResidueField,
      (d : MvPowerSeries σ p.asIdeal.ResidueField) = y.map (algebraMap S _) ∧
        d ∣ MvPolynomial.map (algebraMap S _) a) :
    ∃ g : MvPolynomial σ S, (g : MvPowerSeries σ S) = x := by
  refine exists_coe_eq (n := a.totalDegree) fun p => ?_
  obtain ⟨d, hd, b, hb⟩ := H p
  have hd₀ : constantCoeff d = 1 :=
    (congrArg MvPowerSeries.constantCoeff hd).trans (by simp [hy])
  have hd₁ : d ≠ 0 := fun h => by simp [h] at hd₀
  refine ⟨b, ?_, ?_⟩
  · by_cases h : MvPolynomial.map (algebraMap S p.asIdeal.ResidueField) a = 0
    · rw [h, eq_comm, mul_eq_zero, or_iff_right hd₁] at hb
      simp [hb]
    · exact (totalDegree_le_of_dvd_of_isDomain ⟨d, by rw [hb, mul_comm]⟩ h).trans
        (Finset.sup_mono (support_map_subset _ _))
  · refine mul_left_cancel₀ (a := (d : MvPowerSeries σ p.asIdeal.ResidueField)) (by simpa) ?_
    rw [← MvPolynomial.coe_mul, ← hb, hd, mul_comm, ← map_mul, hxy]
    ext
    simp [coeff_map]

variable [Algebra ℚ S] {ι : Type*} {c : ι → ι → MvPolynomial σ S} {f : MvPolynomial σ S}
  {a : ι → MvPolynomial σ S}

omit [IsReduced S] [Finite σ] [Algebra ℚ S] in
/-- Over a field, `exists_sq_eq_and_dvd` holds as polynomial rings are factorial. -/
theorem exists_sq_eq_map (hc : Ideal.span (Set.range (Function.uncurry c)) = ⊤)
    (hf : constantCoeff f = 1) (ha : ∀ y z, a y * a z = f * c y z) {K : Type*} [Field K]
    (φ : S →+* K) : ∃ d : MvPolynomial σ K, d ^ 2 = MvPolynomial.map φ f ∧ constantCoeff d = 1 ∧
      ∀ y, d ∣ MvPolynomial.map φ (a y) := by
  have hf' : constantCoeff (MvPolynomial.map φ f) = 1 := by rw [constantCoeff_map, hf, map_one]
  obtain ⟨v, d, hv, hd⟩ := exists_eq_mul_sq (c := fun y z => MvPolynomial.map φ (c y z))
    (f := MvPolynomial.map φ f) (by
      have := congrArg (Ideal.map (MvPolynomial.map φ)) hc
      rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at this
      exact this) (fun h => by simp [h] at hf') (fun y => MvPolynomial.map φ (a y)) fun y z => by
        rw [← map_mul, ← map_mul, ha]
  obtain ⟨u, -, hu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  have h₀ : u * constantCoeff d ^ 2 = 1 := by
    rw [← hf', hv, hu, map_mul, map_pow, constantCoeff_C]
  have h₁ : constantCoeff d ≠ 0 := fun h => by simp [h] at h₀
  refine ⟨C (constantCoeff d)⁻¹ * d, ?_, ?_, fun y => ?_⟩
  · rw [hv, hu, mul_pow, ← map_pow, inv_pow, eq_comm, ← eq_inv_of_mul_eq_one_left h₀]
  · simp [h₁]
  · exact (((inv_ne_zero h₁).isUnit.map C).mul_left_dvd).2 (hd y)

/-- **Roots of polynomials with a symmetric family of rank one.** -/
theorem exists_sq_eq_and_dvd (hc : Ideal.span (Set.range (Function.uncurry c)) = ⊤)
    (hf : constantCoeff f = 1) (ha : ∀ y z, a y * a z = f * c y z) :
    ∃ g : MvPolynomial σ S, g ^ 2 = f ∧ constantCoeff g = 1 ∧ ∀ y, g ∣ a y := by
  obtain ⟨h, hh, hh₀⟩ := exists_sq_eq_of_constantCoeff (f := (f : MvPowerSeries σ S)) hf
  have key (p : PrimeSpectrum S) : ∃ d : MvPolynomial σ p.asIdeal.ResidueField,
      (d : MvPowerSeries σ p.asIdeal.ResidueField) = h.map (algebraMap S _) ∧
        d ∣ MvPolynomial.map (algebraMap S _) f ∧
          ∀ y, d ∣ MvPolynomial.map (algebraMap S _) (a y) := by
    obtain ⟨d, hd, hd₀, H⟩ := exists_sq_eq_map hc hf ha (algebraMap S p.asIdeal.ResidueField)
    refine ⟨d, sub_eq_zero.1 ((IsUnit.mul_left_eq_zero (b := (d : MvPowerSeries σ _) +
      h.map (algebraMap S p.asIdeal.ResidueField)) ?_).1 ?_), ⟨d, by rw [← hd, sq]⟩, H⟩
    · have h₂ := (((IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ S)).map
        (algebraMap S p.asIdeal.ResidueField))
      refine MvPowerSeries.isUnit_iff_constantCoeff.2 ?_
      rw [map_add, MvPowerSeries.constantCoeff_map, hh₀, map_one, show MvPowerSeries.constantCoeff
        (d : MvPowerSeries σ p.asIdeal.ResidueField) = 1 from hd₀, one_add_one_eq_two]
      simpa using h₂
    · have h₁ : (d : MvPowerSeries σ p.asIdeal.ResidueField) ^ 2 =
          h.map (algebraMap S p.asIdeal.ResidueField) ^ 2 := by
        rw [← MvPolynomial.coe_pow, hd, ← map_pow, hh]
        ext
        simp [coeff_map]
      linear_combination h₁
  obtain ⟨g, hg⟩ := exists_coe_eq_of_mul_eq (x := h) (y := h) (a := f) (by rw [← hh, sq]) hh₀
    fun p => (key p).imp fun d hd => ⟨hd.1, hd.2.1⟩
  refine ⟨g, MvPolynomial.coe_injective σ S (by rw [MvPolynomial.coe_pow, hg, hh]),
    (congrArg MvPowerSeries.constantCoeff hg).trans hh₀, fun y => ?_⟩
  obtain ⟨b, hb⟩ := exists_coe_eq_of_mul_eq (x := (a y : MvPowerSeries σ S) * h.invOfUnit 1)
    (y := h) (a := a y) (by rw [mul_assoc, MvPowerSeries.invOfUnit_mul _ _ (by simpa), mul_one]) hh₀
    fun p => (key p).imp fun d hd => ⟨hd.1, hd.2.2 y⟩
  refine ⟨b, MvPolynomial.coe_injective σ S ?_⟩
  rw [MvPolynomial.coe_mul, hb, hg, mul_left_comm, MvPowerSeries.mul_invOfUnit _ _ (by simpa),
    mul_one]

end Reduced

/-- **Invertible modules of order two over polynomial rings are constant.** -/
theorem exists_square_eq_one {S σ : Type*} {R N : Type u} [CommRing S] [IsReduced S] [Algebra ℚ S]
    [Finite σ] [CommRing R] (e : R ≃+* MvPolynomial σ S) [AddCommGroup N] [Module R N]
    [Module.Invertible R N] {q : N →ₗ[R] N →ₗ[R] R}
    (hq : Function.Surjective (TensorProduct.lift q)) {n : N}
    (hn : constantCoeff (e (q n n)) = 1) : ∃ m, q m m = 1 := by
  obtain ⟨l, a, b, hab⟩ := exists_sum_eq_one hq
  obtain ⟨g, hg, hg₀, hd⟩ := exists_sq_eq_and_dvd (c := fun y z => e (q y z)) (f := e (q n n))
    (a := fun y => e (q n y)) ((Ideal.eq_top_iff_one _).2 (by
      rw [← map_one e, ← hab, map_sum]
      exact sum_mem fun i _ => Ideal.subset_span ⟨(a i, b i), rfl⟩)) hn fun y z => by
        rw [← map_mul e, ← map_mul e, pairing_comm q n y, ← smul_eq_mul, ← map_smul, pairing_smul,
          map_smul, smul_eq_mul, mul_comm]
  choose c hc using hd
  obtain ⟨m, rfl⟩ : ∃ m, e.symm g • m = n := ⟨∑ i, e.symm (c (a i)) • b i, by
    simp only [Finset.smul_sum, smul_smul, ← map_mul, ← hc, e.symm_apply_apply,
      pairing_comm q n, pairing_smul q _ n, ← Finset.sum_smul, hab, one_smul]⟩
  have hu : IsUnit ((g ^ 2 : MvPolynomial σ S) : MvPowerSeries σ S) :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 ((congrArg IsUnit (map_pow constantCoeff g 2)).mpr
      (by simp [hg₀]))
  refine ⟨m, e.injective (MvPolynomial.coe_injective σ S (hu.mul_left_cancel ?_))⟩
  rw [← MvPolynomial.coe_mul, ← MvPolynomial.coe_mul, map_one, mul_one]
  nth_rw 2 [hg]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, e.apply_symm_apply, sq,
    mul_assoc]

end SatakeTheory.MainEquivalence
