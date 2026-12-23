/-
Classes without parts of low degree.
-/
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Translation

/-!
# Classes without parts of low degree

The `m`-th term of the series of a translation by a series starting in degree two has no part of
degree below `2m`, so on `M(g, n)` it vanishes for `m` above the dimension.

## Main definitions

* `StableMappingClass.Recon.IsDegreeGE q x`: no part of degree below `q`.

## Main results

* `StableMappingClass.Recon.isDegreeGE_kappaSeries`: the terms.
* `StableMappingClass.Recon.IntersectionFacts.eq_zero_of_isDegreeGE`: above the dimension.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n : ℕ} {X : Type 1} [TopologicalSpace X]

/-- The class has no part of degree below `q`. -/
def IsDegreeGE (q : ℕ) (x : ComplexCohomology X) : Prop :=
  ∀ p < q, degreePart X p x = 0

namespace IsDegreeGE

variable {q r : ℕ} {x y : ComplexCohomology X}

/-- A homogeneous class. -/
theorem of_isPureDegree (hx : IsPureDegree r x) (h : q ≤ r) : IsDegreeGE q x := fun p hp => by
  rw [hx.degreePart_eq, if_neg (by omega)]

/-- Products add the bounds. -/
theorem mul (hx : IsDegreeGE q x) (hy : IsDegreeGE r y) : IsDegreeGE (q + r) (x * y) :=
  fun p hp => by
    rw [degreePart_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    rcases Nat.lt_or_ge i.1 q with h | h
    · rw [hx _ h, zero_mul]
    · rw [hy _ (by omega), mul_zero]

/-- A sum. -/
theorem sum {ι : Type*} {s : Finset ι} {x : ι → ComplexCohomology X}
    (h : ∀ i ∈ s, IsDegreeGE q (x i)) : IsDegreeGE q (∑ i ∈ s, x i) := fun p hp => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi p hp

/-- A multiple. -/
theorem smul (c : ℂ) (hx : IsDegreeGE q x) : IsDegreeGE q (c • x) := fun p hp => by
  rw [map_smul, hx p hp, smul_zero]

/-- A weaker bound. -/
theorem mono (hx : IsDegreeGE q x) (h : r ≤ q) : IsDegreeGE r x := fun p hp => hx p (by omega)

end IsDegreeGE

/-- Above the dimension such a class vanishes. -/
theorem IntersectionFacts.eq_zero_of_isDegreeGE (H : IntersectionFacts M) (h : 2 < 2 * g + n)
    {q : ℕ} {x : ComplexCohomology (M.space g n)} (hx : IsDegreeGE q x)
    (hq : 2 * (3 * g + n - 3) < q) : x = 0 := by
  refine ext_degreePart fun p => ?_
  rw [map_zero]
  by_cases hp : p < q
  · exact hx p hp
  · exact H.eq_zero_of_isPureDegree h (isPureDegree_degreePart p x) (by omega)

variable (H : IntersectionFacts M) (K : KappaFacts M)

include H in
/-- The classes `κ` of a polynomial divisible by `z^i`. -/
theorem isDegreeGE_kappaPoly_X_pow_mul (i : ℕ) (u : Polynomial ℂ) :
    IsDegreeGE (2 * i) (kappaPoly M g n (Polynomial.X ^ i * u)) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => intro r hr; rw [mul_add, map_add, map_add, hp r hr, hq r hr, add_zero]
  | monomial j c =>
    rw [Polynomial.X_pow_mul_monomial, kappaPoly_monomial]
    exact (IsDegreeGE.of_isPureDegree
      (isPureDegree_kappaClass H.toIntegralFacts H.eq_zero_of_integral_mul _ _ _) (by omega)).smul c

include H K in
/-- **The terms of the series have high degree.** -/
theorem isDegreeGE_kappaSeries {w : Polynomial ℂ} (hw : Polynomial.X ∣ w) (m : ℕ) :
    IsDegreeGE (2 * m) (kappaSeries M g n w m) := by
  obtain ⟨u, rfl⟩ := hw
  have he := isExpSeq_kappaSeries (K.commute g n) (Polynomial.X * u)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | m
  · exact fun p hp => absurd hp (by omega)
  · have h := he.succ m
    have e : kappaSeries M g n (Polynomial.X * u) (m + 1) = ((m + 1 : ℕ) : ℂ)⁻¹ •
        ∑ p ∈ antidiagonal m, kappaPoly M g n ((Polynomial.X * u) ^ (p.1 + 1)) *
          kappaSeries M g n (Polynomial.X * u) p.2 := by
      rw [← h, inv_smul_smul₀ (by exact_mod_cast Nat.succ_ne_zero m)]
    rw [e]
    refine (IsDegreeGE.sum fun p hp => ?_).smul _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [mul_pow]
    exact ((isDegreeGE_kappaPoly_X_pow_mul H _ _).mul (ih p.2 (by omega))).mono (by omega)

include H K in
/-- The series may be summed further. -/
theorem sum_range_kappaSeries (h : 2 < 2 * g + n) {w : Polynomial ℂ} (hw : Polynomial.X ∣ w)
    {L : ℕ} (hL : 3 * g + n - 2 ≤ L) :
    ∑ m ∈ Finset.range L, kappaSeries M g n w m =
      ∑ m ∈ Finset.range (3 * g + n - 2), kappaSeries M g n w m :=
  (Finset.sum_subset (Finset.range_subset_range.2 hL) fun m _ hm => by
    refine H.eq_zero_of_isDegreeGE h (isDegreeGE_kappaSeries H K hw m) ?_
    rw [Finset.mem_range] at hm
    omega).symm

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- The polynomial of a series starting in degree two has no constant term. -/
theorem X_dvd_translationPoly (f : Frame F) {T : ℕ → V} (hT : T 1 = 0) (N : ℕ) (a : Fin f.rank) :
    Polynomial.X ∣ translationPoly f T N a := by
  rw [Polynomial.X_dvd_iff, translationPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [hT]
  · simp [Polynomial.coeff_monomial, hk]

end StableMappingClass.Recon
