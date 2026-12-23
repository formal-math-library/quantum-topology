/-
Coefficient functionals from freeness on the smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Stable.Facts
import Canon.Lemmas.StableMappingClass.Recon.Givental.Coefficient

/-!
# Existence of coefficient functionals

Where the classes `κ` and `ψ` generate the cohomology of the smooth curves with two points freely
up to a weight, a class has in each degree a unique polynomial, and the coefficients of its
monomials in `ψ₁` and `ψ₂` alone are the functionals of
`StableMappingClass.Recon.IsStableCoefficient`.  The number for `κ₀` is the one that it restricts
to on the smooth curves.

## Main definitions

* `StableMappingClass.Recon.psiExponent a b`: the exponent of `ψ₁^a ψ₂^b`.

## Main results

* `StableMappingClass.Recon.exists_kappa_zero_eq`: `κ₀` is a number on the smooth curves.
* `StableMappingClass.Recon.exists_isStableCoefficient`: the functionals exist.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli MvPolynomial

noncomputable section

namespace StableMappingClass.Recon

/-- The exponent of `ψ₁^a ψ₂^b`. -/
def psiExponent (a b : ℕ) : ℕ ⊕ Fin 2 →₀ ℕ :=
  Finsupp.single (Sum.inr 0) a + Finsupp.single (Sum.inr 1) b

variable {M : ModuliIntersectionData.{1}}

/-- **`κ₀` is a number on the smooth curves** when the classes of weight zero give all of degree
zero. -/
theorem exists_kappa_zero_eq {g m : ℕ}
    (hκ : IsPureDegree (2 * 0) (kappaClass M 0 g m))
    (hgen : IsGeneratedAt (tautWeight m) (smoothEval M g m) 0) :
    ∃ z : ℂ, ComplexCohomology.pullback (smoothInclusion M g m) (kappaClass M 0 g m) = z • 1 := by
  obtain ⟨P, hP, he⟩ := hgen _ (hκ.pullback (smoothInclusion M g m))
  obtain ⟨z, rfl⟩ : ∃ z, P = C z := by
    refine ⟨coeff 0 P, MvPolynomial.ext _ _ fun d => ?_⟩
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · refine hP.coeff_eq_zero d fun hw => hd ?_
      refine (Finsupp.ext fun s => ?_)
      have hle := Finsupp.le_weight (tautWeight m) (s := s) (by rcases s with i | a <;>
        simp [tautWeight]) d
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  exact ⟨z, by rw [← he, ← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩

/-- **Coefficient functionals exist** where the classes `κ` and `ψ` are free up to `N`. -/
theorem exists_isStableCoefficient {G N : ℕ} (hN : N < 3 * G)
    (hκ : ∀ j, IsPureDegree (2 * j) (kappaClass M j G 2))
    (hinj : IsInjectiveUpTo (tautWeight 2) (smoothEval M G 2) N)
    (hgen : ∀ i ≤ N, IsGeneratedAt (tautWeight 2) (smoothEval M G 2) i) {z : ℂ}
    (hz : ComplexCohomology.pullback (smoothInclusion M G 2) (kappaClass M 0 G 2) = z • 1) :
    ∃ φ, IsStableCoefficient M G z N φ := by
  classical
  let U : Type 1 := ((M.toModularGluingData.boundary G 2)ᶜ : Set (M.space G 2))
  let pr : ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ComplexCohomology U := fun i =>
    (degreePart U (2 * i)).comp (ComplexCohomology.pullback (smoothInclusion M G 2)).toLinearMap
  let T : ∀ i, weightedHomogeneousSubmodule ℂ (tautWeight 2) i →ₗ[ℂ] ComplexCohomology U :=
    fun i => (smoothEval M G 2).toLinearMap.comp (Submodule.subtype _)
  have hTi : ∀ i ≤ N, Function.Injective (T i) := fun i hi =>
    (injective_iff_map_eq_zero _).2 fun P h => Subtype.ext (hinj i hi P.1 P.2 h)
  have hmem : ∀ i ≤ N, ∀ x, pr i x ∈ LinearMap.range (T i) := fun i hi x => by
    obtain ⟨P, hP, he⟩ := hgen i hi (pr i x) (isPureDegree_degreePart _ _)
    exact ⟨⟨P, hP⟩, he⟩
  let P : ∀ i, i ≤ N →
      ComplexCohomology (M.space G 2) →ₗ[ℂ] weightedHomogeneousSubmodule ℂ (tautWeight 2) i :=
    fun i hi => (LinearEquiv.ofInjective (T i) (hTi i hi)).symm.toLinearMap.comp
      (LinearMap.codRestrict _ (pr i) (hmem i hi))
  have hTP : ∀ i (hi : i ≤ N) x, smoothEval M G 2 (P i hi x).1 = pr i x := fun i hi x =>
    congrArg Subtype.val ((LinearEquiv.ofInjective (T i) (hTi i hi)).apply_symm_apply
      ⟨pr i x, hmem i hi x⟩)
  have huniq : ∀ i (hi : i ≤ N) x (Q : MvPolynomial (ℕ ⊕ Fin 2) ℂ),
      IsWeightedHomogeneous (tautWeight 2) Q i → smoothEval M G 2 Q = pr i x →
        (P i hi x).1 = Q := fun i hi x Q hQ h =>
    congrArg Subtype.val (hTi i hi (a₁ := P i hi x) (a₂ := ⟨Q, hQ⟩) ((hTP i hi x).trans h.symm))
  let φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ := fun a b =>
    if h : a + b ≤ N then (lcoeff ℂ (psiExponent a b)).comp
      ((Submodule.subtype _).comp (P (a + b) h)) else 0
  have hφ : ∀ a b (h : a + b ≤ N) x, φ a b x = coeff (psiExponent a b) (P (a + b) h x).1 :=
    fun a b h x => by simp [φ, dif_pos h]
  -- multiplying by one of the classes
  have hvar : ∀ (s : ℕ ⊕ Fin 2) (y : ComplexCohomology (M.space G 2)),
      tautClass M G 2 s = y → ∀ i (hi : i ≤ N) x, (P i hi (y * x)).1 =
        if h : tautWeight 2 s ≤ i then X s * (P (i - tautWeight 2 s) (by omega) x).1 else 0 := by
    intro s y hy i hi x
    have hpure : IsPureDegree (2 * tautWeight 2 s) y := hy ▸ isPureDegree_tautClass M G 2 s
    have hcomm : Commute y x := by
      obtain ⟨a, ha⟩ := hpure
      rw [ha, ComplexCohomology.of, DirectSum.lof_eq_of]
      exact commute_of_even ℂ (even_two_mul _) a x
    have hval : smoothEval M G 2 (X s) = ComplexCohomology.pullback (smoothInclusion M G 2) y := by
      rw [smoothEval, AlgHom.comp_apply, tautEval, evenAeval_X, hy]
    have hpr : pr i (y * x) =
        if 2 * tautWeight 2 s ≤ 2 * i then
          degreePart U (2 * i - 2 * tautWeight 2 s)
              (ComplexCohomology.pullback (smoothInclusion M G 2) x) *
            ComplexCohomology.pullback (smoothInclusion M G 2) y
        else 0 := by
      show degreePart U (2 * i) (ComplexCohomology.pullback _ (y * x)) = _
      rw [hcomm.eq, map_mul, degreePart_mul_of_isPureDegree (hpure.pullback _)]
    split_ifs with hle
    · refine huniq i hi _ _ ?_ ?_
      · have h1 : IsWeightedHomogeneous (tautWeight 2) (X s : MvPolynomial (ℕ ⊕ Fin 2) ℂ)
            (tautWeight 2 s) := isWeightedHomogeneous_X ℂ _ s
        have h2 := h1.mul (P (i - tautWeight 2 s) (by omega) x).2
        rwa [Nat.add_sub_cancel' hle] at h2
      · rw [map_mul, hTP _ (by omega), hval, hpr, if_pos (by omega),
          show 2 * i - 2 * tautWeight 2 s = 2 * (i - tautWeight 2 s) by omega]
        show ComplexCohomology.pullback _ y * degreePart U _ (ComplexCohomology.pullback _ x) = _
        obtain ⟨a, ha⟩ := hpure.pullback (smoothInclusion M G 2)
        rw [ha, ComplexCohomology.of, DirectSum.lof_eq_of]
        exact (commute_of_even ℂ (even_two_mul _) a _).eq
    · refine huniq i hi _ _ (isWeightedHomogeneous_zero ℂ _ i) ?_
      rw [map_zero, hpr, if_neg (by omega)]
  have hcast : ∀ i j (hi : i ≤ N) (hj : j ≤ N), i = j → ∀ x, (P i hi x).1 = (P j hj x).1 := by
    rintro i _ hi hj rfl x
    rfl
  -- exponents
  have h01 : (Sum.inr 0 : ℕ ⊕ Fin 2) ≠ Sum.inr 1 := by simp
  refine ⟨φ, hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h x hx
    rw [hφ a b h, huniq _ h x 0 (isWeightedHomogeneous_zero ℂ _ _), coeff_zero]
    show smoothEval M G 2 0 = degreePart U _ (ComplexCohomology.pullback _ x)
    rw [hx, map_zero, map_zero]
  · intro a b h x
    rw [hφ a b h, hφ a b h, huniq _ h _ _ (P (a + b) h x).2]
    rw [hTP _ h]
    show _ = degreePart U _ (ComplexCohomology.pullback _ (degreePart (M.space G 2) _ x))
    rw [← degreePart_pullback, (isPureDegree_degreePart _ _).degreePart_eq, if_pos rfl]
    rfl
  · rw [hφ 0 0 (Nat.zero_le N), huniq (0 + 0) (Nat.zero_le N) 1 (C 1)
      (isWeightedHomogeneous_one ℂ _)]
    · simp [psiExponent]
    · show smoothEval M G 2 (C 1) = degreePart U _ (ComplexCohomology.pullback _ 1)
      rw [C_1, map_one, map_one, Nat.add_zero, Nat.mul_zero, isPureDegree_one.degreePart_eq,
        if_pos rfl]
  · intro a b h x
    rw [hφ _ _ h, hφ a b (by omega), hvar (Sum.inr 0) (M.psiClass 0) rfl _ h,
      dif_pos (by simp [tautWeight]; omega),
      coeff_X_mul', if_pos (by simp [psiExponent, h01])]
    congr 1
    · ext s
      simp [psiExponent, Finsupp.single_apply]
      split_ifs <;> omega
    · exact hcast _ _ (by omega) (by omega) (by simp [tautWeight]) x
  · intro a b h x
    rw [hφ _ _ h, hφ a b (by omega), hvar (Sum.inr 1) (M.psiClass 1) rfl _ h,
      dif_pos (by simp [tautWeight]; omega),
      coeff_X_mul', if_pos (by simp [psiExponent, h01.symm])]
    congr 1
    · ext s
      simp [psiExponent, Finsupp.single_apply]
      split_ifs <;> omega
  · intro b h x
    rw [hφ 0 b (by omega), hvar (Sum.inr 0) (M.psiClass 0) rfl _ (by omega)]
    split_ifs
    · rw [coeff_X_mul', if_neg (by simp [psiExponent])]
    · exact coeff_zero _
  · intro a h x
    rw [hφ a 0 (by omega), hvar (Sum.inr 1) (M.psiClass 1) rfl _ (by omega)]
    split_ifs
    · rw [coeff_X_mul', if_neg (by simp [psiExponent])]
    · exact coeff_zero _
  · intro a b h j hj x
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hy : tautClass M G 2 (Sum.inl j) = kappaClass M (j + 1) G 2 := by
      rw [tautClass, Sum.elim_inl, (hκ (j + 1)).degreePart_eq, if_pos rfl]
    rw [hφ a b h, hvar _ _ hy _ h]
    split_ifs
    · rw [coeff_X_mul', if_neg (by simp [psiExponent])]
    · exact coeff_zero _
  · intro a b h x
    rw [hφ a b h, hφ a b h, huniq _ h _ (z • (P (a + b) h x).1)
      ((weightedHomogeneousSubmodule ℂ _ _).smul_mem z (P (a + b) h x).2), coeff_smul, smul_eq_mul]
    show _ = degreePart U _ (ComplexCohomology.pullback _ (_ * x))
    rw [map_smul, hTP _ h, map_mul, hz, smul_mul_assoc, one_mul, map_smul]
    rfl

end StableMappingClass.Recon
