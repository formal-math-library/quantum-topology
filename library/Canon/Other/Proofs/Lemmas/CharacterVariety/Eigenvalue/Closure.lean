import Canon.Other.Proofs.Lemmas.CharacterVariety.CurvePart
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The closure of the eigenvalue pairs off finitely many lines

Off finitely many lines of constant `m` the closure of the eigenvalue pairs of a commuting pair is
invariant under inverting both coordinates, and lies in the zeros of the A-polynomial.

## Main results

* `Canon.CharacterVariety.inv_mem_planeZariskiClosure`
* `Canon.CharacterVariety.IsAPolynomialOf.exists_eval_eq_zero_or`
* `Canon.CharacterVariety.IsAPolynomialOf.exists_evalEval_eq_zero_of_inv`
-/

noncomputable section

open Polynomial Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G] {μ lam : G} {A : ℂ[X][X]}

/-- Commuting elements have with an eigenvalue pair the inverse pair, unless `m = ±1`. -/
theorem inv_mem_eigenvalueSet (hc : Commute μ lam) {x : ℂ × ℂ} (h : x ∈ eigenvalueSet μ lam)
    (hm : x.2 ^ 2 ≠ 1) : (x.1⁻¹, x.2⁻¹) ∈ eigenvalueSet μ lam := by
  obtain ⟨hl0, hm0⟩ := ne_zero_of_mem_eigenvalueSet h
  obtain ⟨ρ, v, hv, hl, hμ⟩ := h
  set M := (ρ μ).1
  set L := (ρ lam).1
  have hML : ∀ u, M *ᵥ (L *ᵥ u) = L *ᵥ (M *ᵥ u) := fun u => by
    simp only [M, L, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul, hc.eq]
  have hdet : ∀ (N : SL(2, ℂ)) (u z : Fin 2 → ℂ),
      (N.1 *ᵥ u) 0 * (N.1 *ᵥ z) 1 - (N.1 *ᵥ u) 1 * (N.1 *ᵥ z) 0 = u 0 * z 1 - u 1 * z 0 := by
    intro N u z
    have h2 := N.2
    rw [det_fin_two] at h2
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (u 0 * z 1 - u 1 * z 0) * h2
  have hwz : ∀ {u z : Fin 2 → ℂ}, u ≠ 0 → u 0 * z 1 - u 1 * z 0 = 0 → ∃ c : ℂ, z = c • u := by
    intro u z hu h0
    by_cases h00 : u 0 = 0
    · have h1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> assumption)
      exact ⟨z 1 / u 1, funext fun i => by fin_cases i <;> simp_all⟩
    · refine ⟨z 0 / u 0, funext fun i => ?_⟩
      fin_cases i
      · simp [h00]
      · field_simp
        simp
        field_simp
        linear_combination h0
  have hsub : ∀ c : ℂ, (M - c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = c ^ 2 - c * M.trace + 1 := by
    intro c
    have h2 := (ρ μ).2
    rw [det_fin_two] at h2
    simp [det_fin_two, trace_fin_two]
    linear_combination h2
  have hm1 : (M - x.2⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    have h0 : (M - x.2 • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 :=
      exists_mulVec_eq_zero_iff.1 ⟨v, hv, by rw [sub_mulVec, smul_mulVec, one_mulVec, hμ, sub_self]⟩
    rw [hsub] at h0 ⊢
    field_simp
    linear_combination h0
  obtain ⟨w, hw, hw'⟩ := exists_mulVec_eq_zero_iff.2 hm1
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hw'
  have hvw : v 0 * w 1 - v 1 * w 0 ≠ 0 := fun h0 => by
    obtain ⟨c, rfl⟩ := hwz hv h0
    rw [mulVec_smul, hμ, smul_comm] at hw'
    refine hm ?_
    have : x.2 = x.2⁻¹ := by_contra fun hne => hw <| by
      have : (x.2 - x.2⁻¹) • c • v = 0 := by rw [sub_smul, hw', sub_self]
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
    field_simp at this
    linear_combination this
  obtain ⟨b, hb⟩ : ∃ b : ℂ, L *ᵥ w = b • w := by
    refine hwz hw ?_
    have h0 := hdet (ρ μ) w (L *ᵥ w)
    rw [show (ρ μ).1 = M from rfl, hML, hw', mulVec_smul] at h0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    refine (mul_eq_zero.1 (?_ : (x.2⁻¹ ^ 2 - 1) *
      (w 0 * (L *ᵥ w) 1 - w 1 * (L *ᵥ w) 0) = 0)).resolve_left fun h => hm ?_
    · linear_combination h0
    · field_simp at h
      linear_combination -h
  have hbl : x.1 * b = 1 := by
    have h0 := hdet (ρ lam) v w
    rw [show (ρ lam).1 = L from rfl, hl, hb] at h0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    exact mul_right_cancel₀ hvw (by linear_combination h0)
  refine ⟨ρ, w, hw, ?_, hw'⟩
  rw [← eq_inv_of_mul_eq_one_right hbl]
  exact hb

/-- On the torus a polynomial in the inverse coordinates is, up to a monomial, a polynomial. -/
theorem exists_evalEval_inv (p : ℂ[X][X]) : ∃ (a b : ℕ) (q : ℂ[X][X]),
    ∀ m l : ℂ, m ≠ 0 → l ≠ 0 → q.evalEval m l = l ^ a * m ^ b * p.evalEval m⁻¹ l⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' =>
    obtain ⟨a, b, q, hq⟩ := hp
    obtain ⟨a', b', q', hq'⟩ := hp'
    refine ⟨a + a', b + b', X ^ a' * C (X ^ b') * q + X ^ a * C (X ^ b) * q', fun m l hm hl => ?_⟩
    simp [evalEval_C, hq m l hm hl, hq' m l hm hl]
    ring
  | monomial i c =>
    refine ⟨i, c.natDegree, C c.reverse, fun m l hm hl => ?_⟩
    simp [evalEval, ← C_mul_X_pow_eq_monomial]
    rw [show c.reverse.eval m = m ^ c.natDegree * c.eval m⁻¹ from ?_]
    · field_simp
    · have : Invertible m⁻¹ := invertibleOfNonzero (inv_ne_zero hm)
      have h := eval₂_reverse_mul_pow (RingHom.id ℂ) m⁻¹ c
      rw [invOf_eq_inv, inv_inv] at h
      rw [eval, eval, ← h, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hm, one_pow, mul_one]

/-- Off `m = ±1` the closure of the eigenvalue pairs of a commuting pair is invariant under
inverting both coordinates. -/
theorem inv_mem_planeZariskiClosure (hc : Commute μ lam) {x : ℂ × ℂ}
    (hx : x ∈ planeZariskiClosure (eigenvalueSet μ lam)) (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0)
    (hm : x.2 ^ 2 ≠ 1) : (x.1⁻¹, x.2⁻¹) ∈ planeZariskiClosure (eigenvalueSet μ lam) := by
  intro p hp
  obtain ⟨a, b, q, hq⟩ := exists_evalEval_inv p
  have h := hx (q * C (X ^ 2 - 1)) fun y hy => by
    obtain ⟨hy1, hy2⟩ := ne_zero_of_mem_eigenvalueSet hy
    simp only [evalEval_mul, evalEval_C, eval_sub, eval_pow, eval_X, eval_one, mul_eq_zero,
      sub_eq_zero]
    refine (em (y.2 ^ 2 = 1)).symm.imp_left fun hy' => ?_
    rw [hq _ _ hy2 hy1]
    simp [hp _ (inv_mem_eigenvalueSet hc hy hy')]
  simpa [evalEval_C, hq _ _ h2 h1, h1, h2, sub_eq_zero, hm] using h

/-- A prime ideal above an irreducible polynomial is generated by it or contains a nonzero
polynomial in the inner variable. -/
theorem eq_span_or_exists_C_mem {p : ℂ[X][X]} (hp : Irreducible p) {P : Ideal ℂ[X][X]}
    [hP : P.IsPrime] (hpP : p ∈ P) : P = Ideal.span {p} ∨ ∃ c : ℂ[X], c ≠ 0 ∧ C c ∈ P := by
  rcases eq_or_ne p.natDegree 0 with hd | hd
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hd
    exact .inr ⟨c, fun h => hp.ne_zero (by rw [h, map_zero]), hpP⟩
  by_contra! hcon
  obtain ⟨hne, hC⟩ := hcon
  obtain ⟨r, hrP, hr⟩ := SetLike.exists_of_lt
    (lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).2 hpP) hne.symm)
  rw [Ideal.mem_span_singleton] at hr
  have hr0 : r ≠ 0 := fun h => hr (h ▸ dvd_zero p)
  classical
  have : NormalizedGCDMonoid ℂ[X] := inferInstance
  rw [eq_C_content_mul_primPart r] at hrP hr
  have hr'P : r.primPart ∈ P := (hP.mem_or_mem hrP).resolve_left
    (hC _ (content_eq_zero_iff.not.2 hr0))
  have hpr : ¬p ∣ r.primPart := fun h => hr (h.mul_left _)
  have hprim := hp.isPrimitive hd
  have hirr : Irreducible (p.map (algebraMap ℂ[X] (RatFunc ℂ))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.1 hp
  obtain ⟨a, b, hab⟩ : IsCoprime (p.map (algebraMap ℂ[X] (RatFunc ℂ)))
      (r.primPart.map (algebraMap ℂ[X] (RatFunc ℂ))) :=
    hirr.coprime_iff_not_dvd.2 fun h => hpr
      (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  obtain ⟨s, hs, hsa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) a
  obtain ⟨u, hu, hub⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) b
  set a' := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) a
  set b' := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) b
  have heq : C u * a' * p + C s * b' * r.primPart = C (s * u) := by
    refine Polynomial.map_injective _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) ?_
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_mul, hsa, hub]
    simp only [Algebra.smul_def, Polynomial.algebraMap_apply]
    linear_combination (C (algebraMap ℂ[X] (RatFunc ℂ) s) * C (algebraMap ℂ[X] (RatFunc ℂ) u)) * hab
  exact hC _ (mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero hu))
    (heq ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hr'P))

/-- Off finitely many lines of constant `m` the closure of the eigenvalue pairs lies in the zeros
of the A-polynomial. -/
theorem IsAPolynomialOf.exists_eval_eq_zero_or (hA : IsAPolynomialOf μ lam A) :
    ∃ h : ℂ[X], h ≠ 0 ∧ ∀ x ∈ planeZariskiClosure (eigenvalueSet μ lam),
      h.eval x.2 = 0 ∨ A.evalEval x.2 x.1 = 0 := by
  classical
  set I := planeVanishingIdeal (eigenvalueSet μ lam)
  have hfin : I.minimalPrimes.Finite := I.finite_minimalPrimes_of_isNoetherianRing
  have key : ∀ P ∈ I.minimalPrimes, ∃ c : ℂ[X], c ≠ 0 ∧ C c * A ∈ P := by
    intro P hP
    have hPp : P.IsPrime := hP.1.1
    obtain ⟨p, hpP, hp⟩ := hPp.exists_mem_prime_of_ne_bot
      fun h => hA.planeVanishingIdeal_ne_bot (le_bot_iff.1 (h ▸ hP.1.2))
    rcases eq_span_or_exists_C_mem hp.irreducible hpP with rfl | ⟨c, hc, hcP⟩
    · refine ⟨1, one_ne_zero, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 ?_)⟩
      have hdvd : ∀ f ∈ I, p ∣ f := fun f hf => Ideal.mem_span_singleton.1 (hP.1.2 hf)
      exact (hA.2.2.2.1 p hp.irreducible (not_dvd_axes (fun _ => ne_zero_of_mem_eigenvalueSet)
        hA.planeVanishingIdeal_ne_bot hp.irreducible hdvd)).2 fun y hy f hf => by
          obtain ⟨g, rfl⟩ := hdvd f hf
          simp [hy.2.2]
    · exact ⟨c, hc, P.mul_mem_right _ hcP⟩
  choose! c hc hcP using key
  refine ⟨∏ P ∈ hfin.toFinset, c P, Finset.prod_ne_zero_iff.2 fun P hP =>
    hc P (hfin.mem_toFinset.1 hP), fun x hx => ?_⟩
  have hrad : C (∏ P ∈ hfin.toFinset, c P) * A ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
    exact fun P hP => by
      rw [← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.2 hP), map_mul, mul_right_comm]
      exact Ideal.mul_mem_right _ _ (hcP P hP)
  obtain ⟨k, hk⟩ := hrad
  have := hx _ hk
  rw [evalEval_pow, evalEval_mul, evalEval_C] at this
  simpa using (pow_eq_zero_iff'.1 this).1

/-- Off finitely many lines of constant `m` the zeros of the A-polynomial of a commuting pair
contain with a point its inverse. -/
theorem IsAPolynomialOf.exists_evalEval_eq_zero_of_inv (hA : IsAPolynomialOf μ lam A)
    (hc : Commute μ lam) :
    ∃ h : ℂ[X], h ≠ 0 ∧ ∀ l m : ℂ, l ≠ 0 → m ≠ 0 → A.evalEval m⁻¹ l⁻¹ = 0 →
      h.eval m = 0 ∨ A.evalEval m l = 0 := by
  obtain ⟨h, h0, hh⟩ := hA.exists_eval_eq_zero_or
  refine ⟨h * (X ^ 2 - C 1), mul_ne_zero h0 (X_pow_sub_C_ne_zero two_pos 1),
    fun l m hl hm hlm => ?_⟩
  rcases eq_or_ne (m ^ 2) 1 with hm1 | hm1
  · exact .inl (by simp [hm1])
  obtain ⟨p, hp, hpA, hpx⟩ := exists_irreducible_factor hA.1.ne_zero hlm
  have hcl : (l⁻¹, m⁻¹) ∈ planeZariskiClosure (eigenvalueSet μ lam) :=
    (hA.2.2.2.1 p hp (hA.not_dvd_axes_of_dvd hp hpA)).1 hpA ⟨inv_ne_zero hl, inv_ne_zero hm, hpx⟩
  have hlm' := inv_mem_planeZariskiClosure hc hcl (inv_ne_zero hl) (inv_ne_zero hm)
    (by simpa [inv_pow] using hm1)
  simp only [inv_inv] at hlm'
  exact (hh _ hlm').imp_left fun e => by simp [e]

end Canon.CharacterVariety
