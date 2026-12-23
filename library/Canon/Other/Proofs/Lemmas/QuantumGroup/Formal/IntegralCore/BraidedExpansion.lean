import Canon.Other.Proofs.Lemmas.Algebra.Adic.Sum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Braided

/-!
# Terms of expansions in the braided core

An element of the integral part of a family has coefficients that are integral and multiples of the
scales. So a term that is integral and, scaled, a multiple of `(q; q)` in a middle lattice gives a
multiple of `(q; q)` in the integral part (the argument of Habiro and Lê for Lemma 7.9).

## Main results

* `Canon.FormalQuantumGroup.exists_coeff_of_mem_integralPart`: the coefficients.
* `Canon.FormalQuantumGroup.exists_smul_eq_of_expansion_term`: the terms.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

/-- `(q; q)ⱼ` in the series in `√ℏ` is the image of `(q; q)ⱼ` in `ℤ[v, v⁻¹]`. -/
theorem rootPochhammer_eq_parameterHom (j : ℕ) :
    rootPochhammer ℂ j = parameterHom (qPochhammer (T 2) j) := by
  simp only [rootPochhammer, qPochhammer, map_prod, map_sub, map_one, map_pow, parameterHom_T]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 4
  simp

/-- `(q; q)ⱼ` is not zero in `ℤ[v, v⁻¹]`. -/
theorem qPochhammer_T_two_ne_zero (j : ℕ) : qPochhammer (T 2 : ℤ[T;T⁻¹]) j ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ h ↦ ?_
  rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_zero, sub_eq_zero] at h
  have := congrArg LaurentPolynomial.degree h
  simp only [LaurentPolynomial.degree_T, WithBot.coe_eq_coe] at this
  omega

variable {I : Type*} {a : I → I → ℤ} {d : I → ℂˣ} {m n : ℕ} {ι κ : Type*}
  {e : ι → RootPower a d m} {s : ι → PowerSeries ℂ} {e' : κ → RootPower a d n}
  {r : κ → PowerSeries ℂ}

/-- An element of the integral part is a combination of the family with coefficients that are
integral and multiples of the scales in the cyclotomic ring. -/
theorem exists_coeff_of_mem_integralPart (he : LinearIndependent (PowerSeries ℂ) e)
    {x : RootPower a d m} (hx : x ∈ integralPart e s) :
    ∃ F : ι →₀ PowerSeries ℂ, Finsupp.linearCombination (PowerSeries ℂ) e F = x ∧
      ∀ i, F i ∈ parameterHom.range ∧ ∃ c ∈ rootCyclotomicRing, F i = c * s i := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx.1
  obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx.2
  let F : ι →₀ PowerSeries ℂ := g.mapRange Subtype.val rfl
  have hF : Finsupp.linearCombination (PowerSeries ℂ) e F = x := by
    rw [← hg, Finsupp.linearCombination_apply]
    refine (Finsupp.sum_mapRange_index fun i ↦ zero_smul (PowerSeries ℂ) (e i)).trans ?_
    rfl
  let G : ι →₀ PowerSeries ℂ := Finsupp.onFinset c.support
    (fun i ↦ (c i : PowerSeries ℂ) * s i) fun i hi ↦
    Finsupp.mem_support_iff.2 fun h0 ↦ hi (by simp [h0])
  have hG : Finsupp.linearCombination (PowerSeries ℂ) e G = x := by
    rw [← hc, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset G Finsupp.support_onFinset_subset _ (by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [G, mul_smul, Subring.smul_def]
  exact ⟨F, hF, fun i ↦ ⟨(g i).2, c i, (c i).2, by
    simpa [G] using DFunLike.congr_fun (he (hF.trans hG.symm)) i⟩⟩

/-- An integral term that, scaled, is a multiple of `(q; q)` in the middle lattice becomes such a
multiple in the integral part after multiplication by such a coefficient. -/
theorem exists_smul_eq_of_expansion_term (he' : LinearIndependent (PowerSeries ℂ) e')
    (hr : ∀ k, r k ∈ rootCyclotomicRing) {ν : ℕ} {t : RootPower a d n} {b c σ : PowerSeries ℂ}
    (hb : b ∈ parameterHom.range) (hc : c ∈ rootCyclotomicRing) (hbc : b = c * σ)
    (h1 : t ∈ parameterSpan e') (h2 : ∃ y ∈ dilatation e' r, σ • t = rootPochhammer ℂ ν • y) :
    ∃ z ∈ integralPart e' r, rootPochhammer ℂ ν • z = b • t := by
  obtain ⟨y, hy, hty⟩ := h2
  have e : rootPochhammer ℂ ν • c • y = b • t := by rw [smul_comm, ← hty, smul_smul, hbc]
  refine ⟨c • y, mem_integralPart_of_smul_mem he' hr (qPochhammer_T_two_ne_zero ν)
    ((dilatation e' r).smul_mem (⟨c, hc⟩ : rootCyclotomicRing) hy) ?_, e⟩
  rw [← rootPochhammer_eq_parameterHom, e]
  exact (parameterSpan e').smul_mem (⟨b, hb⟩ : ↥parameterHom.range) h1

end Canon.FormalQuantumGroup

end
