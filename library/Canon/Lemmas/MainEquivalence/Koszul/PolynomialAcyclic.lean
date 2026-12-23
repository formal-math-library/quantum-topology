import Canon.Lemmas.MainEquivalence.Koszul.PolynomialSymbols

/-!
# Low levels of polynomials

If in low levels the cocycles of operators on `M` are coboundaries, then so are those of the
operators on `M[t_i]` that differ from them by operators which lower the degree in the variables.
-/

noncomputable section

open MvPolynomialModule

namespace Koszul

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {F : ℤ → Submodule A M}
  {n : ℕ} {e : Fin n → ℤ} {f : Fin n → Module.End A M}
  {D : Fin n → Module.End A (MvPolynomialModule ι M)} {w : ι → ℕ}

/-- The coefficients of a coboundary. -/
theorem deriv_coeffs_add_apply (a : Finset (Fin n) → MvPolynomialModule ι M) (β : ι →₀ ℕ)
    (hD : ∀ t i, D i (a t) β = 0) (t : Finset (Fin n)) :
    deriv (fun i => coeffs (f i) + D i) a t β = deriv f (fun t => a t β) t := by
  rw [deriv_apply, deriv_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, LinearMap.add_apply, Finsupp.add_apply, coeffs_apply, hD, add_zero]

/-- **Low levels of polynomials** are acyclic. -/
theorem IsLowAcyclic.polynomial (h : IsLowAcyclic F e f)
    (hf : ∀ m i, ∀ x ∈ F (m + e i), f i x ∈ F m)
    (hD : ∀ m i, ∀ x ∈ polyLevel F w (m + e i), D i x ∈ polyLevel F w m)
    (hD' : ∀ i k x, (∀ β : ι →₀ ℕ, k < β.degree → x β = 0) → ∀ β : ι →₀ ℕ, k ≤ β.degree →
      D i x β = 0)
    (hfD : ∀ i j, Commute (coeffs (f i) + D i) (coeffs (f j) + D j)) :
    IsLowAcyclic (polyLevel F w) e fun i => coeffs (f i) + D i := by
  classical
  obtain ⟨q, hq⟩ := h
  refine ⟨q, fun m hm => ?_⟩
  have key (k : ℕ) : ∀ a ∈ level (polyLevel F w) e m, deriv (fun i => coeffs (f i) + D i) a = 0 →
      (∀ t, ∀ β : ι →₀ ℕ, k ≤ β.degree → a t β = 0) →
        ∃ c ∈ level (polyLevel F w) e m, deriv (fun i => coeffs (f i) + D i) c = a := by
    induction k with
    | zero =>
      intro a _ _ h0
      refine ⟨0, zero_mem _, (map_zero _).trans (funext fun t => Finsupp.ext fun β => ?_)⟩
      exact (h0 t β (Nat.zero_le _)).symm
    | succ k ih =>
      intro a ha h0 hk
      have h1 (β : ι →₀ ℕ) : ∃ c ∈ level F e (m - Finsupp.weight w β),
          β.degree = k → deriv f c = fun t => a t β := by
        by_cases hβ : β.degree = k
        · obtain ⟨c, hc, hc'⟩ := hq (m - Finsupp.weight w β) (by omega) (fun t => a t β)
            (mem_level.2 fun t => by
              convert mem_polyLevel.1 (mem_level.1 ha t) β using 2
              ring) (funext fun t => by
              rw [← deriv_coeffs_add_apply a β fun t i => hD' i k _ (hk t) β hβ.ge, h0]
              rfl)
          exact ⟨c, hc, fun _ => hc'⟩
        · exact ⟨0, zero_mem _, fun h => absurd h hβ⟩
      choose c hc hc' using h1
      let s := (Finset.univ.biUnion fun t => (a t).support).filter fun β => β.degree = k
      let C (t : Finset (Fin n)) : MvPolynomialModule ι M := ∑ β ∈ s, Finsupp.single β (c β t)
      have hC (t : Finset (Fin n)) (β : ι →₀ ℕ) : C t β = if β ∈ s then c β t else 0 := by
        simp only [C, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
      have hC1 : C ∈ level (polyLevel F w) e m := mem_level.2 fun t => mem_polyLevel.2 fun β => by
        rw [hC]
        split_ifs
        · convert mem_level.1 (hc β) t using 2
          ring
        · exact zero_mem _
      have hC2 (t : Finset (Fin n)) (β : ι →₀ ℕ) (hβ : k ≤ β.degree) :
          deriv (fun i => coeffs (f i) + D i) C t β = a t β := by
        rw [deriv_coeffs_add_apply C β fun t i => hD' i k _ (fun γ hγ => ?_) β hβ]
        · by_cases hs : β ∈ s
          · simp only [hC, if_pos hs]
            exact congrFun (hc' β (Finset.mem_filter.1 hs).2) t
          · simp only [hC, if_neg hs]
            refine (congrFun (map_zero (deriv f)) t).trans (Eq.symm ?_)
            by_contra h1
            obtain hβ | hβ := hβ.eq_or_lt
            · exact hs (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
                ⟨t, Finset.mem_univ t, Finsupp.mem_support_iff.2 h1⟩, hβ.symm⟩)
            · exact h1 (hk t β hβ)
        · rw [hC, if_neg fun h : γ ∈ s => hγ.ne' (Finset.mem_filter.1 h).2]
      obtain ⟨c', hc1, hc2⟩ := ih (a - deriv (fun i => coeffs (f i) + D i) C)
        (sub_mem ha (deriv_mem_level (fun m i x hx => add_mem (mem_polyLevel.2 fun β => by
          rw [coeffs_apply]
          refine hf _ i _ ?_
          convert mem_polyLevel.1 hx β using 2
          ring) (hD m i x hx)) hC1))
        (by rw [map_sub, h0, deriv_deriv hfD, sub_zero]) fun t β hβ => by
          rw [Pi.sub_apply, Finsupp.sub_apply, hC2 t β hβ, sub_self]
      exact ⟨c' + C, add_mem hc1 hC1, by rw [map_add, hc2, sub_add_cancel]⟩
  intro a ha h0
  refine key ((Finset.univ.biUnion fun t => (a t).support).sup Finsupp.degree + 1) a ha h0
    fun t β hβ => ?_
  by_contra h1
  have h2 := Finset.le_sup (f := Finsupp.degree) (Finset.mem_biUnion (t := fun t => (a t).support).2
    ⟨t, Finset.mem_univ t, Finsupp.mem_support_iff.2 h1⟩)
  omega

end Koszul

end
