import Canon.Lemmas.VonNeumann.CornerIdeal

/-!
# Small projections in a factor of type II₁

A factor of type II₁ has nonzero projections of arbitrarily small trace. Otherwise the identity
would be a finite sum of minimal projections, the corners between two of them would have
dimension at most one, and the factor would be finite-dimensional.

## Main statements

* `VonNeumannAlgebra.exists_smul_eq_of_minimal_of_minimal`: for minimal projections `p`, `p'` of a
  von Neumann algebra `N` with a trace, any two elements of `p N p'` are proportional.
* `VonNeumannAlgebra.finiteDimensional_of_forall_le_trace`: a von Neumann algebra with a trace
  that is bounded below on the nonzero projections is finite-dimensional.
* `VonNeumannAlgebra.IsIIOneFactor.exists_isStarProjection_trace_lt`: a factor of type II₁ has a
  nonzero projection of trace less than any given `ε > 0`.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- **The corner between two minimal projections has dimension at most one.** Let `p` and `p'` be
nonzero projections of a von Neumann algebra `N` with a trace, each dominating no projection of
`N` besides zero and itself. If `x` and `y` lie in `p N p'` and `x ≠ 0`, then `y` is a multiple
of `x`. -/
theorem exists_smul_eq_of_minimal_of_minimal (hτ : N.IsTrace τ) {p p' : H →L[ℂ] H}
    (hpN : p ∈ N) (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (hmin : ∀ f ∈ N, IsStarProjection f → p * f = f → f = 0 ∨ f = p)
    (hp'N : p' ∈ N) (hp' : IsStarProjection p') (hp'0 : p' ≠ 0)
    (hmin' : ∀ f ∈ N, IsStarProjection f → p' * f = f → f = 0 ∨ f = p')
    {x y : H →L[ℂ] H} (hx : x ∈ N) (hy : y ∈ N) (hpx : p * x * p' = x) (hpy : p * y * p' = y)
    (hx0 : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hp'p' : p' * p' = p' := hp'.isIdempotentElem.eq
  have hxp' : x * p' = x := by
    calc x * p' = p * x * (p' * p') := by rw [← mul_assoc, hpx]
      _ = x := by rw [hp'p', hpx]
  have hpx' : p * x = x := by
    calc p * x = p * p * x * p' := by rw [mul_assoc p p x, mul_assoc p (p * x) p', hpx]
      _ = x := by rw [hpp, hpx]
  have hyp' : y * p' = y := by
    calc y * p' = p * y * (p' * p') := by rw [← mul_assoc, hpy]
      _ = y := by rw [hp'p', hpy]
  have hpy' : p * y = y := by
    calc p * y = p * p * y * p' := by rw [mul_assoc p p y, mul_assoc p (p * y) p', hpy]
      _ = y := by rw [hpp, hpy]
  have hsx' : p' * star x = star x := by
    have h := congrArg star hxp'
    rwa [star_mul, hp'.isSelfAdjoint.star_eq] at h
  have hsx : star x * p = star x := by
    have h := congrArg star hpx'
    rwa [star_mul, hp.isSelfAdjoint.star_eq] at h
  obtain ⟨l, hl⟩ := exists_smul_eq_of_minimal (le_refl N) hτ hp'N hp' hp'0 hmin'
    (mul_mem (star_mem hx) hx)
  have hxx : star x * x = l • p' := by
    rw [← hl]
    calc star x * x = p' * star x * (x * p') := by rw [hsx', hxp']
      _ = p' * (star x * x) * p' := by simp only [mul_assoc]
  have hl0 : l ≠ 0 := by
    intro h
    rw [h, zero_smul] at hxx
    exact hx0 (CStarRing.star_mul_self_eq_zero_iff x |>.1 hxx)
  obtain ⟨ν, hν⟩ := exists_smul_eq_of_minimal (le_refl N) hτ hpN hp hp0 hmin
    (mul_mem hy (star_mem hx))
  have hyx : y * star x = ν • p := by
    rw [← hν]
    calc y * star x = p * y * (star x * p) := by rw [hpy', hsx]
      _ = p * (y * star x) * p := by simp only [mul_assoc]
  have hkey : l • y = ν • x := by
    calc l • y = y * (l • p') := by rw [mul_smul_comm, hyp']
      _ = y * star x * x := by rw [← hxx, mul_assoc]
      _ = ν • x := by rw [hyx, smul_mul_assoc, hpx']
  refine ⟨l⁻¹ * ν, ?_⟩
  rw [mul_smul, ← hkey, smul_smul, inv_mul_cancel₀ hl0, one_smul]

/-- **A trace bounded below on projections forces finite dimension.** If a trace of a von Neumann
algebra `N` takes values at least `ε > 0` on all nonzero projections of `N`, then `N` is
finite-dimensional: the identity is a finite sum of minimal projections and the corners between
them have dimension at most one. -/
theorem finiteDimensional_of_forall_le_trace (hτ : N.IsTrace τ) {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ q ∈ N, IsStarProjection q → q ≠ 0 → ε ≤ (τ q).re) :
    FiniteDimensional ℂ N.toStarSubalgebra := by
  classical
  obtain ⟨S, hS, -, hSsum⟩ := exists_finset_minimal_projections N (fun x => (τ x).re) hε
    (fun e he f hf _ _ _ => by rw [hτ.map_add he hf, Complex.add_re]) (one_mem N)
    (IsStarProjection.one _) (fun e he hpe _ he0 => hbound e he hpe he0)
  have hgen : ∀ p ∈ S, ∀ p' ∈ S, ∃ g : H →L[ℂ] H, ∀ a ∈ N, ∃ c : ℂ, p * a * p' = c • g := by
    intro p hp p' hp'
    obtain ⟨hpN, hpp, hp0, hmin⟩ := hS p hp
    obtain ⟨hp'N, hpp', hp'0, hmin'⟩ := hS p' hp'
    have hcorner : ∀ a : H →L[ℂ] H, p * (p * a * p') * p' = p * a * p' := by
      intro a
      calc p * (p * a * p') * p' = p * p * a * (p' * p') := by simp only [mul_assoc]
        _ = p * a * p' := by rw [hpp.isIdempotentElem.eq, hpp'.isIdempotentElem.eq]
    by_cases hex : ∃ a ∈ N, p * a * p' ≠ 0
    · obtain ⟨a, ha, ha0⟩ := hex
      exact ⟨p * a * p', fun b hb => exists_smul_eq_of_minimal_of_minimal hτ hpN hpp hp0 hmin
        hp'N hpp' hp'0 hmin' (mul_mem (mul_mem hpN ha) hp'N) (mul_mem (mul_mem hpN hb) hp'N)
        (hcorner a) (hcorner b) ha0⟩
    · push Not at hex
      exact ⟨0, fun a ha => ⟨0, by rw [hex a ha, smul_zero]⟩⟩
  choose! g hg using hgen
  set T : Finset (H →L[ℂ] H) := (S ×ˢ S).image fun q => g q.1 q.2 with hT
  have hle : N.toStarSubalgebra.toSubalgebra.toSubmodule ≤
      Submodule.span ℂ (T : Set (H →L[ℂ] H)) := by
    intro a ha
    have ha' : a ∈ N := ha
    have hdecomp : a = ∑ p ∈ S, ∑ p' ∈ S, p * a * p' := by
      calc a = (∑ p ∈ S, p) * a * (∑ p' ∈ S, p') := by rw [hSsum, one_mul, mul_one]
        _ = ∑ p ∈ S, ∑ p' ∈ S, p * a * p' := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    rw [hdecomp]
    refine Submodule.sum_mem _ fun p hp => Submodule.sum_mem _ fun p' hp' => ?_
    obtain ⟨c, hc⟩ := hg p hp p' hp' a ha'
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_image.2 ⟨(p, p'), Finset.mem_product.2 ⟨hp, hp'⟩, rfl⟩)))
  have : FiniteDimensional ℂ (Submodule.span ℂ (T : Set (H →L[ℂ] H))) :=
    FiniteDimensional.span_finset ℂ T
  exact Submodule.finiteDimensional_of_le hle

/-- **Small projections.** A factor of type II₁ with trace `τ` has, for every `ε > 0`, a nonzero
projection `q` with `τ q < ε`. -/
theorem IsIIOneFactor.exists_isStarProjection_trace_lt (hN : N.IsIIOneFactor)
    (hτ : N.IsTrace τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ N, IsStarProjection q ∧ q ≠ 0 ∧ (τ q).re < ε := by
  by_contra hcon
  push Not at hcon
  exact hN.2.1 (finiteDimensional_of_forall_le_trace hτ hε hcon)

end VonNeumannAlgebra
