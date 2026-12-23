import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Matrix units of a finite-dimensional star-algebra of operators

A finite-dimensional star-subalgebra `A` of the bounded operators on a Hilbert space is a direct
sum of full matrix algebras. This file proves it in the flat form used for the uniqueness of the
hyperfinite factor of type II₁: `A` is spanned by generalised matrix units `e i j` indexed by one
finite set, and an equivalence relation on the indices records the blocks.

The proof is the classical one. A self-adjoint element of `A` has finite spectrum, so its
spectral projections are given by the continuous functional calculus and lie in `A`; hence the
corner `p A p` of a minimal projection `p` is the scalars. The identity is a finite orthogonal
sum of minimal projections (induction on the dimension of the corner), two of them lie in the
same block when the corner between them is nonzero, and then that corner is spanned by a
partial isometry.

## Main statements

* `VonNeumannAlgebra.exists_smul_eq_of_minimal_of_finiteDimensional`: the corner of a minimal
  projection is the scalars.
* `VonNeumannAlgebra.exists_finset_minimal_projections_of_finiteDimensional`: the identity is a
  finite orthogonal sum of minimal projections.
* `VonNeumannAlgebra.exists_partialIsometry_of_minimal`: a nonzero corner between two minimal
  projections contains a partial isometry between them.
* `VonNeumannAlgebra.exists_matrixUnits_of_finiteDimensional`: generalised matrix units.
-/

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Spectral

variable (A : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ A]

/-- A finite-dimensional star-subalgebra of operators is closed in the norm topology. -/
theorem isClosed_coe_of_finiteDimensional : IsClosed (A : Set (H →L[ℂ] H)) := by
  have h : FiniteDimensional ℂ A.toSubalgebra.toSubmodule := ‹FiniteDimensional ℂ A›
  exact A.toSubalgebra.toSubmodule.closed_of_finiteDimensional

/-- An operator in a finite-dimensional star-subalgebra has finite real spectrum. -/
theorem finite_spectrum_of_mem {w : H →L[ℂ] H} (hw : w ∈ A) : (spectrum ℝ w).Finite := by
  have hint : IsIntegral ℂ w :=
    (Algebra.IsIntegral.isIntegral (R := ℂ) (⟨w, hw⟩ : A)).map A.subtype
  have hq : minpoly ℂ w ≠ 0 := minpoly.ne_zero hint
  have hfin : (spectrum ℂ w).Finite := by
    refine (minpoly ℂ w).roots.toFinset.finite_toSet.subset fun z hz => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot]
    have h1 : Polynomial.eval z (minpoly ℂ w) ∈ spectrum ℂ (Polynomial.aeval w (minpoly ℂ w)) :=
      spectrum.subset_polynomial_aeval w _ ⟨z, hz, rfl⟩
    rw [minpoly.aeval] at h1
    by_contra hne
    exact (spectrum.mem_iff.1 h1) (by simpa using (IsUnit.mk0 _ hne).map (algebraMap ℂ _))
  rw [← spectrum.preimage_algebraMap ℂ]
  exact hfin.preimage (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn

/-- A self-adjoint operator in the corner of a minimal projection of a finite-dimensional
star-subalgebra is a real multiple of the projection. -/
theorem exists_real_smul_eq_of_minimal {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (hmin : ∀ f ∈ A, IsStarProjection f → p * f = f → f = 0 ∨ f = p) {w : H →L[ℂ] H}
    (hw : w ∈ A) (hwsa : IsSelfAdjoint w) (hpw : p * w = w) :
    ∃ l : ℝ, w = (l : ℂ) • p := by
  have hwp : w * p = w := by
    have := congrArg star hpw
    rwa [star_mul, hwsa.star_eq, hp.isSelfAdjoint.star_eq] at this
  by_cases hex : ∃ l ∈ spectrum ℝ w, l ≠ 0
  · obtain ⟨l, hl, hl0⟩ := hex
    have hfin := finite_spectrum_of_mem A hw
    set f : ℝ → ℝ := fun x => if x = l then 1 else 0 with hf
    have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ w) := fun g => hfin.continuousOn g
    set e : H →L[ℂ] H := cfc f w with he
    have heA : e ∈ A := by
      have := isClosed_coe_of_finiteDimensional A
      exact cfc_mem (𝕜 := ℝ) f hw
    have hee : e * e = e := by
      rw [he, ← cfc_mul f f w (hcont f) (hcont f)]
      exact cfc_congr fun x _ => by simp only [hf]; split_ifs <;> simp
    have hesa : IsSelfAdjoint e := cfc_predicate f w
    have hwe : w * e = l • e := by
      have h1 : w * e = cfc (fun x : ℝ => id x * f x) w := by
        rw [cfc_mul id f w (hcont id) (hcont f), cfc_id ℝ w]
      rw [h1, he, ← cfc_smul l f w (hcont f)]
      exact cfc_congr fun x _ => by simp only [hf, id]; split_ifs with h <;> simp [h]
    have he0 : e ≠ 0 := by
      intro h0
      have h2 : cfc f w = cfc (0 : ℝ → ℝ) w := by rw [← he, h0, cfc_zero]
      have h3 := eqOn_of_cfc_eq_cfc h2 (hcont f) (hcont 0) hwsa hl
      simp [hf] at h3
    have hpe : p * e = e := by
      have h1 : e = l⁻¹ • (w * e) := by rw [hwe, smul_smul, inv_mul_cancel₀ hl0, one_smul]
      rw [h1, mul_smul_comm, ← mul_assoc, hpw]
    have hep : e = p := (hmin e heA ⟨hee, hesa⟩ hpe).resolve_left he0
    refine ⟨l, ?_⟩
    calc w = w * e := by rw [hep, hwp]
      _ = l • e := hwe
      _ = (l : ℂ) • p := by rw [hep, Complex.coe_smul]
  · push Not at hex
    refine ⟨0, ?_⟩
    have h1 : w = cfc (id : ℝ → ℝ) w := (cfc_id ℝ w).symm
    have h2 : cfc (id : ℝ → ℝ) w = cfc (0 : ℝ → ℝ) w := cfc_congr fun x hx => by simp [hex x hx]
    rw [h1, h2, cfc_zero]
    simp

/-- **The corner of a minimal projection is the scalars.** If `p` is a projection of a
finite-dimensional star-subalgebra `A` of operators that dominates no projection of `A` besides
zero and itself, then `p * c * p` is a multiple of `p` for every `c` in `A`. -/
theorem exists_smul_eq_of_minimal_of_finiteDimensional {p : H →L[ℂ] H} (hpA : p ∈ A)
    (hp : IsStarProjection p)
    (hmin : ∀ f ∈ A, IsStarProjection f → p * f = f → f = 0 ∨ f = p) {c : H →L[ℂ] H}
    (hc : c ∈ A) : ∃ z : ℂ, p * c * p = z • p := by
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  set c' : H →L[ℂ] H := p * c * p with hc'
  have hc'A : c' ∈ A := mul_mem (mul_mem hpA hc) hpA
  have hpc' : p * c' = c' := by rw [hc', ← mul_assoc, ← mul_assoc, hpp]
  have hpsc' : p * star c' = star c' := by
    simp only [hc', star_mul, hps, ← mul_assoc, hpp]
  have hh : IsSelfAdjoint (c' + star c') := by
    rw [IsSelfAdjoint, star_add, star_star, add_comm]
  have hk : IsSelfAdjoint (Complex.I • (star c' - c')) := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub]
  obtain ⟨l₁, hl₁⟩ := exists_real_smul_eq_of_minimal A hp hmin (add_mem hc'A (star_mem hc'A)) hh
    (by rw [mul_add, hpc', hpsc'])
  obtain ⟨l₂, hl₂⟩ := exists_real_smul_eq_of_minimal A hp hmin
    (A.smul_mem (sub_mem (star_mem hc'A) hc'A) Complex.I) hk
    (by rw [mul_smul_comm, mul_sub, hpc', hpsc'])
  refine ⟨((l₁ : ℂ) + Complex.I * l₂) / 2, ?_⟩
  have h2 : (2 : ℂ) • c' = (c' + star c') + Complex.I • (Complex.I • (star c' - c')) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, two_smul]
    abel
  have h3 : c' = (2 : ℂ)⁻¹ • ((2 : ℂ) • c') := by
    rw [smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]
  rw [h3, h2, hl₁, hl₂, smul_smul, ← add_smul, smul_smul]
  congr 1
  ring

/-- The corner `f A f` of a projection `f` strictly below a projection `P` of a
finite-dimensional star-subalgebra `A` has smaller dimension than the corner `P A P`. -/
theorem finrank_corner_lt {P f : H →L[ℂ] H} (hP : IsStarProjection P) (hfA : f ∈ A) (hf : IsStarProjection f) (hPf : P * f = f) (hne : f ≠ P) :
    Module.finrank ℂ (A.toSubalgebra.toSubmodule.map
        ((LinearMap.mulLeft ℂ f).comp (LinearMap.mulRight ℂ f))) <
      Module.finrank ℂ (A.toSubalgebra.toSubmodule.map
        ((LinearMap.mulLeft ℂ P).comp (LinearMap.mulRight ℂ P))) := by
  have hfin : FiniteDimensional ℂ A.toSubalgebra.toSubmodule := ‹FiniteDimensional ℂ A›
  have hfP : f * P = f := by
    have := congrArg star hPf
    rwa [star_mul, hf.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] at this
  apply Submodule.finrank_lt_finrank_of_lt
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, P, ?_, ?_⟩
  · rintro x ⟨a, ha, rfl⟩
    have ha' : a ∈ A := ha
    refine ⟨f * a * f, show f * a * f ∈ A from mul_mem (mul_mem hfA ha') hfA, ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      mul_assoc]
    rw [hfP, ← mul_assoc, hPf]
  · refine ⟨1, show (1 : H →L[ℂ] H) ∈ A from one_mem A, ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, one_mul]
    exact hP.isIdempotentElem.eq
  · rintro ⟨a, -, ha⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at ha
    apply hne
    calc f = f * P := hfP.symm
      _ = f * (f * (a * f)) := by rw [ha]
      _ = f * (a * f) := by rw [← mul_assoc, hf.isIdempotentElem.eq]
      _ = P := ha

/-- **Finite decomposition into minimal projections.** The identity of a finite-dimensional
star-subalgebra `A` of operators is the sum of a finite set of pairwise orthogonal nonzero
projections of `A` that are minimal: they dominate no projection of `A` besides zero and
themselves. -/
theorem exists_finset_minimal_projections_of_finiteDimensional :
    ∃ S : Finset (H →L[ℂ] H),
      (∀ p ∈ S, p ∈ A ∧ IsStarProjection p ∧ p ≠ 0 ∧
        ∀ f ∈ A, IsStarProjection f → p * f = f → f = 0 ∨ f = p) ∧
      (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → p * p' = 0) ∧ ∑ p ∈ S, p = 1 := by
  classical
  have key : ∀ n : ℕ, ∀ P ∈ A, IsStarProjection P →
      Module.finrank ℂ (A.toSubalgebra.toSubmodule.map
        ((LinearMap.mulLeft ℂ P).comp (LinearMap.mulRight ℂ P))) < n →
      ∃ S : Finset (H →L[ℂ] H),
        (∀ p ∈ S, p ∈ A ∧ IsStarProjection p ∧ p ≠ 0 ∧
          ∀ f ∈ A, IsStarProjection f → p * f = f → f = 0 ∨ f = p) ∧
        (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → p * p' = 0) ∧ ∑ p ∈ S, p = P := by
    intro n
    induction n with
    | zero => intro P _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro P hPA hP hdim
      by_cases hP0 : P = 0
      · exact ⟨∅, by simp, by simp, by simp [hP0]⟩
      by_cases hmin : ∀ f ∈ A, IsStarProjection f → P * f = f → f = 0 ∨ f = P
      · refine ⟨{P}, fun p hp => ?_, fun p hp p' hp' hne => ?_, by simp⟩
        · rw [Finset.mem_singleton] at hp
          subst hp
          exact ⟨hPA, hP, hP0, hmin⟩
        · rw [Finset.mem_singleton] at hp hp'
          exact absurd (hp.trans hp'.symm) hne
      push Not at hmin
      obtain ⟨f, hfA, hf, hPf, hf0, hfP⟩ := hmin
      have hfP' : f * P = f := by
        have := congrArg star hPf
        rwa [star_mul, hf.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] at this
      have hg : IsStarProjection (P - f) := hf.sub_of_mul_eq_right hP hPf
      have hgA : P - f ∈ A := sub_mem hPA hfA
      have hPg : P * (P - f) = P - f := by rw [mul_sub, hP.isIdempotentElem.eq, hPf]
      have hgP : P - f ≠ P := fun h => hf0 (by simpa using h)
      have hfg : f * (P - f) = 0 := by rw [mul_sub, hfP', hf.isIdempotentElem.eq, sub_self]
      obtain ⟨S₁, hS₁, ho₁, hs₁⟩ := ih f hfA hf
        (lt_of_lt_of_le (finrank_corner_lt A hP hfA hf hPf hfP) (Nat.lt_succ_iff.1 hdim))
      obtain ⟨S₂, hS₂, ho₂, hs₂⟩ := ih (P - f) hgA hg
        (lt_of_lt_of_le (finrank_corner_lt A hP hgA hg hPg hgP) (Nat.lt_succ_iff.1 hdim))
      -- the members of an orthogonal family of projections lie under its sum
      have hunder : ∀ (S : Finset (H →L[ℂ] H)) (e : H →L[ℂ] H),
          (∀ p ∈ S, IsStarProjection p) → (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → p * p' = 0) →
          ∑ p ∈ S, p = e → ∀ p ∈ S, p * e = p ∧ e * p = p := by
        intro S e hproj ho hs p hp
        constructor
        · rw [← hs, Finset.mul_sum, Finset.sum_eq_single p
            (fun p' hp' hne => ho p hp p' hp' (Ne.symm hne)) (fun h => absurd hp h)]
          exact (hproj p hp).isIdempotentElem.eq
        · rw [← hs, Finset.sum_mul, Finset.sum_eq_single p
            (fun p' hp' hne => ho p' hp' p hp hne) (fun h => absurd hp h)]
          exact (hproj p hp).isIdempotentElem.eq
      have hu₁ := hunder S₁ f (fun p hp => (hS₁ p hp).2.1) ho₁ hs₁
      have hu₂ := hunder S₂ (P - f) (fun p hp => (hS₂ p hp).2.1) ho₂ hs₂
      have hcross : ∀ p ∈ S₁, ∀ p' ∈ S₂, p * p' = 0 ∧ p' * p = 0 := by
        intro p hp p' hp'
        constructor
        · rw [← (hu₁ p hp).1, ← (hu₂ p' hp').2, mul_assoc, ← mul_assoc f, hfg, zero_mul, mul_zero]
        · have hgf : (P - f) * f = 0 := by
            rw [sub_mul, hPf, hf.isIdempotentElem.eq, sub_self]
          rw [← (hu₂ p' hp').1, ← (hu₁ p hp).2, mul_assoc, ← mul_assoc (P - f), hgf, zero_mul,
            mul_zero]
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro p hp hp'
        have h3 := (hcross p hp p hp').1
        rw [(hS₁ p hp).2.1.isIdempotentElem.eq] at h3
        exact (hS₁ p hp).2.2.1 h3
      refine ⟨S₁ ∪ S₂, fun p hp => ?_, fun p hp p' hp' hne => ?_, ?_⟩
      · rcases Finset.mem_union.1 hp with h | h
        · exact hS₁ p h
        · exact hS₂ p h
      · rcases Finset.mem_union.1 hp with h | h <;> rcases Finset.mem_union.1 hp' with h' | h'
        · exact ho₁ p h p' h' hne
        · exact (hcross p h p' h').1
        · exact (hcross p' h' p h).2
        · exact ho₂ p h p' h' hne
      · rw [Finset.sum_union hdisj, hs₁, hs₂, add_sub_cancel]
  exact key _ 1 (one_mem A) (IsStarProjection.one _) (Nat.lt_succ_self _)

/-- **Partial isometries between minimal projections.** Let `p` and `p'` be minimal projections
of a finite-dimensional star-subalgebra `A` of operators. If the corner `p A p'` contains a
nonzero operator, then it contains a partial isometry `u` with `u u⋆ = p` and `u⋆ u = p'`. -/
theorem exists_partialIsometry_of_minimal {p p' : H →L[ℂ] H} (hpA : p ∈ A)
    (hp : IsStarProjection p)
    (hmin : ∀ f ∈ A, IsStarProjection f → p * f = f → f = 0 ∨ f = p) (hp'A : p' ∈ A)
    (hp' : IsStarProjection p')
    (hmin' : ∀ f ∈ A, IsStarProjection f → p' * f = f → f = 0 ∨ f = p') {x : H →L[ℂ] H}
    (hx : x ∈ A) (hpx : p * x = x) (hxp' : x * p' = x) (hx0 : x ≠ 0) :
    ∃ u ∈ A, p * u = u ∧ u * p' = u ∧ u * star u = p ∧ star u * u = p' := by
  have hsxp : star x * p = star x := by
    have := congrArg star hpx
    rwa [star_mul, hp.isSelfAdjoint.star_eq] at this
  have hp'sx : p' * star x = star x := by
    have := congrArg star hxp'
    rwa [star_mul, hp'.isSelfAdjoint.star_eq] at this
  obtain ⟨z, hz⟩ := exists_smul_eq_of_minimal_of_finiteDimensional A hp'A hp' hmin'
    (mul_mem (star_mem hx) hx)
  have hz' : star x * x = z • p' := by
    rw [← hz, mul_assoc, mul_assoc, hxp', ← mul_assoc, hp'sx]
  obtain ⟨ν, hν⟩ := exists_smul_eq_of_minimal_of_finiteDimensional A hpA hp hmin
    (mul_mem hx (star_mem hx))
  have hν' : x * star x = ν • p := by
    rw [← hν, mul_assoc, mul_assoc, hsxp, ← mul_assoc, hpx]
  -- the two scalars agree
  have hzν : ν = z := by
    have h1 : z • x = ν • x := by
      calc z • x = x * (z • p') := by rw [mul_smul_comm, hxp']
        _ = x * star x * x := by rw [← hz', mul_assoc]
        _ = ν • x := by rw [hν', smul_mul_assoc, hpx]
    by_contra hne
    have h2 : (ν - z) • x = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h | h
    · exact hne (sub_eq_zero.1 h)
    · exact hx0 h
  -- and are a positive real number
  obtain ⟨η, hη⟩ : ∃ η : H, x η ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (ContinuousLinearMap.ext fun η => by simpa using hcon η)
  set ξ : H := p' η with hξ
  have hxξ : x ξ = x η := by rw [hξ, ← mul_apply_eq_comp, hxp']
  have hξ0 : ξ ≠ 0 := fun h => hη (by rw [← hxξ, h, map_zero])
  have hp'ξ : p' ξ = ξ := by
    rw [hξ, ← mul_apply_eq_comp, hp'.isIdempotentElem.eq]
  have hinner : (starRingEnd ℂ) z * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((‖x ξ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : inner ℂ ((star x * x) ξ) ξ = inner ℂ (x ξ) (x ξ) := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    rw [hz', smul_apply, hp'ξ, inner_smul_left, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  set t : ℝ := ‖x ξ‖ ^ 2 / ‖ξ‖ ^ 2 with ht
  have hnξ : 0 < ‖ξ‖ ^ 2 := by positivity
  have hnx : 0 < ‖x ξ‖ ^ 2 := by
    have : x ξ ≠ 0 := by rwa [hxξ]
    positivity
  have ht0 : 0 < t := div_pos hnx hnξ
  have hzt : z = (t : ℂ) := by
    have h2 : (starRingEnd ℂ) z = (t : ℂ) := by
      rw [ht]
      push_cast
      rw [eq_div_iff (by exact_mod_cast hnξ.ne')]
      exact_mod_cast hinner
    have h3 := congrArg (starRingEnd ℂ) h2
    rwa [Complex.conj_conj, Complex.conj_ofReal] at h3
  set s : ℝ := (Real.sqrt t)⁻¹ with hs
  have hss : (s : ℂ) * (s : ℂ) * (t : ℂ) = 1 := by
    have h4 : s * s * t = 1 := by
      rw [hs, ← mul_inv, Real.mul_self_sqrt ht0.le, inv_mul_cancel₀ ht0.ne']
    exact_mod_cast h4
  refine ⟨(s : ℂ) • x, A.smul_mem hx _, ?_, ?_, ?_, ?_⟩
  · rw [mul_smul_comm, hpx]
  · rw [smul_mul_assoc, hxp']
  · rw [star_smul, smul_mul_smul_comm, hν', hzν, hzt, smul_smul, Complex.star_def,
      Complex.conj_ofReal, hss, one_smul]
  · rw [star_smul, smul_mul_smul_comm, hz', hzt, smul_smul, Complex.star_def,
      Complex.conj_ofReal, mul_comm (s : ℂ) (s : ℂ), hss, one_smul]

end Spectral

/-- **Generalised matrix units of a finite-dimensional star-algebra of operators.** A
finite-dimensional star-subalgebra `A` of operators on a Hilbert space is spanned by a system
`e i j` of generalised matrix units: there is an equivalence relation `r` on the finite index
set (the blocks) such that `e i j` is nonzero exactly when `r i j`, the units multiply as matrix
units inside a block, `(e i j)⋆ = e j i`, and the diagonal units add up to the identity. -/
theorem exists_matrixUnits_of_finiteDimensional (A : StarSubalgebra ℂ (H →L[ℂ] H))
    [FiniteDimensional ℂ A] :
    ∃ (n : ℕ) (r : Fin n → Fin n → Prop) (e : Fin n → Fin n → H →L[ℂ] H), Equivalence r ∧
      (∀ i j, e i j ∈ A) ∧ (∀ i j, ¬ r i j → e i j = 0) ∧ (∀ i j, r i j → e i j ≠ 0) ∧
      (∀ i j l, r i j → r j l → e i j * e j l = e i l) ∧
      (∀ i j k l, j ≠ k → e i j * e k l = 0) ∧
      (∀ i j, star (e i j) = e j i) ∧ ∑ i, e i i = 1 ∧ ∀ a ∈ A, a ∈ unitsSpan e := by
  classical
  obtain ⟨S, hS, horth, hsum⟩ := exists_finset_minimal_projections_of_finiteDimensional A
  -- enumerate the minimal projections
  let q : Fin S.card → H →L[ℂ] H := fun i => (S.equivFin.symm i : H →L[ℂ] H)
  have hqS : ∀ i, q i ∈ S := fun i => (S.equivFin.symm i).2
  have hqinj : Function.Injective q := fun i j h => S.equivFin.symm.injective (Subtype.ext h)
  have hqsum : ∑ i, q i = 1 := by
    rw [← hsum, ← Finset.sum_coe_sort S]
    exact Equiv.sum_comp S.equivFin.symm fun x : S => (x : H →L[ℂ] H)
  have hqA : ∀ i, q i ∈ A := fun i => (hS _ (hqS i)).1
  have hqp : ∀ i, IsStarProjection (q i) := fun i => (hS _ (hqS i)).2.1
  have hq0 : ∀ i, q i ≠ 0 := fun i => (hS _ (hqS i)).2.2.1
  have hqmin : ∀ i, ∀ f ∈ A, IsStarProjection f → q i * f = f → f = 0 ∨ f = q i :=
    fun i => (hS _ (hqS i)).2.2.2
  have hqorth : ∀ i j, i ≠ j → q i * q j = 0 :=
    fun i j hij => horth _ (hqS i) _ (hqS j) fun h => hij (hqinj h)
  have hqq : ∀ i, q i * q i = q i := fun i => (hqp i).isIdempotentElem.eq
  have hqs : ∀ i, star (q i) = q i := fun i => (hqp i).isSelfAdjoint.star_eq
  have hqq' : ∀ i (x : H →L[ℂ] H), q i * (q i * x) = q i * x := fun i x => by
    rw [← mul_assoc, hqq]
  -- two minimal projections are in the same block when the corner between them is nonzero
  let r : Fin S.card → Fin S.card → Prop := fun i j => ∃ a ∈ A, q i * a * q j ≠ 0
  have hrefl : ∀ i, r i i := fun i => ⟨1, one_mem A, by rw [mul_one, hqq]; exact hq0 i⟩
  have hsymm : ∀ {i j}, r i j → r j i := by
    rintro i j ⟨a, ha, h⟩
    refine ⟨star a, star_mem ha, fun h0 => h ?_⟩
    have := congrArg star h0
    rwa [star_mul, star_mul, star_star, hqs, hqs, star_zero, ← mul_assoc] at this
  have htrans : ∀ {i j k}, r i j → r j k → r i k := by
    rintro i j k ⟨a, ha, hx0⟩ ⟨b, hb, hy0⟩
    refine ⟨a * q j * b, mul_mem (mul_mem ha (hqA j)) hb, fun h0 => ?_⟩
    have hxA : q i * a * q j ∈ A := mul_mem (mul_mem (hqA i) ha) (hqA j)
    obtain ⟨z, hz⟩ := exists_smul_eq_of_minimal_of_finiteDimensional A (hqA j) (hqp j) (hqmin j)
      (mul_mem (star_mem hxA) hxA)
    have h1 : star (q i * a * q j) * (q i * a * q j) = z • q j := by
      rw [← hz]
      simp only [star_mul, hqs, mul_assoc, hqq, hqq']
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_smul] at h1
      exact hx0 ((CStarRing.star_mul_self_eq_zero_iff _).1 h1)
    have h2 : q i * a * q j * (q j * b * q k) = 0 := by
      rw [← h0]
      simp only [mul_assoc, hqq']
    have h3 : z • (q j * b * q k) = 0 := by
      calc z • (q j * b * q k) = z • q j * (q j * b * q k) := by
            rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, hqq]
        _ = star (q i * a * q j) * (q i * a * q j * (q j * b * q k)) := by rw [← h1, mul_assoc]
        _ = 0 := by rw [h2, mul_zero]
    exact hy0 ((smul_eq_zero.1 h3).resolve_left hz0)
  have hequiv : Equivalence r := ⟨hrefl, hsymm, htrans⟩
  -- a representative of every block
  let rep : Fin S.card → Fin S.card := fun i => (Quotient.mk ⟨r, hequiv⟩ i).out
  have hrep : ∀ i, r i (rep i) := fun i => hsymm (Quotient.mk_out (s := ⟨r, hequiv⟩) i)
  have hrep_eq : ∀ {i j}, r i j → rep i = rep j := fun {i j} h =>
    congrArg Quotient.out (Quotient.sound (s := ⟨r, hequiv⟩) h)
  -- partial isometries from the representative of the block
  have hex : ∀ i, ∃ u ∈ A, q i * u = u ∧ u * q (rep i) = u ∧ u * star u = q i ∧
      star u * u = q (rep i) := by
    intro i
    obtain ⟨a, ha, hne⟩ := hrep i
    exact exists_partialIsometry_of_minimal A (hqA i) (hqp i) (hqmin i) (hqA _) (hqp _)
      (hqmin _) (mul_mem (mul_mem (hqA i) ha) (hqA _)) (by rw [← mul_assoc, ← mul_assoc, hqq])
      (by rw [mul_assoc, hqq]) hne
  choose u huA hqu hurep huu huu' using hex
  have hsu : ∀ i, star (u i) * q i = star (u i) := fun i => by
    have := congrArg star (hqu i)
    rwa [star_mul, hqs] at this
  -- the units
  let e : Fin S.card → Fin S.card → H →L[ℂ] H := fun i j =>
    if r i j then u i * star (u j) else 0
  have he_pos : ∀ {i j}, r i j → e i j = u i * star (u j) := fun h => if_pos h
  have he_neg : ∀ {i j}, ¬ r i j → e i j = 0 := fun h => if_neg h
  have hmul : ∀ {i j l}, r i j →
      u i * star (u j) * (u j * star (u l)) = u i * star (u l) := by
    intro i j l hij
    rw [mul_assoc, ← mul_assoc (star (u j)), huu', ← hrep_eq hij, ← mul_assoc, hurep]
  have hee : ∀ {i j}, r i j → e i j * star (e i j) = q i := by
    intro i j hij
    rw [he_pos hij, star_mul, star_star, hmul hij, huu]
  have hemem : ∀ i j, e i j ∈ A := by
    intro i j
    by_cases h : r i j
    · rw [he_pos h]
      exact mul_mem (huA i) (star_mem (huA j))
    · rw [he_neg h]
      exact zero_mem A
  refine ⟨S.card, r, e, hequiv, hemem, fun i j h => he_neg h, fun i j h h0 => ?_,
    fun i j l hij hjl => ?_, fun i j k l hjk => ?_, fun i j => ?_, ?_, fun a ha => ?_⟩
  · have h1 := hee h
    rw [h0, zero_mul] at h1
    exact hq0 i h1.symm
  · rw [he_pos hij, he_pos hjl, he_pos (htrans hij hjl), hmul hij]
  · by_cases h1 : r i j
    · by_cases h2 : r k l
      · have h3 : star (u j) * u k = 0 := by
          rw [← hsu j, ← hqu k, mul_assoc, ← mul_assoc (q j), hqorth j k hjk, zero_mul, mul_zero]
        rw [he_pos h1, he_pos h2, mul_assoc, ← mul_assoc (star (u j)), h3, zero_mul, mul_zero]
      · rw [he_neg h2, mul_zero]
    · rw [he_neg h1, zero_mul]
  · by_cases h : r i j
    · rw [he_pos h, he_pos (hsymm h), star_mul, star_star]
    · rw [he_neg h, he_neg fun h' => h (hsymm h'), star_zero]
  · rw [← hqsum]
    exact Finset.sum_congr rfl fun i _ => by rw [he_pos (hrefl i), huu]
  · have hdecomp : a = ∑ i, ∑ j, q i * a * q j := by
      calc a = (∑ i, q i) * a * ∑ j, q j := by rw [hqsum, one_mul, mul_one]
        _ = ∑ i, ∑ j, q i * a * q j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    by_cases h : r i j
    · -- the corner between two projections of a block is spanned by the unit
      have hqE : q j * star (e i j) = star (e i j) := by
        rw [he_pos h, star_mul, star_star, ← mul_assoc, hqu]
      have hEq : e i j * q j = e i j := by rw [he_pos h, mul_assoc, hsu]
      obtain ⟨z, hz⟩ := exists_smul_eq_of_minimal_of_finiteDimensional A (hqA j) (hqp j)
        (hqmin j) (mul_mem (star_mem (hemem i j)) ha)
      have hy : q i * a * q j = z • e i j := by
        calc q i * a * q j = e i j * (q j * (star (e i j) * a) * q j) := by
              rw [← mul_assoc (q j), hqE, ← hee h]
              simp only [mul_assoc]
          _ = z • e i j := by rw [hz, mul_smul_comm, hEq]
      rw [hy]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    · have h0 : q i * a * q j = 0 := by
        by_contra hne
        exact h ⟨a, ha, hne⟩
      rw [h0]
      exact Submodule.zero_mem _

end VonNeumannAlgebra
