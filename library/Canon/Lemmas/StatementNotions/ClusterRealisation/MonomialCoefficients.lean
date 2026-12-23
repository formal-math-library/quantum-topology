import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnDilog

/-!
# Products of quantum dilogarithms as sums of monomials

A product of quantum dilogarithms of monomials is the same formal sum of monomials in the completion
along every grading in which these monomials have positive degree.

## Main results

* `StatementNotions.ClusterRealisation.coordinate_prod_hahnDilog`: the coefficients of the monomials.
-/

namespace StatementNotions.ClusterRealisation

open Skein QuasiRFactorisation NoncommutativeDilog

variable {k : Type*} [Field k] {t : kˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The coefficient of the monomial of exponent `a`. -/
noncomputable def coordinate (a : Λ) : QuantumTorus k t ω →ₗ[k] k :=
  (Finsupp.lapply a).comp (QuantumTorus.basis t ω).repr.toLinearMap

/-- The coefficients of a monomial. -/
theorem coordinate_e [DecidableEq Λ] (a b : Λ) :
    coordinate a (QuantumTorus.e t ω b) = if b = a then (1 : k) else 0 := by
  rw [coordinate, ← QuantumTorus.basis_apply, LinearMap.comp_apply]
  exact (congrArg (· a) ((QuantumTorus.basis t ω).repr_self b)).trans (Finsupp.single_apply ..)

/-- The coefficients of a monomial times an element. -/
theorem coordinate_e_mul (a c : Λ) (y : QuantumTorus k t ω) :
    coordinate a (QuantumTorus.e t ω c * y) =
      ((t ^ ω c (a - c) : kˣ) : k) * coordinate (a - c) y := by
  classical
  have h : (coordinate a).comp (LinearMap.mulLeft k (QuantumTorus.e t ω c)) =
      ((t ^ ω c (a - c) : kˣ) : k) • coordinate (a - c) :=
    (QuantumTorus.basis t ω).ext fun b => by
      rw [QuantumTorus.basis_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        QuantumTorus.e_mul_e, map_smul, LinearMap.smul_apply, coordinate_e, coordinate_e]
      by_cases hb : b = a - c
      · subst hb
        simp
      · rw [if_neg hb, if_neg fun e => hb (by rw [← e, add_sub_cancel_left]), smul_zero, smul_zero]
  exact LinearMap.congr_fun h y

/-- The coefficients of a power of a monomial times an element. -/
theorem exists_coordinate_pow_mul (c : Λ) (m : ℕ) (a : Λ) : ∃ s : k, ∀ y : QuantumTorus k t ω,
    coordinate a (QuantumTorus.e t ω c ^ m * y) = s * coordinate (a - m • c) y := by
  induction m generalizing a with
  | zero => exact ⟨1, fun y => by simp⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih (a - c)
    refine ⟨((t ^ ω c (a - c) : kˣ) : k) * s, fun y => ?_⟩
    rw [pow_succ', mul_assoc, coordinate_e_mul, hs, mul_assoc, succ_nsmul, add_comm, sub_sub]

/-- Power series have no coefficients in negative degrees. -/
theorem coeff_ofPowerSeries_of_neg {A : Type*} [Semiring A] (p : PowerSeries A) {d : ℤ}
    (hd : d < 0) : (HahnSeries.ofPowerSeries ℤ A p).coeff d = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨j, hj⟩
  exact hd.not_ge (hj ▸ Int.natCast_nonneg j)

variable {φ ψ : Λ →+ ℤ}

/-- The coefficients of a product with the quantum dilogarithm of a monomial. -/
theorem coeff_hahnDilog_mul {c : Λ} (hc : 0 < φ c) (p : PowerSeries (QuantumTorus k t ω)) {d : ℤ}
    {N : ℕ} (h : d < N) : (hahnDilog t ω φ c * HahnSeries.ofPowerSeries ℤ _ p).coeff d =
      ∑ m ∈ Finset.range N, dilogCoeff ((t : k) ^ 2) m •
        (QuantumTorus.e t ω c ^ m * (HahnSeries.ofPowerSeries ℤ _ p).coeff (d - m * φ c)) := by
  rw [hahnDilog, ← map_mul]
  rcases lt_or_ge d 0 with hd | hd
  · rw [coeff_ofPowerSeries_of_neg _ hd]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [coeff_ofPowerSeries_of_neg _ (by nlinarith [Int.natCast_nonneg m]), mul_zero, smul_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    have hx := constantCoeff_gradedMonomial (k := k) (t := t) (ω := ω) hc
    have hp : ∀ m : ℕ, HahnSeries.ofPowerSeries ℤ (QuantumTorus k t ω)
        (gradedMonomial t ω φ c ^ m) = HahnSeries.single (m * φ c) (QuantumTorus.e t ω c ^ m) :=
      fun m => by
        rw [map_pow, ofPowerSeries_gradedMonomial hc.le, hahnMono, HahnSeries.single_pow,
          nsmul_eq_mul]
    rw [HahnSeries.ofPowerSeries_apply_coeff, coeff_mul_congr (fun i hi => coeff_dilog hx
      (lt_of_le_of_lt hi (Int.ofNat_lt.1 h))) fun _ _ => rfl, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul_of_tower,
      ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ), map_mul, hp, HahnSeries.coeff_single_mul]

/-- **A product of quantum dilogarithms of monomials is one formal sum of monomials**: its
coefficient in the degree `d` has no monomials of other degrees, and the coefficient of a monomial
does not depend on the grading. -/
theorem coordinate_prod_hahnDilog {l : List Λ} (hφ : ∀ c ∈ l, 0 < φ c) (hψ : ∀ c ∈ l, 0 < ψ c)
    (a : Λ) :
    (∀ d ≠ φ a, coordinate a (((l.map (hahnDilog (k := k) t ω φ)).prod).coeff d) = 0) ∧
      coordinate a (((l.map (hahnDilog (k := k) t ω φ)).prod).coeff (φ a)) =
        coordinate a (((l.map (hahnDilog t ω ψ)).prod).coeff (ψ a)) := by
  classical
  induction l generalizing a with
  | nil =>
    simp only [List.map_nil, List.prod_nil, HahnSeries.coeff_one, ← QuantumTorus.e_zero (q := t)]
    refine ⟨fun d hd => ?_, ?_⟩
    · split_ifs with h
      · rw [coordinate_e, if_neg fun e => hd (by rw [h, ← e, map_zero])]
      · exact map_zero _
    · by_cases ha : a = 0
      · simp [ha]
      · split_ifs <;> simp [coordinate_e, Ne.symm ha]
  | cons c l ih =>
    rw [List.forall_mem_cons] at hφ hψ
    have hp : ∀ φ : Λ →+ ℤ, (l.map (hahnDilog (k := k) t ω φ)).prod = HahnSeries.ofPowerSeries ℤ _
        (l.map fun c => dilog ((t : k) ^ 2) (gradedMonomial t ω φ c)).prod := fun φ => by
      rw [map_list_prod, List.map_map]
      rfl
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hp φ, hp ψ]
    have hs : ∀ (φ : Λ →+ ℤ) (m : ℕ), φ a - m * φ c = φ (a - m • c) := fun φ m => by
      rw [map_sub, map_nsmul, nsmul_eq_mul]
    refine ⟨fun d hd => ?_, ?_⟩
    · rw [coeff_hahnDilog_mul hφ.1 _ (show d < (d.toNat + 1 : ℕ) by omega), map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      obtain ⟨s, h⟩ := exists_coordinate_pow_mul (k := k) (t := t) (ω := ω) c m a
      rw [map_smul, h, ← hp, (ih hφ.2 hψ.2 (a - m • c)).1 _ fun e => hd ?_, mul_zero, smul_zero]
      rw [← hs] at e
      omega
    · rw [coeff_hahnDilog_mul hφ.1 _ (show φ a < ((φ a).toNat + (ψ a).toNat + 1 : ℕ) by omega),
        coeff_hahnDilog_mul hψ.1 _ (show ψ a < ((φ a).toNat + (ψ a).toNat + 1 : ℕ) by omega),
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      obtain ⟨s, h⟩ := exists_coordinate_pow_mul (k := k) (t := t) (ω := ω) c m a
      rw [map_smul, map_smul, h, h, ← hp, ← hp, hs, hs, (ih hφ.2 hψ.2 (a - m • c)).2]

/-- A series without monomials of other degrees in its coefficients is the sum of its monomials. -/
theorem coeff_eq_finsum {y : HahnSeries ℤ (QuantumTorus k t ω)}
    (h : ∀ a, ∀ d ≠ φ a, coordinate a (y.coeff d) = 0) (d : ℤ) :
    y.coeff d = ∑ᶠ (a) (_ : φ a = d), coordinate a (y.coeff (φ a)) • QuantumTorus.e t ω a := by
  have hf : (fun a => ∑ᶠ (_ : φ a = d), coordinate a (y.coeff (φ a)) • QuantumTorus.e t ω a) =
      fun a => coordinate a (y.coeff d) • QuantumTorus.e t ω a := funext fun a => by
    by_cases ha : φ a = d
    · rw [finsum_eq_if, if_pos ha, ha]
    · rw [finsum_eq_if, if_neg ha, h a d (Ne.symm ha), zero_smul]
  rw [hf]
  conv_lhs => rw [← (QuantumTorus.basis t ω).linearCombination_repr (y.coeff d),
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => by rw [QuantumTorus.basis_apply]; rfl)
    (finsum_eq_sum_of_support_subset _ fun a ha => ?_).symm
  exact Finsupp.mem_support_iff.2 fun h0 => ha (by
    show coordinate a (y.coeff d) • _ = 0
    rw [show coordinate a (y.coeff d) = 0 from h0, zero_smul])

end StatementNotions.ClusterRealisation
