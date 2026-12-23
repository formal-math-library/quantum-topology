import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Ideal.Operations

noncomputable section

open PowerSeries QuantumSl2

namespace UhRegular

/-- In a `ℚ⟦h⟧`-module, `h^n M` is the set of multiples `h^n • y`. -/
theorem mem_pow_smul_top_iff {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] {n : ℕ} {x : M} :
    x ∈ ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ M) ↔
      ∃ y : M, x = (X : ℚ⟦X⟧) ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy.symm⟩⟩

/-- The quotient map `B₁⟦h⟧ → U_h`. -/
abbrev mkUh : (Words 1)⟦X⟧ →ₐ[ℚ⟦X⟧] Uh := RingQuot.mkAlgHom ℚ⟦X⟧ _

/-- `h` in `B₁⟦h⟧` goes to `h` in `U_h`. -/
theorem mkUh_X : mkUh X = algebraMap ℚ⟦X⟧ Uh X := by
  have hX : algebraMap ℚ⟦X⟧ (Words 1)⟦X⟧ X = X := by
    ext k
    simp only [RingHom.algebraMap_toAlgebra', map_X, coeff_X]
  rw [← hX, AlgHom.commutes]

/-- `h^n • [g] = [h^n g]` in `U_h`. -/
theorem X_pow_smul_mk (n : ℕ) (g : (Words 1)⟦X⟧) :
    (X : ℚ⟦X⟧) ^ n • mkUh g = mkUh (X ^ n * g) := by
  rw [Algebra.smul_def, map_mul, map_pow, map_pow, mkUh_X]

/-- Two series with the same image in `U_h` differ by an element of the relation ideal. -/
theorem sub_mem_of_mk_eq {f g : (Words 1)⟦X⟧} (h : mkUh f = mkUh g) :
    f - g ∈ relationIdeal 1 := by
  let φ : Uh →+* (relationIdeal 1).ringCon.Quotient :=
    RingQuot.lift ⟨RingCon.mk' (relationIdeal 1).ringCon, fun a b hab =>
      (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 hab)⟩
  have e (u : (Words 1)⟦X⟧) : φ (mkUh u) = RingCon.mk' (relationIdeal 1).ringCon u := by
    rw [← RingHom.coe_coe mkUh, RingQuot.mkAlgHom_coe]
    exact RingQuot.lift_mkRingHom_apply (r := fun a b : (Words 1)⟦X⟧ => a - b ∈ relationIdeal 1)
      (RingCon.mk' (relationIdeal 1).ringCon) _ u
  have h' := congrArg φ h
  rw [e, e] at h'
  have h'' : ((f : (relationIdeal 1).ringCon.Quotient) = g) := h'
  exact (TwoSidedIdeal.rel_iff _ _ _).1 ((RingCon.eq _).1 h'')

/-- A series in the relation ideal goes to `0` in `U_h`. -/
theorem mk_eq_zero_of_mem {f : (Words 1)⟦X⟧} (hf : f ∈ relationIdeal 1) : mkUh f = 0 := by
  rw [← map_zero mkUh]
  exact RingQuot.mkAlgHom_rel ℚ⟦X⟧ (by rwa [sub_zero])

/-- `U_h` is h-adically separated: the relation ideal is its own h-adic closure. -/
theorem isHausdorff_uh : IsHausdorff (Ideal.span {X} : Ideal ℚ⟦X⟧) Uh := ⟨fun x hx => by
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ x
  refine mk_eq_zero_of_mem (?_ : f ∈ ⨅ m : ℕ, TwoSidedIdeal.span (relations 1) ⊔
    TwoSidedIdeal.span {(X : (Words 1)⟦X⟧) ^ m})
  refine (TwoSidedIdeal.mem_iInf _).2 fun m => ?_
  obtain ⟨y, hy⟩ := mem_pow_smul_top_iff.1 ((SModEq.zero).1 (hx m))
  obtain ⟨g, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ y
  rw [X_pow_smul_mk] at hy
  have h1 : f - X ^ m * g ∈ ⨅ m : ℕ, TwoSidedIdeal.span (relations 1) ⊔
      TwoSidedIdeal.span {(X : (Words 1)⟦X⟧) ^ m} := sub_mem_of_mk_eq hy
  have h2 := (TwoSidedIdeal.mem_iInf _).1 h1 m
  have h3 : X ^ m * g ∈ TwoSidedIdeal.span (relations 1) ⊔
      TwoSidedIdeal.span {(X : (Words 1)⟦X⟧) ^ m} :=
    (le_sup_right : TwoSidedIdeal.span {(X : (Words 1)⟦X⟧) ^ m} ≤ _)
      (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Set.mem_singleton _)))
  simpa using add_mem h2 h3⟩

/-- `U_h` is h-adically precomplete: a Cauchy sequence `xₘ` lifts to partial sums
`Sₘ = f₀ + Σ_{n<m} h^n gₙ` with `x_{n+1} - xₙ = h^n [gₙ]`; the `h^k`-coefficient of `Sₘ` is the
same for all `m > k`, and the series of these coefficients is a limit. -/
theorem isPrecomplete_uh : IsPrecomplete (Ideal.span {X} : Ideal ℚ⟦X⟧) Uh := ⟨fun {x} hx => by
  have hd : ∀ n, ∃ g : (Words 1)⟦X⟧, x (n + 1) = x n + (X : ℚ⟦X⟧) ^ n • mkUh g := fun n => by
    obtain ⟨y, hy⟩ := mem_pow_smul_top_iff.1 ((SModEq.sub_mem).1 (hx (Nat.le_succ n)))
    obtain ⟨g, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ y
    exact ⟨-g, by rw [map_neg, smul_neg, ← hy]; abel⟩
  choose g hg using hd
  obtain ⟨f₀, hf₀⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ (x 0)
  let S : ℕ → (Words 1)⟦X⟧ := fun m => f₀ + ∑ n ∈ Finset.range m, X ^ n * g n
  have hS : ∀ m, mkUh (S m) = x m := fun m => by
    induction m with
    | zero => simp [S, hf₀]
    | succ m ih =>
      rw [hg, ← ih]
      simp only [S, Finset.sum_range_succ, map_add, ← X_pow_smul_mk, add_assoc]
  have hstab : ∀ k m, k < m → coeff k (S m) = coeff k (S (k + 1)) := by
    intro k m hkm
    induction m with
    | zero => exact absurd hkm (Nat.not_lt_zero _)
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hkm with h | h
      · rw [← ih h]
        simp only [S, Finset.sum_range_succ, map_add, coeff_X_pow_mul', if_neg (not_le.2 h),
          add_zero]
      · rw [h]
  refine ⟨mkUh (mk fun k => coeff k (S (k + 1))), fun m => ?_⟩
  rw [← hS m, SModEq.sub_mem, mem_pow_smul_top_iff]
  obtain ⟨T, hT⟩ : (X : (Words 1)⟦X⟧) ^ m ∣ S m - mk fun k => coeff k (S (k + 1)) :=
    X_pow_dvd_iff.2 fun k hk => by rw [map_sub, coeff_mk, hstab k m hk, sub_self]
  exact ⟨mkUh T, by rw [← map_sub, hT, X_pow_smul_mk]⟩⟩

/-- `U_h` is h-adically complete and separated as a `ℚ⟦h⟧`-module. -/
theorem isAdicComplete_uh : IsAdicComplete (Ideal.span {X} : Ideal ℚ⟦X⟧) Uh :=
  { toIsHausdorff := isHausdorff_uh
    toIsPrecomplete := isPrecomplete_uh }

end UhRegular

end
