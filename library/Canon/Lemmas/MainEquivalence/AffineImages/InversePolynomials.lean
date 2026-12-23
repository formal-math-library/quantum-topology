import Canon.Lemmas.MainEquivalence.AffineImages.HilbertBasis
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Polynomial.Div

/-!
# Modules of inverse polynomials are injective

Let `D` be a left noetherian ring and `J` an injective module.  The sequences in `J` that are zero
from some point on, with the shift, are an injective module over the polynomials in a central
variable.

## Main results

* `Module.Baer.of_inversePolynomials`: modules of this kind are injective.
-/

open Polynomial

variable {D M J : Type*} [Ring D] [AddCommGroup M] [Module D[X] M] [AddCommGroup J] [Module D J]

/-- A map that vanishes on the kernel of another factors through it, if the target is injective. -/
theorem Module.Baer.exists_comp_eq {P Q : Type*} [AddCommGroup P] [Module D P] [AddCommGroup Q]
    [Module D Q] (hJ : Module.Baer D J) (f : P →ₗ[D] Q) (φ : P →ₗ[D] J)
    (h : LinearMap.ker f ≤ LinearMap.ker φ) : ∃ ψ : Q →ₗ[D] J, ψ ∘ₗ f = φ := by
  obtain ⟨ψ, hψ⟩ := hJ.extension_property ((LinearMap.ker f).liftQ f le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl)) ((LinearMap.ker f).liftQ φ h)
  exact ⟨ψ, LinearMap.ext fun x => LinearMap.congr_fun hψ (Submodule.Quotient.mk x)⟩

/-- **Modules of inverse polynomials are injective.** Let `e : M → J` be linear over `D` with values
in an injective module, such that the elements `x` of `M` are the sequences `e (X ^ n • x)` in `J`
that are zero from some point on. -/
theorem Module.Baer.of_inversePolynomials [IsNoetherianRing D] (hJ : Module.Baer D J) (e : M →+ J)
    (he : ∀ (d : D) (x : M), e ((C d : D[X]) • x) = d • e x)
    (hnil : ∀ x : M, ∃ n, (X ^ n : D[X]) • x = 0)
    (hinj : ∀ x : M, (∀ n, e ((X ^ n : D[X]) • x) = 0) → x = 0)
    (hsurj : ∀ (n : ℕ) (j : ℕ → J), (∀ m, n ≤ m → j m = 0) →
      ∃ x : M, ∀ m, e ((X ^ m : D[X]) • x) = j m) : Module.Baer D[X] M := by
  intro I g
  have := isNoetherianRing_of_isNoetherianRing (D := D)
  obtain ⟨N, hN⟩ : ∃ N, ∀ p, (X ^ N : D[X]) • g p = 0 := by
    let L : ℕ →o Submodule D[X] I :=
      { toFun n :=
          { carrier := {p | (X ^ n : D[X]) • g p = 0}
            zero_mem' := by simp
            add_mem' hp hq := (congrArg _ (map_add g _ _)).trans
              ((smul_add _ _ _).trans ((congrArg₂ _ hp hq).trans (add_zero 0)))
            smul_mem' c p hp := by
              change (X ^ n : D[X]) • g (c • p) = 0
              rw [map_smul, smul_smul, X_pow_mul, mul_smul, hp, smul_zero] }
        monotone' := monotone_nat_of_le_succ fun n p hp => by
          change (X ^ (n + 1) : D[X]) • g p = 0
          rw [pow_succ', mul_smul, hp, smul_zero] }
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 (isNoetherian_submodule' I) L
    refine ⟨N, fun p => ?_⟩
    obtain ⟨n, hn⟩ := hnil (g p)
    have h : p ∈ L (max n N) := L.monotone (le_max_left n N) hn
    rwa [← hN _ (le_max_right n N)] at h
  let K : ℕ →o Ideal D[X] :=
    { toFun m :=
        { carrier := {p | X ^ m * p ∈ I}
          zero_mem' := by simp
          add_mem' hp hq := (congrArg (· ∈ I) (mul_add _ _ _)).mpr (I.add_mem hp hq)
          smul_mem' c p hp := by
            have h := I.smul_mem c hp
            rwa [smul_eq_mul, ← mul_assoc, ← X_pow_mul, mul_assoc] at h }
      monotone' := monotone_nat_of_le_succ fun m p hp => by
        have h := I.smul_mem X hp
        rwa [smul_eq_mul, ← mul_assoc, ← pow_succ'] at h }
  obtain ⟨m₀, hm₀⟩ := monotone_stabilizes_iff_noetherian.2 this K
  let m := m₀ + N
  let φ : I.restrictScalars D →ₗ[D] J :=
    { toFun p := e (g ⟨p, p.2⟩)
      map_add' p q := by
        rw [← map_add, ← map_add]
        rfl
      map_smul' c p := by
        have h : (⟨(c • p : I.restrictScalars D), (c • p).2⟩ : I) = (C c : D[X]) • ⟨p, p.2⟩ :=
          Subtype.ext (C_mul' c (p : D[X])).symm
        rw [h, map_smul, he]
        rfl }
  let τ : D[X] →ₗ[D] (Fin m → D) := LinearMap.pi fun i => lcoeff D i
  obtain ⟨h, hh⟩ := hJ.exists_comp_eq (τ ∘ₗ (I.restrictScalars D).subtype) φ fun p hp => by
    obtain ⟨q, hq⟩ : X ^ m ∣ (p : D[X]) :=
      X_pow_dvd_iff.2 fun i hi => congrFun (LinearMap.mem_ker.1 hp) ⟨i, hi⟩
    have hr : q ∈ K m₀ := by
      rw [hm₀ m (Nat.le_add_right _ _)]
      exact (congrArg (· ∈ I) hq).mp p.2
    have hpr : (⟨p, p.2⟩ : I) = (X ^ N : D[X]) • ⟨X ^ m₀ * q, hr⟩ :=
      Subtype.ext (hq.trans (by
        rw [show m = N + m₀ from Nat.add_comm _ _, pow_add, mul_assoc]
        rfl))
    exact (congrArg (fun z => e (g z)) hpr).trans (by rw [map_smul, hN, map_zero])
  let j (n : ℕ) : J := if hn : n < m then h (Pi.single ⟨n, hn⟩ 1) else 0
  obtain ⟨x, hx⟩ := hsurj m j fun n hn => dif_neg hn.not_gt
  have hτ (p : D[X]) : e (p • x) = h (τ p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, map_add]
    | monomial n d =>
      rw [← C_mul_X_pow_eq_monomial, mul_smul, he, hx]
      by_cases hn : n < m
      · rw [show j n = _ from dif_pos hn, ← map_smul]
        refine congrArg h (funext fun i => ?_)
        simp [τ, coeff_X_pow, Pi.single_apply, Fin.ext_iff]
      · rw [show j n = 0 from dif_neg hn, smul_zero, show τ (C d * X ^ n) = 0 from ?_, map_zero]
        refine funext fun i => ?_
        simp [τ, coeff_X_pow, (i.2.trans_le (not_lt.1 hn)).ne]
  refine ⟨LinearMap.toSpanSingleton D[X] M x, fun p hp => sub_eq_zero.1 (hinj _ fun n => ?_)⟩
  have hn : X ^ n * p ∈ I := I.smul_mem (X ^ n) hp
  have hp' : (X ^ n : D[X]) • g ⟨p, hp⟩ = g ⟨X ^ n * p, hn⟩ := (map_smul g _ _).symm
  rw [smul_sub, map_sub, LinearMap.toSpanSingleton_apply, smul_smul, hτ, hp', sub_eq_zero]
  exact LinearMap.congr_fun hh ⟨X ^ n * p, hn⟩
