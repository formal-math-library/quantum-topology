/-
Homogeneous parts and simple modules over `U_q sl(2)` at `q = exp (π i / r)`.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.Decomposition
import Canon.Lemmas.QuantumGroup.SemiRestricted.Degree
import Canon.Lemmas.QuantumGroup.UnrolledDecomposition

/-!
# Splitting by degree, and the simple modules of generic degree

A module with diagonalisable `K` splits into the eigenspaces of `K ^ r`, by idempotents commuting
with the action; in a generic degree a module whose commutant is the scalars is one module `V_γ`.

## Main results

* `QuantumGroup.SemiRestricted.exists_degree_projections`: the splitting.
* `QuantumGroup.SemiRestricted.exists_typical_of_scalar_commutant`: the simple modules.
-/

open Module.End

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {E F K K' : Module.End ℂ V}

/-- A module with diagonalisable `K` is split by finitely many orthogonal idempotents commuting
with `E`, `F` and `K`, on whose images `K ^ r` acts by distinct scalars `exp (π i g)`. -/
theorem exists_degree_projections (hr : r ≠ 0) (hK' : K' * K = 1)
    (hKE : K * E * K' = ((rootQ r : ℂ) ^ 2) • E)
    (hKF : K * F * K' = ((rootQ r : ℂ)⁻¹ ^ 2) • F)
    (hdiag : ⨆ μ : ℂ, eigenspace K μ = ⊤) :
    ∃ (S : Finset ℂ) (P : ℂ → Module.End ℂ V), ∑ c ∈ S, P c = 1 ∧
      (∀ c, P c * P c = P c) ∧ (∀ c c', c ≠ c' → P c' * P c = 0) ∧
      (∀ c, Commute (P c) E ∧ Commute (P c) F ∧ Commute (P c) K ∧ K ^ r * P c = c • P c) ∧
      ∀ c ∈ S, ∃ g : ℂ, Complex.exp (Real.pi * Complex.I * g) = c := by
  classical
  obtain ⟨ι, _, b, wt, hb⟩ := exists_basis_of_iSup_eigenspace K hdiag
  have hpow : ∀ (n : ℕ) (i : ι), (K ^ n) (b i) = wt i ^ n • b i := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply, hb, map_smul, ih, smul_smul, pow_succ']
  have hwt : ∀ i, wt i ≠ 0 := by
    intro i h0
    have h := LinearMap.congr_fun hK' (b i)
    rw [mul_apply, hb, h0, zero_smul, map_zero, one_apply] at h
    exact b.ne_zero i h.symm
  have hcomm : ∀ (T : Module.End ℂ V) (c : ℂ), K * T * K' = c • T → c ^ r = 1 → ∀ d,
      Commute (classProj b wt (· ^ r) d) T := by
    intro T c hT hc d
    exact classProj_comp_comm K b wt hb (· ^ r) d T fun i =>
      ⟨c * wt i, K_apply_of_conj hK' hT (hb i), by simp [mul_pow, hc]⟩
  refine ⟨Finset.univ.image fun i => wt i ^ r, classProj b wt (· ^ r),
    LinearMap.ext fun v => ?_, fun c => LinearMap.ext (classProj_classProj b wt _ c),
    fun c c' h => LinearMap.ext (classProj_classProj_of_ne b wt _ h), fun c => ⟨?_, ?_, ?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [LinearMap.sum_apply]
    exact sum_classProj b wt (· ^ r) v
  · exact hcomm E _ hKE (rootQ_sq_pow_eq_one hr).1 c
  · exact hcomm F _ hKF (rootQ_sq_pow_eq_one hr).2 c
  · exact classProj_comp_comm K b wt hb (· ^ r) c K fun i =>
      ⟨wt i, by rw [hb, map_smul, hb], rfl⟩
  · refine b.ext fun i => ?_
    rw [mul_apply, LinearMap.smul_apply, classProj_basis]
    split_ifs with h
    · rw [hpow, h]
    · simp
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨Complex.log (wt i ^ r) / (Real.pi * Complex.I), ?_⟩
    rw [mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      Complex.I_ne_zero), Complex.exp_log (pow_ne_zero r (hwt i))]

/-- In a generic degree a non-zero module all of whose endomorphisms commuting with `E`, `F` and
`K` are scalars is carried to one module `V_γ`. -/
theorem exists_typical_of_scalar_commutant [Nontrivial V] (hr : 0 < r) (hK' : K' * K = 1)
    (hKE : K * E * K' = ((rootQ r : ℂ) ^ 2) • E)
    (hKF : K * F * K' = ((rootQ r : ℂ)⁻¹ ^ 2) • F)
    (hEF : E * F - F * E = ((rootQ r : ℂ) - (rootQ r : ℂ)⁻¹)⁻¹ • (K - K'))
    (hEr : E ^ r = 0) (hFr : F ^ r = 0) (hdiag : ⨆ μ : ℂ, eigenspace K μ = ⊤)
    (hgen : ∀ (a : ℂ) (v : V), v ≠ 0 → K v = a • v → a ^ (2 * r) ≠ 1)
    (hsimple : ∀ f : Module.End ℂ V, Commute f E → Commute f F → Commute f K →
      ∃ a : ℂ, f = a • 1) :
    ∃ (γ : ℂ) (Φ : (Fin r → ℂ) ≃ₗ[ℂ] V), (∀ a : ℤ, γ ≠ a) ∧
      ∀ x : Fin r → ℂ,
        E (Φ x) = Φ ((typicalModule r γ).obj.ρ UnrolledSl2.E x) ∧
        F (Φ x) = Φ ((typicalModule r γ).obj.ρ UnrolledSl2.F x) ∧
        K (Φ x) = Φ ((typicalModule r γ).obj.ρ UnrolledSl2.K x) ∧
        K' (Φ x) = Φ ((typicalModule r γ).obj.ρ UnrolledSl2.Kinv x) := by
  classical
  obtain ⟨n, γ, Φ, hγ, hΦ⟩ := exists_typical_decomposition hr hK' hKE hKF hEF hEr hFr hdiag hgen
  have hn : n = 1 := by
    rcases n with _ | _ | n
    · exfalso
      have hsub := Φ.toEquiv.subsingleton_congr.mp inferInstance
      exact not_subsingleton V hsub
    · rfl
    · exfalso
      -- the projection onto the first summand
      let p : (Fin (n + 2) → Fin r → ℂ) →ₗ[ℂ] (Fin (n + 2) → Fin r → ℂ) :=
        (LinearMap.single ℂ (fun _ => Fin r → ℂ) 0) ∘ₗ LinearMap.proj 0
      have hp : ∀ (T : Module.End ℂ V) (g : UnrolledSl2 ℂ (rootQ r)),
          (∀ x, T (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ g (x i))) →
          Commute (Φ.toLinearMap ∘ₗ p ∘ₗ Φ.symm.toLinearMap : Module.End ℂ V) T := by
        intro T g hT
        refine LinearMap.ext fun v => ?_
        obtain ⟨x, rfl⟩ := Φ.surjective v
        simp only [mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hT,
          LinearEquiv.symm_apply_apply]
        congr 1
        funext i
        by_cases hi : i = 0
        · subst hi
          simp [p]
        · simp [p, Pi.single_eq_of_ne hi]
      obtain ⟨a, ha⟩ := hsimple _ (hp E _ fun x => (hΦ x).1) (hp F _ fun x => (hΦ x).2.1)
        (hp K _ fun x => (hΦ x).2.2.1)
      have h1 := congrArg (fun T : Module.End ℂ V =>
        Φ.symm (T (Φ (Pi.single 0 (Pi.single ⟨0, hr⟩ 1))))) ha
      have h2 := congrArg (fun T : Module.End ℂ V =>
        Φ.symm (T (Φ (Pi.single 1 (Pi.single ⟨0, hr⟩ 1))))) ha
      simp only [p, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.smul_apply, one_apply, map_smul, LinearMap.proj_apply] at h1 h2
      have e1 := congrFun (congrFun h1 0) ⟨0, hr⟩
      have e2 := congrFun (congrFun h2 1) ⟨0, hr⟩
      simp at e1 e2
      rw [← e1] at e2
      simp at e2
  subst hn
  refine ⟨γ 0, (LinearEquiv.funUnique (Fin 1) ℂ (Fin r → ℂ)).symm.trans Φ, hγ 0, fun x => ?_⟩
  have hfun : ∀ g : UnrolledSl2 ℂ (rootQ r),
      (fun i : Fin 1 => (typicalModule r (γ i)).obj.ρ g
          ((LinearEquiv.funUnique (Fin 1) ℂ (Fin r → ℂ)).symm x i)) =
        (LinearEquiv.funUnique (Fin 1) ℂ (Fin r → ℂ)).symm ((typicalModule r (γ 0)).obj.ρ g x) := by
    intro g
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hΦ ((LinearEquiv.funUnique (Fin 1) ℂ (Fin r → ℂ)).symm x)
  rw [hfun] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end SemiRestricted

end QuantumGroup
