/-
Kappa classes for the Euler class up to sign.
-/
import Canon.Lemmas.StableMappingClass.Kappa.BundleNaturality
import Canon.Lemmas.StableMappingClass.FibreIntegral.Basic

/-!
# The Euler class up to sign

The kappa classes of a bundle whose Euler class is `c` times a pulled back one, `c * c = 1`, are
the pull-backs of the kappa classes times the power of `c`.

## Main results

* `StableMappingClass.IsKappaIntegral.eq_pow_smul_map`.
-/

open CategoryTheory groupCohomology

noncomputable section

namespace StableMappingClass

variable {k G E : Type} [CommRing k] [Group G] [Group E] {p : E →* G}

omit [Group G] [Group E] in
/-- Evaluation is linear in the cochain. -/
theorem chainEval_smul {n : ℕ} (c : k) (a : (Fin n → E) → k) (v : FibreChain k G E n) :
    chainEval (c • a) v = c * chainEval a v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | single b r => rw [chainEval_single, chainEval_single, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- A multiple of a class takes the multiple of the value. -/
theorem IsFibreValue.smul {e : groupCohomology (Rep.trivial k E k) 2} {z : FibreChain k G E 2}
    {r : k} (h : IsFibreValue p e z r) (c : k) : IsFibreValue p (c • e) z (c * r) := by
  obtain ⟨hz, f, rfl, rfl⟩ := h
  exact ⟨hz, c • f, map_smul _ _ _, by rw [map_smul, chainEval_smul]⟩

/-- A multiple of a class integrates to the multiple of the integral. -/
theorem IsTransferIntegral.smul {T : ∀ n, (Fin n → G) → FibreChain k G E (n + 2)} {n : ℕ}
    {a : groupCohomology (Rep.trivial k E k) (n + 2)} {b : groupCohomology (Rep.trivial k G k) n}
    (h : IsTransferIntegral p T a b) (c : k) : IsTransferIntegral p T (c • a) (c • b) := by
  obtain ⟨hT, f, w, rfl, rfl, hw⟩ := h
  refine ⟨hT, c • f, c • w, map_smul _ _ _, map_smul _ _ _, fun g => ?_⟩
  rw [map_smul, map_smul, chainEval_smul, Pi.smul_apply, hw, smul_eq_mul]

/-- The powers of a multiple. -/
theorem cupPow_smul (c : k) (a : groupCohomology (Rep.trivial k E k) 2) :
    ∀ n, cupPow (c • a) n = c ^ (n + 1) • cupPow a n
  | 0 => by rw [zero_add, pow_one]; rfl
  | n + 1 => by
    rw [cupPow, cupPow_smul c a n, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
      ← pow_succ']
    rfl

/-- **Naturality up to the sign of the Euler class.** -/
theorem IsKappaIntegral.eq_pow_smul_map {B G' B' : Type} [Group B] [Group G'] [Group B']
    {p : B →* G} {p' : B' →* G'} {φ : G' →* G} {ψ : B' →* B} {g i : ℕ}
    {ev : groupCohomology (Rep.trivial ℚ B ℚ) 2}
    {κ : groupCohomology (Rep.trivial ℚ G ℚ) (2 * i)} (h : IsKappaIntegral p ev g i κ)
    (hp : Function.Surjective p) (hg : 2 ≤ g) (e : Surface.surfaceGroup g ≃* p.ker)
    (hψ : p.comp ψ = φ.comp p') {c : ℚ} (hc : c * c = 1)
    {b' : groupCohomology (Rep.trivial ℚ G' ℚ) (2 * i)}
    (h' : IsKappaIntegral p'
      (c • groupCohomology.map (A := Rep.trivial ℚ B ℚ) (B := Rep.trivial ℚ B' ℚ) ψ (𝟙 _) 2 ev)
      g i b') :
    b' = c ^ i • groupCohomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ G' ℚ) φ (𝟙 _)
      (2 * i) κ := by
  obtain ⟨T, hv, hint⟩ := h'
  have hv' := hv.smul c
  rw [smul_smul, hc, one_smul] at hv'
  have hint' := hint.smul (c ^ (i + 1))
  have hcc : c ^ (i + 1) * c ^ (i + 1) = 1 := by rw [← mul_pow, hc, one_pow]
  rw [cupPow_smul, smul_smul, hcc, one_smul] at hint'
  have e' := congrArg (c ^ (i + 1) • ·) (h.eq_smul_map hp hg e hψ hv' hint')
  simp only [smul_smul, hcc, one_smul] at e'
  rwa [pow_succ, mul_assoc, hc, mul_one] at e'

end StableMappingClass
