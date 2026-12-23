/-
A barrier for the linearised equation of the potential of a vortex.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.UniformDecay

/-!
# A barrier for the linearised equation

The potential of a vortex `α = P exp g` satisfies `Δ g = κ (|α|² - 1)`, and the linearised equation
for variations of `g` is `2 κ |α|² b - Δ b = f`. A sum of logarithms at the zeros of the vortex is a
bounded function for which the left side is at least one. Its bound depends on the degree only.

## Main results

* `SeibergWitten.PlaneVortex.exists_barrier`: the barrier.
-/

open Complex InnerProductSpace Laplacian
open scoped ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ}

/-- The Laplacian of `log (c + |z|²)`. -/
theorem laplacian_log_add_norm_sq {c : ℝ} (hc : 0 < c) (z : ℂ) :
    Δ (fun w : ℂ => Real.log (c + ‖w‖ ^ 2)) z = 4 * c / (c + ‖z‖ ^ 2) ^ 2 := by
  have h0 (w : ℂ) : 0 < c + ‖w‖ ^ 2 := by positivity
  have h1 (w : ℂ) : HasFDerivAt (fun w : ℂ => c + ‖w‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_add c
  have h2 : fderiv ℝ (fun w : ℂ => Real.log (c + ‖w‖ ^ 2)) =
      fun w => (c + ‖w‖ ^ 2)⁻¹ • (2 • innerSL ℝ) w :=
    funext fun w => ((h1 w).log (h0 w).ne').fderiv
  have h3 : HasFDerivAt (fun w : ℂ => (c + ‖w‖ ^ 2)⁻¹ • (2 • innerSL ℝ) w) _ z :=
    ((hasDerivAt_inv (h0 z).ne').comp_hasFDerivAt z (h1 z)).smul (2 • innerSL ℝ).hasFDerivAt
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, h2, h3.fderiv]
  have h4 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h5 := (h0 z).ne'
  have h6 (v : ℂ) : innerSL ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  simp [Complex.inner, h6]
  rw [h4] at h5 ⊢
  field_simp
  ring

/-- A bounded function on the plane whose negative Laplacian is large on a disc and nowhere very
negative. -/
private theorem exists_bump {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) : ∃ (ξ : ℂ → ℝ) (B : ℝ),
    ContDiff ℝ ∞ ξ ∧ (∀ z, ξ z ∈ Set.Icc 0 B) ∧ (∀ z, Δ ξ z ∈ Set.Icc (-8) θ) ∧
      ∀ z, ‖z‖ ≤ ρ → Δ ξ z ≤ θ - 2 := by
  set R := max 1 (8 / θ)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := one_pos.trans_le hR1
  let L (c : ℝ) (z : ℂ) : ℝ := Real.log (c + ‖z‖ ^ 2)
  have hL {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (L c) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun z => by positivity
  have h1 : 0 < R * ρ ^ 2 := by positivity
  have h2 : 0 < ρ ^ 2 := by positivity
  have hΔ (z : ℂ) : Δ ((2 * ρ ^ 2) • (L (R * ρ ^ 2) - L (ρ ^ 2))) z =
      8 * R * ρ ^ 4 / (R * ρ ^ 2 + ‖z‖ ^ 2) ^ 2 - 8 * ρ ^ 4 / (ρ ^ 2 + ‖z‖ ^ 2) ^ 2 := by
    have h3 := contDiff_infty.1 (hL h1) 2
    have h4 := contDiff_infty.1 (hL h2) 2
    have h5 : ContDiffAt ℝ 2 (L (R * ρ ^ 2) - L (ρ ^ 2)) z := (h3.sub h4).contDiffAt
    rw [laplacian_smul _ h5, h3.contDiffAt.laplacian_sub h4.contDiffAt,
      laplacian_log_add_norm_sq h1, laplacian_log_add_norm_sq h2, smul_eq_mul]
    ring
  have hle (z : ℂ) : 8 * R * ρ ^ 4 / (R * ρ ^ 2 + ‖z‖ ^ 2) ^ 2 ≤ θ := by
    have h3 : 8 ≤ R * θ := (div_le_iff₀ hθ).1 (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)]
    have h4 : (R * ρ ^ 2) ^ 2 ≤ (R * ρ ^ 2 + ‖z‖ ^ 2) ^ 2 := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ R * ρ ^ 4 by positivity)]
  refine ⟨(2 * ρ ^ 2) • (L (R * ρ ^ 2) - L (ρ ^ 2)), 2 * ρ ^ 2 * Real.log R,
    contDiff_const.smul ((hL h1).sub (hL h2)), fun z => ⟨?_, ?_⟩, fun z => ⟨?_, ?_⟩,
    fun z hz => ?_⟩
  · refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.log_le_log (by positivity) ?_))
    gcongr
    exact le_mul_of_one_le_left h2.le hR1
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change Real.log _ - Real.log _ ≤ _
    rw [sub_le_iff_le_add, ← Real.log_mul hR0.ne' (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_add]
    gcongr
    exact le_mul_of_one_le_left (by positivity) hR1
  · rw [hΔ]
    have h3 : 0 ≤ 8 * R * ρ ^ 4 / (R * ρ ^ 2 + ‖z‖ ^ 2) ^ 2 := by positivity
    have h4 : 8 * ρ ^ 4 / (ρ ^ 2 + ‖z‖ ^ 2) ^ 2 ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : (ρ ^ 2) ^ 2 ≤ (ρ ^ 2 + ‖z‖ ^ 2) ^ 2 := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      linarith
    linarith
  · rw [hΔ]
    have : 0 ≤ 8 * ρ ^ 4 / (ρ ^ 2 + ‖z‖ ^ 2) ^ 2 := by positivity
    linarith [hle z]
  · rw [hΔ]
    have h3 : 2 ≤ 8 * ρ ^ 4 / (ρ ^ 2 + ‖z‖ ^ 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : ‖z‖ ^ 2 ≤ ρ ^ 2 := by gcongr
      have h5 : (ρ ^ 2 + ‖z‖ ^ 2) ^ 2 ≤ (ρ ^ 2 + ρ ^ 2) ^ 2 := by gcongr
      nlinarith
    linarith [hle z]

/-- **A barrier** for the linearised equation of the potential of a vortex. It and its Laplacian are
bounded by a constant that depends on the degree only. -/
theorem exists_barrier (hκ : 0 < κ) (m : ℕ) : ∃ B : ℝ, ∀ {q α u : ℂ → ℂ} {P : Polynomial ℂ},
    IsVortex κ q α → P.Monic → P.natDegree = m → ContDiff ℝ ∞ u →
      (∀ z, α z = P.eval z * exp (u z)) → ∃ b : ℂ → ℝ, ContDiff ℝ ∞ b ∧
        ∀ z, b z ∈ Set.Icc κ⁻¹ B ∧ |Δ b z| ≤ B ∧ 1 ≤ 2 * κ * ‖α z‖ ^ 2 * b z - Δ b z := by
  obtain ⟨c, C, hc, hC, hle⟩ := exists_one_sub_norm_sq_le hκ m
  -- the vortex is not small far from its zeros
  set ρ := (2 * m * C) / c + 1 with hρ
  obtain ⟨ξ, B, hξ, hξB, hξ1, hξ2⟩ := exists_bump (ρ := ρ) (θ := (m + 1 : ℝ)⁻¹) (by positivity)
    (by positivity)
  have hB : 0 ≤ m * B := mul_nonneg (Nat.cast_nonneg m) ((hξB 0).1.trans (hξB 0).2)
  refine ⟨2 * κ⁻¹ + m * B + (8 * m + 1), fun {q α u P} h hP hm hu hα => ?_⟩
  have hcard : P.roots.card = m := IsAlgClosed.card_roots_eq_natDegree.trans hm
  have hle' := hle h hP hm hu hα
  obtain ⟨hb, hΔ⟩ := contDiff_sum_translates hξ P.roots
  generalize P.roots = s at *
  have hθ : m * (m + 1 : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  refine ⟨fun z => 2 * κ⁻¹ + (s.map fun a => ξ (z - a)).sum, contDiff_const.add hb, fun z => ?_⟩
  have h0 : 0 ≤ (s.map fun a => ξ (z - a)).sum :=
    Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun a _ => (hξB _).1)
  have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : Δ (fun z => 2 * κ⁻¹ + (s.map fun a => ξ (z - a)).sum) z =
      (s.map fun a => Δ ξ (z - a)).sum := by
    have h2 := (contDiff_const (c := 2 * κ⁻¹)).contDiffAt.laplacian_add
      (contDiff_infty.1 hb 2).contDiffAt (x := z)
    rw [← hΔ, ← zero_add (Δ (fun z => (s.map fun a => ξ (z - a)).sum) z)]
    exact h2.trans (congrArg (· + _) (congrFun laplacian_const z))
  rw [h1]
  have hle1 (t : Multiset ℂ) : (t.map fun a => Δ ξ (z - a)).sum ≤ t.card * (m + 1 : ℝ)⁻¹ := by
    simpa using Multiset.sum_le_card_nsmul (t.map fun a => Δ ξ (z - a)) (m + 1 : ℝ)⁻¹
      (Multiset.forall_mem_map_iff.2 fun a _ => (hξ1 _).2)
  refine ⟨⟨by linarith, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · have h1 := Multiset.sum_le_card_nsmul (s.map fun a => ξ (z - a)) B
      (Multiset.forall_mem_map_iff.2 fun a _ => (hξB _).2)
    rw [Multiset.card_map, hcard, nsmul_eq_mul] at h1
    linarith
  · have h1 := Multiset.card_nsmul_le_sum (s := s.map fun a => Δ ξ (z - a)) (a := -8)
      (Multiset.forall_mem_map_iff.2 fun a _ => (hξ1 _).1)
    rw [Multiset.card_map, hcard, nsmul_eq_mul] at h1
    linarith
  · have h1 := hle1 s
    rw [hcard] at h1
    linarith
  · by_cases hz : ∃ a ∈ s, ‖z - a‖ ≤ ρ
    · obtain ⟨a, ha, haz⟩ := hz
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
      have h2 := hle1 t
      rw [Multiset.card_cons] at hcard
      rw [Multiset.map_cons, Multiset.sum_cons]
      have h3 := hξ2 _ haz
      have h4 : 0 ≤ 2 * κ * ‖α z‖ ^ 2 * (2 * κ⁻¹ + ((a ::ₘ t).map fun a => ξ (z - a)).sum) := by
        positivity
      have h5 : (t.card : ℝ) + 1 = m := mod_cast hcard
      rw [← h5] at hθ h2 h3
      linarith
    · push Not at hz
      have h2 := hle1 s
      have h3 := Multiset.sum_le_card_nsmul (s.map fun a => C * Real.exp (-c * ‖z - a‖))
        (C * Real.exp (-c * ρ)) (Multiset.forall_mem_map_iff.2 fun a ha => by
          have := (hz a ha).le
          rw [neg_mul, neg_mul]
          gcongr)
      rw [Multiset.card_map, hcard, nsmul_eq_mul] at h3
      rw [hcard] at h2
      have h4 : m * (C * Real.exp (-c * ρ)) ≤ 1 / 2 := by
        have h5 : c * ρ = 2 * m * C + c := by rw [hρ]; field_simp
        have h6 : 2 * m * C ≤ Real.exp (c * ρ) := by linarith [Real.add_one_le_exp (c * ρ)]
        have h7 : Real.exp (c * ρ) * Real.exp (-c * ρ) = 1 := by
          rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
        linarith [mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-c * ρ)).le]
      have h5 : 1 / 2 ≤ ‖α z‖ ^ 2 := by linarith [hle' z]
      have h6 : 2 ≤ 2 * κ * ‖α z‖ ^ 2 * (2 * κ⁻¹ + (s.map fun a => ξ (z - a)).sum) :=
        calc 2 = 2 * κ * (1 / 2) * (2 * κ⁻¹) := by field_simp
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_right h0
      linarith

end SeibergWitten.PlaneVortex
