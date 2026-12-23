/-
The solutions of the curvature equation in a tube far from the sheets of an end.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.NearCore

/-!
# The solutions far from the sheets

In a linear tube at an end with many sheets the solutions of the curvature equation are close to the
vacuum at a distance from the sheets.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_sub_vacuumForm_le`.
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open StableMappingClass.Moduli Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ : ℝ}

/-- Without zeros the potential vanishes. -/
theorem potential_one (hκ : 0 < κ) : potential κ 1 = fun _ => 0 := by
  have h : realConnection (fun _ => 0) = fun _ => 0 := funext fun z => by
    simp [realConnection, wirtingerBar]
  refine potential_eq hκ monic_one contDiff_const ?_
  simp only [h, eval_one, Real.exp_zero, ofReal_one, mul_one]
  exact ⟨contDiff_const, contDiff_const, fun z => by simp [dbar, wirtingerBar], fun z => by
    simp [wirtinger], fun z => by simp, by simp⟩

/-- The polynomials in lengths `ρ⁻¹`. -/
theorem eval_sheetPolynomial_mul {m : ℕ} (a : Fin m → ℂ → ℂ) (ρ : ℝ) (b z : ℂ) :
    (sheetPolynomial ρ a b).eval (ρ * z) = ρ ^ m * (sheetPolynomial 1 a b).eval z := by
  simp only [sheetPolynomial, eval_prod, eval_sub, eval_X, eval_C, ofReal_one, one_mul, ← mul_sub]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e} {ν : ℝ}

/-- **The solutions in a tube** are near the vacuum far from the sheets. -/
theorem IsSheets.exists_norm_sub_vacuumForm_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hT : T.IsAdapted he u v b₀) (hκ : 0 < κ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {ς S : ℝ} (hς : ς = 1 ∨ ς = -1) {m : ℕ}
    {a : Fin m → ℂ → ℂ} (ha : IsSheets T.period (ς * ν * T.period) S a) (k : ℝ) {d : ℝ}
    (hd : 0 < d) : ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (g : ℂ → ℂ → ℝ) (σ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      IsNearPotential κ ρ T.period (ς * ν * T.period) S 1 (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ s p, S + d < ς * s → ‖p.2‖ < T.radius →
      (∀ i, d ≤ ‖exp (-(ν * p.1 * I)) * p.2 - a i ⟨ς * s, ς * p.1⟩‖) →
      (∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), σ x.1 (T x.2) = orbitSpinor (exp (k * x.2.1 * I) *
        (sheetPolynomial 1 a ⟨ς * x.1, ς * x.2.1⟩).eval (exp (-(ν * x.2.1 * I)) * x.2.2))) →
      ‖tubeForm ν k ρ (fun b => g (ς * b)) s p - vacuumForm he u (fun _ => v) σ s (T p)‖ ≤ C / ρ ∧
        ‖tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p -
          (ρ * √(2 * κ) / ‖σ s (T p)‖) • σ s (T p)‖ ≤ C / ρ := by
  obtain ⟨C, ρ₀, h0, h⟩ := ha.exists_norm_field_sub_le T.period_pos hκ hς (J := ∅) (by simp) hd ν k
  refine ⟨C, ρ₀, fun ρ g σ hρ hg hgv s p hs hp hpd hσ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le (h0.trans hρ)
  obtain ⟨h1, h2, h3⟩ := h ρ g hρ hg hgv s p hs fun i _ => hpd i
  have h4 (b w : ℂ) : ∏ i ∈ (∅ : Finset (Fin m))ᶜ, (w - ρ * a i (ς * b)) =
      (sheetPolynomial ρ a (ς * b)).eval w := by
    simp [sheetPolynomial, eval_prod]
  simp only [h4, Finset.card_empty, pow_zero, potential_one hκ, zero_sub, Real.exp_zero, ofReal_one,
    mul_one] at h1 h2 h3
  -- the section in the flat coordinates
  have h5 : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), σ x.1 (T x.2) = (ρ ^ m)⁻¹ • orbitSpinor
      (exp (k * x.2.1 * I) * (sheetPolynomial ρ a (ς * (flatPoint ν ρ x.1 x.2).1)).eval
        (flatPoint ν ρ x.1 x.2).2) := hσ.mono fun x hx => by
    have h6 : ς * (flatPoint ν ρ x.1 x.2).1 = ⟨ς * x.1, ς * x.2.1⟩ := by
      refine Complex.ext ?_ ?_ <;> simp [flatPoint]
    have h7 := eval_sheetPolynomial_mul a ρ ⟨ς * x.1, ς * x.2.1⟩ (exp (-(ν * x.2.1 * I)) * x.2.2)
    rw [← mul_assoc] at h7
    rw [hx, ← orbitSpinor_ofReal_mul, h6, flatPoint, h7]
    congr 1
    have h8 := ofReal_ne_zero.2 hρ0.ne'
    push_cast
    field_simp
  constructor
  · rw [vacuumForm_eq_tubeForm hν hp hT hn hn1 hρ0 (P := fun b => sheetPolynomial ρ a (ς * b)) ?_ h1
      (by positivity) h5]
    · exact h2
    · exact (ha.differentiableAt_prod (by linarith) (∅ : Finset (Fin m))ᶜ).congr_of_eventuallyEq
        (.of_forall fun c => (h4 c.1 c.2).symm)
  · refine le_trans (le_of_eq (congrArg (fun x => ‖_ - x‖) ?_)) h3
    rw [h5.self_of_nhds, norm_smul, norm_orbitSpinor, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I,
      one_mul, smul_smul, Real.norm_of_nonneg (by positivity)]
    have h6 := norm_ne_zero_iff.2 h1
    congr 1
    field_simp

end SeibergWitten.VortexEnd
