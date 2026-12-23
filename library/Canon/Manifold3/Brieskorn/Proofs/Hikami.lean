/-
The quantum invariant of Brieskorn homology spheres as a radial limit: proof.
-/
import Canon.Bridge.Proofs.WRT.StarSurgery.BrieskornLink
import Canon.Lemmas.EichlerIntegral.BrieskornSign
import Canon.Lemmas.QuantumModular.ThetaCuspForm
import Canon.Manifold3.Brieskorn.Statements

/-!
# The quantum invariant of Brieskorn homology spheres: proof
-/

open Filter Topology Complex MatrixGroups EichlerIntegral
open scoped Manifold ContDiff

namespace Manifold3

/-- **Hikami.**  The invariant of a Brieskorn homology sphere is, up to elementary factors, the
radial limit of its Eichler integral, which is quantum modular.

Route: two formulas are compared, as in the source. Lawrence and Rozansky's for the invariant is the
surgery formula (`WRT.IsHomologySphereValue.sub_one_mul_eq_brieskornValue`) for the star of Euler
number `1 / (p₀ p₁ p₂)` that the Seifert blocks of the link give
(`WRT.isHomologySphereValue_brieskorn_iff`). The Gauss sum is `WRT.sum_exp_neg_sq`; the other sum,
with the generating function of `χ` and without the terms that `N` divides, is
`EichlerIntegral.sum_gaussPole_eq`. The radial limit at `1/N`, in the source a value of an
`L`-function, is the finite sum of `EichlerIntegral.tendsto_brieskornEichler`.

Departure: the quantum modularity, on a congruence subgroup, comes from the period integral of the
theta series (`EichlerIntegral.exists_brieskornEichler_limit`), in place of Hikami's nearly modular
vector of `SL(2, ℤ)`; the transformation of the theta series by Gauss sums gives the cusp form
(`EichlerIntegral.exists_isCuspFormOfRealWeight_series`). -/
theorem hikami_brieskornHomologySphere_proved (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hlt : ∑ i, (1 : ℚ) / p i < 1) :
    let P : ℕ := p 0 * p 1 * p 2
    let r : (Fin 3 → ℤˣ) → ℤ := fun e =>
      P + e 0 * (p 1 * p 2 : ℕ) + e 1 * (p 0 * p 2 : ℕ) + e 2 * (p 0 * p 1 : ℕ)
    let χ : ℤ → ℂ := fun n => QuantumModular.brieskornSign p (fun _ => 1) n
    let θ : ℂ → ℂ := fun τ =>
      ∑' n : ℕ, χ (n + 1) * exp (2 * Real.pi * I * τ * (n + 1) ^ 2 / (4 * P))
    let Φ : UpperHalfPlane → ℂ := fun τ =>
      1 / 2 * ∑' n : ℤ, (n : ℂ) * χ n * exp (2 * Real.pi * I * τ * n ^ 2 / (4 * P))
    (∀ (e : Fin 3 → ℤˣ) (n : ℤ), n ≡ r e [ZMOD 2 * P] →
        χ n = -((e 0 * e 1 * e 2 : ℤˣ) : ℂ)) ∧
      (∀ n : ℤ, χ (-n) = -χ n ∧ χ (n + 2 * P) = χ n) ∧
      (∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
        ModularForm.IsCuspFormOfRealWeight (3 / 2) Γ v Φ) ∧
      ∃ f : ℚ → ℂ,
        (∀ x : ℚ, Tendsto (fun t : ℝ => θ ((x : ℂ) + t * I)) (𝓝[>] 0) (𝓝 (f x))) ∧
          (∃ c : ℚ, ∀ N : ℕ, 2 ≤ N →
            ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
                [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
              IsBrieskornManifold p M o →
                ∀ τ : ℂ, WRT.IsHomologySphereValue (exp (2 * Real.pi * I / N)) M o τ ↔
                  (exp (2 * Real.pi * I / N) - 1) * τ =
                    1 / 2 * exp (2 * Real.pi * I * c / N) * f (1 / N)) ∧
          ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
            QuantumModular.IsQuantumModularForm (1 / 2) Γ v f := by
  intro P r χ θ Φ
  have hp0 : ∀ i, 0 < p i := fun i => by linarith [hp i]
  have hP0 : 0 < P := Nat.mul_pos (Nat.mul_pos (hp0 0) (hp0 1)) (hp0 2)
  have hsum : ∀ n, χ n = ∑ e : Fin 3 → ℤˣ,
      if n ≡ r e [ZMOD 2 * P] then -((e 0 * e 1 * e 2 : ℤˣ) : ℂ) else 0 := fun n => by
    simp [χ, r, P, QuantumModular.brieskornSign]
  have hχ : χ = brieskornChi (p 0) (p 1) (p 2) :=
    funext fun n => (hsum n).trans (sum_signs_eq_brieskornChi p n)
  refine ⟨fun e n hn => (hsum n).trans (sum_signs_eq_of_modEq hp hcop hlt e n hn),
    fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hχ, brieskornChi_neg]
  · rw [hχ]
    simpa [P] using brieskornChi_periodic (p 0) (p 1) (p 2) n
  · have : NeZero (2 * (p 0 * p 1 * p 2)) := ⟨(Nat.mul_pos two_pos hP0).ne'⟩
    obtain ⟨Γ, v, hv⟩ := exists_isCuspFormOfRealWeight_series (M := 2 * (p 0 * p 1 * p 2))
      (u := -1) (even_two_mul _) ⟨0, by norm_num⟩
      (periodicLift_mem_of_odd (χ := χ) (by rw [hχ]; exact brieskornChi_periodic _ _ _)
        (fun n => by rw [hχ, brieskornChi_neg]))
    refine ⟨Γ, v, ?_⟩
    convert hv using 1
    funext τ
    set b : ℕ → ℂ := fun n =>
      (n : ℂ) * χ n * exp (2 * Real.pi * I * (τ : ℂ) * (n : ℂ) ^ 2 / (4 * P))
    have hs : series 1 (periodicLift (2 * (p 0 * p 1 * p 2)) χ) (τ : ℂ) = ∑' n, b n := by
      rw [series_periodicLift 1 (by rw [hχ]; exact brieskornChi_periodic _ _ _)]
      refine tsum_congr fun n => ?_
      simp only [b, pow_one]
      congr 2
      simp only [P]
      push_cast
      field_simp
      ring
    have hsum : Summable b := by
      refine (summable_series 1 (periodicLift (2 * (p 0 * p 1 * p 2)) χ) τ.im_pos).congr fun n => ?_
      have hl := periodicLift_intCast (M := 2 * (p 0 * p 1 * p 2))
        (by rw [hχ]; exact brieskornChi_periodic _ _ _ : Function.Periodic χ _) (n : ℤ)
      rw [Int.cast_natCast] at hl
      simp only [b, pow_one, hl]
      congr 2
      simp only [P]
      push_cast
      field_simp
      ring
    set F : ℤ → ℂ := fun n =>
      (n : ℂ) * χ n * exp (2 * Real.pi * I * (τ : ℂ) * (n : ℂ) ^ 2 / (4 * P))
    have hneg : ∀ n : ℕ, F (-n) = b n := fun n => by
      simp only [F, b]
      rw [hχ, brieskornChi_neg]
      push_cast
      ring_nf
    have hnat : ∀ n : ℕ, F n = b n := fun n => by simp [F, b]
    have hb0 : b 0 = 0 := by simp [b]
    have hF := HasSum.of_nat_of_neg_add_one (f := F)
      (hsum.hasSum.congr_fun hnat)
      (((hasSum_nat_add_iff' 1).2 hsum.hasSum).congr_fun fun n => by
        rw [← hneg]; push_cast; rfl)
    show 1 / 2 * ∑' n, F n = _
    rw [hF.tsum_eq, hs, Finset.sum_range_one, hb0, sub_zero]
    ring
  have : NeZero (2 * (p 0 * p 1 * p 2)) := ⟨(Nat.mul_pos two_pos hP0).ne'⟩
  obtain ⟨f, hf, hval, hmod⟩ := exists_brieskornEichler_limit (p 0) (p 1) (p 2)
    ⟨r fun _ => 1, by
      have h1 : χ (r fun _ => 1) = -(((1 : ℤˣ) * 1 * 1 : ℤˣ) : ℂ) :=
        (hsum _).trans (sum_signs_eq_of_modEq hp hcop hlt (fun _ => 1) _ rfl)
      rw [← hχ, h1]
      simp⟩
  refine ⟨f, fun x => ?_, ?_, hmod⟩
  · simpa only [θ, hχ] using hf x
  obtain ⟨c, hc⟩ := WRT.isHomologySphereValue_brieskorn_iff p hp hcop
    (hyperbolic_of_sum_lt_one hp0 hlt)
  refine ⟨c, fun N hN M _ _ _ o hM τ => ?_⟩
  rw [show f (1 / N) = WRT.brieskornRadialSum (p 0) (p 1) (p 2) N from
    hval N (zero_lt_two.trans_le hN)]
  exact hc N hN M o hM τ

end Manifold3
