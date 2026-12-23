/-
Couplings of functions on a strip and vortices that end at points of the strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WidePoints
import Canon.Lemmas.SeibergWitten.VortexSurface.StripModes

/-!
# Couplings that end at points of a strip

A coupling of functions on a strip and variations of vortices can be switched off near finitely many
points of the strip. Where it changes there is one more term in the equations. It is small against
the equation on the strip near the points.

## Main result

* `SeibergWitten.VortexSurface.exists_cutoff_forall_isStripLift`
-/

open Complex FloerAnalysis Manifold MeasureTheory Metric SeibergWitten.DiscSurface Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The symbol of the operator on the strip. -/
private theorem norm_symbol_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : ℂ →L[ℝ] ℝ)
    (x : E) : ‖φ I • x - I • φ 1 • x‖ ≤ ‖φ‖ * ‖x‖ := by
  set w : ℂ := φ 1 • 1 + φ I • I with hw
  have h1 : φ I • x - I • φ 1 • x = (-I * w) • x := by
    rw [← Complex.coe_smul (φ I), ← Complex.coe_smul (φ 1), smul_smul, ← sub_smul, hw]
    congr 1
    simp only [real_smul]
    linear_combination (φ I : ℂ) * I_sq
  have h2 : φ w = ‖w‖ ^ 2 := by
    rw [hw, map_add, map_smul, map_smul, Complex.sq_norm, Complex.normSq_apply]
    simp
  have h3 := (le_abs_self _).trans (φ.le_opNorm w)
  rw [h1, norm_smul, norm_mul, norm_neg, norm_I, one_mul]
  rw [h2, sq] at h3
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  rcases (norm_nonneg w).eq_or_lt with h4 | h4
  · exact h4 ▸ norm_nonneg φ
  · exact le_of_mul_le_mul_right h3 h4

/-- **A coupling of strips and vortices can end at finitely many points of the strip.** There is a
cut-off function `θ`, zero near the points, such that the terms with the derivatives of `θ` are
small. The field `V` enters only where the function `q` is not zero, up to a small part. The
function is the same for all equations on the strip with a bounded potential near the points, and
for all curves over the strip with the bound `N` for the values of their equations. -/
theorem exists_cutoff_forall_isStripLift (Y : Type*) [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] (g : ℕ) {Q : Set ℂ} (hQ : Q.Finite) {s η : ℝ} (hs : 0 < s)
    (hη : 0 < η) (C₀ M N : ℝ) :
    ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, θ z ∈ Icc 0 1) ∧
      (∃ r > 0, ∀ z ∈ thickening r Q, θ z = 0) ∧ (∀ z ∉ thickening s Q, θ z = 1) ∧
      ∀ (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g))
        (m c : Fin g → ℝ × ℝ →ᵇ ℝ), (∀ z ∈ thickening s Q, ‖wideField S m c z‖ ≤ C₀) →
        let n (a : ℂ → EuclideanSpace ℂ (Fin g)) : ℝ :=
          √(∫ z in thickening s Q, (‖a z‖ ^ 2 + ‖wideOperator S m c a z‖ ^ 2))
        (∀ a, ContDiff ℝ ∞ a → √(∫ z, ‖(1 - θ z) • a z‖ ^ 2) ≤ η * n a) ∧
        ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
          {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
          {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
          {σ P B : ℝ → Y → ℍ[ℝ]} {d κ K : ℝ} {foot : ℝ × Y → ℝ × Y}
          {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {f : ℂ → ℝ} {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
          {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
          {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
          {q : ℝ → Y → ℝ} {γ : ℝ}, IsStripLift he u v Ω σ P B d foot K W π L L' A A' C →
          IsCurveSetting he u v Ω σ P B d foot R →
          (∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω) →
          IsTransverseSection he u v σ → IsProfile κ f → 0 < κ →
          (∀ (w : ℝ → Y → ℍ[ℝ]) (a : ℂ → EuclideanSpace ℂ (Fin g)), IsTestField univ w →
            (∀ i, IsPlaneTest (W i) fun z => a z i) →
            (∀ t y, σ t y = 0 → w t y = L' (t, y) (a (π (t, y)))) →
              curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ N ^ 2 * ∫ z, ‖a z‖ ^ 2) →
          HasBoundedDerivs e q →
          (∀ t y, σ t y = 0 → π (t, y) ∈ thickening s Q → q t y = 1) → 0 < γ →
          ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (a b : ℂ → EuclideanSpace ℂ (Fin g)) (V : ℝ → Y → SpinorPair),
            ρ₀ ≤ ρ → ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
            (∀ i, IsPlaneTest (W i) fun z => θ z • b z i) → (∀ z, ‖b z‖ ≤ M * ‖a z‖) →
            IsTestField univ V →
              |∫ p : ℝ × Y, ⟪V p.1 p.2, stripComode he u κ f σ d foot π L' ρ
                  (fun z => fderiv ℝ θ z I • b z - I • fderiv ℝ θ z 1 • b z) p.1 p.2⟫
                    ∂(volume.prod (frameVolume e))| ≤
                (η * pathMean e (fun t y => q t y • V t y) + γ * pathMean e V) * n a := by
  obtain ⟨k, hk, hkN, hk1⟩ : ∃ k : ℝ, 0 < k ∧ 2 * |N| * |M| ≤ k ∧ 1 ≤ k :=
    ⟨2 * |N| * |M| + 1, by positivity, by linarith, le_add_of_nonneg_left (by positivity)⟩
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := exists_cutoff_forall_wideOperator_le (d := g) hQ hs
    (η := (η / k) ^ 2) (by positivity) C₀
  have hθc : HasCompactSupport fun z => 1 - θ z :=
    .intro hQ.isBounded.thickening.isCompact_closure fun z hz => by
      rw [h4 z fun h => hz (subset_closure h), sub_self]
  have hθ' (z : ℂ) (hz : θ z = 0 ∨ θ z = 1) : fderiv ℝ θ z = 0 := by
    rcases hz with hz | hz
    · exact IsLocalMin.fderiv_eq_zero (.of_forall fun x => hz ▸ (h2 x).1)
    · exact IsLocalMax.fderiv_eq_zero (.of_forall fun x => hz ▸ (h2 x).2)
  have hθd : HasCompactSupport fun z => fderiv ℝ θ z :=
    hθc.mono fun z hz h => hz (hθ' z (.inr (sub_eq_zero.1 h).symm))
  have hθd' : Continuous fun z => fderiv ℝ θ z := h1.continuous_fderiv (by simp)
  obtain ⟨r, hr, hr'⟩ := hQ.isCompact.exists_thickening_subset_open
    (isOpen_interior (s := {z | θ z = 0})) fun q hq => mem_interior_iff_mem_nhds.2 (h3 q hq)
  refine ⟨θ, h1, h2, ⟨r, hr, hr'.trans interior_subset⟩, h4, fun S m c hS => ?_⟩
  intro n
  have hn0 (a : ℂ → EuclideanSpace ℂ (Fin g)) : 0 ≤ n a := Real.sqrt_nonneg _
  have key {a b : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ContDiff ℝ ∞ a) {M : ℝ}
      (hb : ∀ z, ‖b z‖ ^ 2 ≤ M ^ 2 * ((‖fderiv ℝ θ z‖ ^ 2 + (1 - θ z) ^ 2) * ‖a z‖ ^ 2)) :
      √(∫ z, ‖b z‖ ^ 2) ≤ |M| * (η / k * n a) := by
    have h6 : Integrable fun z => (‖fderiv ℝ θ z‖ ^ 2 + (1 - θ z) ^ 2) * ‖a z‖ ^ 2 := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.mul_right ?_)
      · exact ((hθd'.norm.pow 2).add ((continuous_const.sub h1.continuous).pow 2)).mul
          (ha.continuous.norm.pow 2)
      · exact (hθd.comp_left (g := fun x => ‖x‖ ^ 2) (by simp)).add
          (hθc.comp_left (g := fun x => x ^ 2) (by simp))
    rw [← Real.sqrt_sq (div_pos hη hk).le, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
      (h6.const_mul _) (.of_forall hb)).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h5 S m c hS a ha) (sq_nonneg M)
  have hηk : η / k ≤ η := div_le_self hη.le hk1
  refine ⟨fun a ha => ?_, fun {e he u v Ω σ P B d κ K foot R f W π L L' A A' C q γ} h hS' hΩ hσ hf
    hκ hN hq hqU hγ => ?_⟩
  · refine (key (M := 1) ha fun z => ?_).trans ?_
    · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
    · rw [abs_one, one_mul]
      exact mul_le_mul_of_nonneg_right hηk (hn0 a)
  · obtain ⟨ρ₀, h6⟩ := h.exists_abs_integral_stripComode_le hS' hΩ hσ hf hκ hN hq hqU
      (γ := γ / (|M| * (η / k) + 1)) (by positivity)
    refine ⟨ρ₀, fun ρ a b V hρ ha hb hbW hba hV => ?_⟩
    have h7 := h6 ρ (fun z => fderiv ℝ θ z I • b z - I • fderiv ℝ θ z 1 • b z) V hρ (fun i => ?_)
      (fun z hz => by simp [hθ' z (.inr (h4 z hz))]) hV
    · refine h7.trans ((mul_le_mul_of_nonneg_left (key (M := M) ha fun z => ?_) ?_).trans ?_)
      · refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_symbol_le _ _).trans
          (mul_le_mul_of_nonneg_left (hba z) (norm_nonneg _))) 2).trans ?_
        nlinarith [mul_nonneg (sq_nonneg M) (mul_nonneg (sq_nonneg (1 - θ z)) (sq_nonneg ‖a z‖))]
      · have := pathMean_nonneg (e := e) V
        have := pathMean_nonneg (e := e) fun t y => q t y • V t y
        positivity
      · have h8 : 2 * |N| * (|M| * (η / k)) ≤ η := by
          rw [← mul_assoc, mul_div_assoc', div_le_iff₀ hk, mul_comm η]
          exact mul_le_mul_of_nonneg_right hkN hη.le
        have h9 : γ / (|M| * (η / k) + 1) * (|M| * (η / k)) ≤ γ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
        refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_right h8 (pathMean_nonneg _))
          (mul_le_mul_of_nonneg_right h9 (pathMean_nonneg _))) (hn0 a))
        ring
    · have h7 : Function.support (fun z =>
          (fderiv ℝ θ z I • b z - I • fderiv ℝ θ z 1 • b z) i) ⊆
            Function.support fun z => θ z • b z i := fun z hz h0 => hz (by
        rcases smul_eq_zero.1 h0 with h0 | h0
        · simp [hθ' z (.inl h0)]
        · simp [h0])
      refine ⟨?_, (hbW i).hasCompactSupport.mono h7,
        (closure_mono h7).trans (hbW i).tsupport_subset⟩
      have h8 (v : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ θ z v :=
        (h1.fderiv_right (by simp)).clm_apply contDiff_const
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin g => ℂ) i).contDiff.comp
        (((h8 I).smul hb).sub (((h8 1).smul hb).const_smul I))

end SeibergWitten.VortexSurface
