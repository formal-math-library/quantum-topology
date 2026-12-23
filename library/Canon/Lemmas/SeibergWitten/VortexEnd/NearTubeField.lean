/-
The linear estimates in tubes for approximate solutions of the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.EndField
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowGauge

/-!
# Estimates in tubes for approximate solutions

The estimates for the linearised Seiberg-Witten equations and their adjoint at the field `P exp g`
in a linear tube hold for fields that are close to it after a change of gauge.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_pathMean_le_of_isNearTubeField`: ends with many sheets.
* `SeibergWitten.VortexEnd.exists_pathMean_le_of_isNearTubeField`: cylinders with multiplicity.
-/

open Complex Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {c : ℝ}
  (hc : c = 1 ∨ c = -1)

include hu hu0 hc

/-- An estimate for a field gives one for the fields that are close to it after a change of
gauge. -/
private theorem pathMean_le_of_gauge {Ω : Set (ℝ × Y)} {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {A φ A₀ φ₀ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (h0 : ∀ W, IsTestField Ω W → pathMean e W ≤ K * pathMean e (pathHessian he u c A₀ φ₀ W))
    (h : ∀ q ∈ Ω, ‖A q.1 q.2 - (A₀ q.1 q.2 - 2 * pathGradient e θ q.1 q.2)‖ ≤ δ ∧
      ‖φ q.1 q.2 - spinorSMul (direction he u q.2) (exp (θ q.1 q.2 * I)) (φ₀ q.1 q.2)‖ ≤ δ)
    (hV : IsTestField Ω V) :
    pathMean e V ≤ 2 * K * (pathMean e (pathHessian he u c A φ V) + δ * pathMean e V) := by
  obtain ⟨W, hW, h1, h2, -⟩ := hV.exists_gauge (he := he) hu hu0 hθ
  have h3 := h0 W hW
  simp only [pathMean, h1, h2] at h3
  have h4 := (hV.pathHessian (he := he) hu hu0 hA hφ c).isCompactPath.norm_le_add he
    hV.isCompactPath (h := pathHessian he u c (fun t y => A₀ t y - 2 * pathGradient e θ t y)
      (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ₀ t y)) V) zero_le_one
    (c := 2 * δ) (by positivity) fun t y => ?_
  · refine h3.trans ?_
    have h5 : 0 ≤ pathMean e (pathHessian he u c A φ V) := Real.sqrt_nonneg _
    have h6 := mul_le_mul_of_nonneg_left h4.1 hK
    rw [one_mul] at h6
    refine h6.trans ?_
    nlinarith [mul_nonneg hK h5]
  · rw [pathHessian_eq_add A φ, one_mul]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (norm_fieldTerm_le hc (dotProduct_direction_self he u (hu0 y)) _ _ _).trans ?_
    by_cases hq : V t y = 0
    · simp [hq]
    · have h5 := h (t, y) (hV.2.2 (subset_tsupport _ hq))
      rw [norm_sub_rev, norm_sub_rev _ (A t y)]
      exact mul_le_mul_of_nonneg_right (by linarith [h5.1, h5.2]) (norm_nonneg _)

variable {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e} {κ ν : ℝ} (hκ : 0 < κ)
  (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hκ hT hν

/-- An estimate for the field `P exp g` in a tube gives one for the fields close to it. -/
private theorem pathMean_le_of_isNearTubeField {ς S r ρ ε K δ M : ℝ} (hς : ς = 1 ∨ ς = -1) {m : ℕ}
    {a : Fin m → ℂ → ℂ} (ha : IsSheets T.period (ς * ν * T.period) S a) {g : ℂ → ℂ → ℝ}
    (hg : IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g)
    (hgv : IsEndVortex κ ρ S (sheetPolynomial ρ a) g) (hr : r ≤ T.radius) (hδ : 0 ≤ δ) {D : Set ℝ}
    (hD : ∀ s ∈ D, S < ς * s) {A φ : ℝ → Y → ℍ[ℝ]}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (h : IsNearTubeField he u T κ ν ρ δ M {q | q.1 ∈ D ∧ ‖q.2.2‖ < r}
      (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) A φ)
    (hK : ∀ (k : ℝ) (A₀ φ₀ : ℝ → Y → ℍ[ℝ]) (W : ℝ → Y → SpinorPair),
      exp (k * T.period * I) = exp (m * ν * T.period * I) →
      (∀ s p, S < ς * s → ‖p.2‖ < r → A₀ s (T p) = tubeForm ν k ρ (fun b => g (ς * b)) s p ∧
        φ₀ s (T p) = tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b))
          (fun b => g (ς * b)) s p) → IsTestField {q | q.1 ∈ D ∧ q.2 ∈ T.image r} W →
        pathMean e W ≤ K * pathMean e (pathHessian he u c A₀ φ₀ W))
    {V : ℝ → Y → SpinorPair} (hV : IsTestField {q | q.1 ∈ D ∧ q.2 ∈ T.image r} V) :
    pathMean e V ≤ 2 * |K| * (pathMean e (pathHessian he u c A φ V) + δ * pathMean e V) := by
  obtain ⟨k, θ, -, hk, hθ, -, h⟩ := h
  have hk' : exp (k * T.period * I) = exp (m * ν * T.period * I) := by
    rw [hk 0, (monic_sheetPolynomial ..).2]
  obtain ⟨A₀, φ₀, h0⟩ := ha.exists_solution hT (contMDiff_direction he u hu hu0) hν hκ.le hς hk' hg
    hgv (θ := fun _ _ => 0) contMDiff_const
  have h1 (s : ℝ) (p : ℝ × ℂ) (hs : S < ς * s) (hp : ‖p.2‖ < r) :
      A₀ s (T p) = tubeForm ν k ρ (fun b => g (ς * b)) s p ∧ φ₀ s (T p) = tubeSpinor κ ν k ρ
        (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p := by
    obtain ⟨h1, h2, -⟩ := h0 s p hs (hp.trans_le hr)
    rw [pathGradient_time fun _ => 0] at h1
    exact ⟨by simpa using h1, by simpa [spinorSMul] using h2⟩
  refine pathMean_le_of_gauge hu hu0 hc (abs_nonneg K) hδ hA hφ hθ (A₀ := A₀) (φ₀ := φ₀)
    (fun W hW => (hK k A₀ φ₀ W hk' h1 hW).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _))) ?_ hV
  rintro ⟨s, -⟩ ⟨hs, p, hp, rfl⟩
  obtain ⟨h2, h3⟩ := h1 s p (hD s hs) hp
  rw [h2, h3]
  exact h s p ⟨hs, hp⟩

variable [T2Space Y] (hi : Irrational (ν * T.period / (2 * Real.pi)))
include hi

/-- **The estimate near an end with many sheets** for approximate solutions. -/
theorem IsSheets.exists_pathMean_le_of_isNearTubeField {ς S₀ : ℝ} (hς : ς = 1 ∨ ς = -1) {m : ℕ}
    {a : Fin m → ℂ → ℂ} (ha : IsSheets T.period (ς * ν * T.period) S₀ a)
    (hr : c = 1 → IsNonresonant T.period (ς * ν * T.period) S₀ a) :
    ∃ K S₁ ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ S₀ ≤ S₁ ∧ ∀ (ρ S r δ M : ℝ) (g : ℂ → ℂ → ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      (V : ℝ → Y → SpinorPair), 1 ≤ ρ → S₁ ≤ S → r ≤ T.radius → 0 ≤ δ →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
        IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g →
        IsEndVortex κ ρ S (sheetPolynomial ρ a) g →
        IsNearTubeField he u T κ ν ρ δ M {q | S < ς * q.1 ∧ ‖q.2.2‖ < r}
          (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) A φ →
        IsTestField {q | S < ς * q.1 ∧ q.2 ∈ T.image r} V →
          pathMean e V ≤ K * (pathMean e (pathHessian he u c A φ V) + δ * pathMean e V) := by
  obtain ⟨K, ε, S₁, hε, hS, hK⟩ := ha.exists_pathMean_le hT (contMDiff_direction he u hu hu0)
    (fun t => (hν t).1) (fun t => (hν t).2) hς hκ hi hc hr
  exact ⟨2 * |K|, S₁, ε, by positivity, hε, hS, fun ρ S r δ M g A φ V hρ hS1 hr hδ hA hφ hg hgv h =>
    pathMean_le_of_isNearTubeField hu hu0 hc hκ hT hν hς (ha.mono (hS.trans hS1)) hg hgv hr hδ
      (D := {s | S < ς * s}) (fun s hs => hs) hA hφ h fun k A₀ φ₀ W hk h1 hW =>
        hK ρ S k r g A₀ φ₀ W hρ hS1 hr hk hg h1 hW.1 hW.2.1 hW.2.2⟩

/-- **The estimate near a cylinder with multiplicity** for approximate solutions. -/
theorem exists_pathMean_le_of_isNearTubeField (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (ρ S r δ M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), 1 ≤ ρ → r ≤ T.radius → 0 ≤ δ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsNearTubeField he u T κ ν ρ δ M {q | |q.1| < S ∧ ‖q.2.2‖ < r} (fun _ => X ^ m)
        (fun _ => potential κ (X ^ m)) A φ → IsTestField {q | |q.1| < S ∧ q.2 ∈ T.image r} V →
          pathMean e V ≤ K * (pathMean e (pathHessian he u c A φ V) + δ * pathMean e V) := by
  obtain ⟨K, ε, hε, hK⟩ := exists_pathMean_le_of_cylinder hT (contMDiff_direction he u hu hu0)
    (fun t => (hν t).1) (fun t => (hν t).2) m hκ hi hc
  refine ⟨2 * |K|, by positivity, fun ρ S r δ M A φ V hρ hr hδ hA hφ h =>
    pathMean_le_of_isNearTubeField hu hu0 hc hκ hT hν (M := M) (.inl rfl)
      (isSheets_zero m T.period (1 * ν * T.period) (-S))
      (isNearPotential_core m ρ T.period (1 * ν * T.period) (-S) hκ hε.le)
      (isEndVortex_core m ρ (-S) hκ) hr hδ (D := {s | |s| < S})
      (fun s hs => by linarith [(abs_lt.1 (Set.mem_ofPred.1 hs)).1]) hA hφ ?_
        fun k A₀ φ₀ W hk h1 hW => ?_⟩
  · simp only [sheetPolynomial_zero]
    exact h
  · have h2 := isNearPotential_core m ρ T.period (ν * T.period) (-S) hκ hε.le
    rw [funext (sheetPolynomial_zero m ρ)] at h2
    simp only [sheetPolynomial_zero, one_mul] at h1
    exact hK ρ k r (-S) _ A₀ φ₀ W hρ hr hk h2 h1 hW.1 hW.2.1
      (hW.2.2.trans fun q hq => ⟨(abs_lt.1 hq.1).1, hq.2⟩)

end SeibergWitten.VortexEnd
