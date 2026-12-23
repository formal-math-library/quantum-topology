/-
Solutions of the Seiberg-Witten equations near an end of a curve that are constant at late times.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldGluing
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# Fields at the ends

The solutions near an end with many sheets tend to the vortex on the core. We replace them by this
vortex at late times. The new fields solve the equations up to a small error.

## Main results

* `SeibergWitten.VortexEnd.isNearPotential_core`, `SeibergWitten.VortexEnd.isEndVortex_core`: the
  vortex on the core.
* `SeibergWitten.VortexEnd.IsSheets.exists_late_solution`: the fields.
-/

open Complex Filter InnerProductSpace Laplacian Manifold MonopoleFloer Polynomial
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

section Core

variable (m : ℕ) (ρ τ φ S : ℝ)

/-- All sheets may be on the core. -/
theorem isSheets_zero : IsSheets τ φ S fun _ : Fin m => 0 where
  differentiableOn _ := differentiableOn_const 0
  exists_apply_add := ⟨1, fun i b _ => by simp⟩
  tendsto _ := tendsto_const_nhds
  exists_le := ⟨1, one_pos, fun i j _ b _ => by simp⟩

/-- Sheets on the core give a power. -/
theorem sheetPolynomial_zero (b : ℂ) : sheetPolynomial ρ (fun _ : Fin m => 0) b = X ^ m := by
  simp [sheetPolynomial]

variable {κ : ℝ} (hκ : 0 < κ)
include hκ

/-- The vortex on the core has a potential. -/
theorem isNearPotential_core {ε : ℝ} (hε : 0 ≤ ε) :
    IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ fun _ : Fin m => 0)
      fun _ => potential κ (X ^ m) where
  contDiffOn := ((potential_spec hκ (monic_X_pow m)).1.comp contDiff_snd).contDiffOn
  apply_add b z _ := by
    have h1 : exp (-(φ * I)) = exp ((-φ : ℝ) * I) := by simp
    rw [h1]
    refine (potential_eq_comp_mul hκ (monic_X_pow m) (monic_X_pow m) (a := exp ((m * φ : ℝ) * I))
      (norm_exp_ofReal_mul_I _) (norm_exp_ofReal_mul_I _) (fun w => ?_) z).symm
    rw [eval_pow, eval_pow, eval_X, eval_X, mul_pow, ← exp_nat_mul, ← mul_assoc, ← exp_add,
      show ((m * φ : ℝ) : ℂ) * I + m * ((-φ : ℝ) * I) = 0 by push_cast; ring, exp_zero, one_mul]
  norm_le n b z _ _ := by
    simp only [sheetPolynomial_zero, sub_self]
    rcases n with _ | n
    · simpa using hε
    · rw [iteratedFDeriv_const_of_ne (by simp)]
      simpa using hε

/-- The vortex on the core solves the curvature equation. -/
theorem isEndVortex_core : IsEndVortex κ ρ S (sheetPolynomial ρ fun _ : Fin m => 0)
    fun _ => potential κ (X ^ m) := fun b w _ => by
  have h1 : Δ (fun _ : ℂ => potential κ (X ^ m) w) b = 0 := by simp
  rw [h1, laplacian_potential hκ (monic_X_pow m), endSection, sheetPolynomial_zero, norm_mul,
    norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  push_cast
  ring

end Core

/-- The field of the vortex on the core does not depend on the time. -/
theorem tubeForm_const (ν k ρ : ℝ) (h : ℂ → ℝ) (s s' : ℝ) (p : ℝ × ℂ) :
    tubeForm ν k ρ (fun _ => h) s p = tubeForm ν k ρ (fun _ => h) s' p := by
  have h1 (x : ℝ) (b : ℂ) : realConnection (fun _ => x) b = 0 := by
    simp [realConnection, StableMappingClass.Moduli.wirtingerBar]
  simp only [tubeForm, flatPoint, h1]
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The gradient of a function of the time. -/
theorem pathGradient_time (f : ℝ → ℝ) (t : ℝ) (y : Y) :
    pathGradient e (fun t _ => f t) t y = ((deriv f t : ℝ) : ℍ[ℝ]) := by
  rw [pathGradient_eq]
  simp only [frameDeriv_fun_const]
  exact (congrArg _ (map_zero imQCLM)).trans (add_zero _)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The size of the gradient. -/
theorem norm_pathGradient_le {θ : ℝ → Y → ℝ} {s K : ℝ} {y : Y}
    (h : ∀ k, |pathDerivs e θ [k] s y| ≤ K) : ‖pathGradient e θ s y‖ ≤ 4 * K := by
  have h1 : ‖pathGradient e θ s y‖ ≤ ∑ k : Fin 4, K := norm_sum_le_of_le _ fun k _ => by
    rw [norm_smul, norm_unit, mul_one]
    exact h k
  simpa using h1

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The size of a gauge transformation. -/
theorem norm_two_mul_pathGradient_le {θ : ℝ → Y → ℝ} {s K : ℝ} {y : Y}
    (h : ∀ k, |pathDerivs e θ [k] s y| ≤ K) : ‖2 * pathGradient e θ s y‖ ≤ 8 * K := by
  have h1 := norm_pathGradient_le h
  rw [two_mul]
  exact (norm_add_le _ _).trans (by linarith)

/-- The squares of the components of a unit vector. -/
theorem sum_sq_eq_one {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
  rw [← hn, dotProduct, Fin.sum_univ_three]
  ring

/-- Distances of spinors in another gauge. -/
theorem norm_spinorSMul_sub {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {z : ℂ} (hz : ‖z‖ = 1)
    (x y : ℍ[ℝ]) : ‖spinorSMul n z x - spinorSMul n z y‖ = ‖x - y‖ := by
  rw [← norm_spinorSMul (sum_sq_eq_one hn) hz (x - y)]
  simp only [spinorSMul, sub_mul]

/-- **Solutions near an end** that are equal to the vortex on the core at late times. -/
theorem IsSheets.exists_late_solution (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {κ ν ς S ρ ε k R δ L : ℝ}
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hκ : 0 < κ) (hς : ς = 1 ∨ ς = -1) {m : ℕ}
    {a : Fin m → ℂ → ℂ} (ha : IsSheets T.period (ς * ν * T.period) S a)
    (hk : exp (k * T.period * I) = exp (m * ν * T.period * I)) {g : ℂ → ℂ → ℝ}
    (hg : IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g)
    (hgv : IsEndVortex κ ρ S (sheetPolynomial ρ a) g) {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × Y => θ q.1 q.2)
    (hL : ∀ t, |deriv Real.smoothTransition t| ≤ L) (hδ0 : 0 ≤ δ)
    (hδ : ∀ s p, R ≤ ς * s → ‖p.2‖ < T.radius →
      ‖tubeForm ν k ρ (fun b => g (ς * b)) s p -
        tubeForm ν k ρ (fun _ => potential κ (X ^ m)) s p‖ ≤ δ ∧
      ‖tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p -
        tubeSpinor κ ν k ρ (fun _ => X ^ m) (fun _ => potential κ (X ^ m)) s p‖ ≤ δ) :
    ∃ A φ : ℝ → Y → ℍ[ℝ], ∀ s p, S < ς * s → ‖p.2‖ < T.radius →
      let ψ := spinorSMul (direction he u (T p)) (exp (θ s (T p) * I))
      let A₁ := tubeForm ν k ρ (fun _ => potential κ (X ^ m)) s p - 2 * pathGradient e θ s (T p)
      let φ₁ := ψ (tubeSpinor κ ν k ρ (fun _ => X ^ m) (fun _ => potential κ (X ^ m)) s p)
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => A q.1 q.2) (s, T p) ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => φ q.1 q.2) (s, T p) ∧
      (‖A s (T p) - (tubeForm ν k ρ (fun b => g (ς * b)) s p - 2 * pathGradient e θ s (T p))‖ ≤ δ ∧
        ‖φ s (T p) - ψ (tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b))
          (fun b => g (ς * b)) s p)‖ ≤ δ) ∧
      (R ≤ ς * s → ‖A s (T p) - A₁‖ ≤ δ ∧ ‖φ s (T p) - φ₁‖ ≤ δ) ∧
      (R + 1 ≤ ς * s → A s (T p) = A₁ ∧ φ s (T p) = φ₁) ∧
      ‖pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ s (T p)‖ ≤
        8 * L * δ + 4 * δ ^ 2 := by
  obtain ⟨A₀, φ₀, h0⟩ := ha.exists_solution hT hn hν hκ.le hς hk hg hgv hθ
  obtain ⟨A₁, φ₁, h1⟩ := (isSheets_zero m T.period (ς * ν * T.period) S).exists_solution hT hn hν
    hκ.le hς hk (isNearPotential_core m ρ T.period (ς * ν * T.period) S hκ le_rfl)
    (isEndVortex_core m ρ S hκ) hθ
  set ζ : ℝ → ℝ := fun t => Real.smoothTransition (ς * t - R) with hζ
  refine ⟨fun t y => A₀ t y + ζ t • (A₁ t y - A₀ t y), fun t y => φ₀ t y + ζ t • (φ₁ t y - φ₀ t y),
    fun s p hs hp => ?_⟩
  intro ψ A₁' φ₁'
  obtain ⟨h2, h3, h4, h5, h6⟩ := h0 s p hs hp
  obtain ⟨h7, h8, h9, h10, h11⟩ := h1 s p hs hp
  simp only [sheetPolynomial_zero] at h7 h8
  change A₁ s (T p) = A₁' at h7
  change φ₁ s (T p) = φ₁' at h8
  have hζ1 (t : ℝ) : ζ t ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hζ0 {t : ℝ} (ht : ς * t ≤ R) : ζ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hζc : ContDiff ℝ ∞ ζ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hn' : ‖exp (θ s (T p) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have hd (h : R ≤ ς * s) : ‖A₁ s (T p) - A₀ s (T p)‖ ≤ δ ∧ ‖φ₁ s (T p) - φ₀ s (T p)‖ ≤ δ := by
    obtain ⟨h12, h13⟩ := hδ s p h hp
    rw [h2, h3, h7, h8, norm_spinorSMul_sub (hn1 _) hn', norm_sub_rev,
      norm_sub_rev _ (tubeSpinor ..)]
    simpa [A₁'] using ⟨h12, h13⟩
  have hx {x y z : ℍ[ℝ]} (h : R ≤ ς * s → ‖y - x‖ ≤ δ) (hz : x = z) :
      ‖x + ζ s • (y - x) - z‖ ≤ δ := by
    rw [hz, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hζ1 s).1, ← hz]
    rcases le_total (ς * s) R with h' | h'
    · rw [hζ0 h', zero_mul]
      exact hδ0
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hζ1 s).2).trans (h h')
  have hy {x y : ℍ[ℝ]} (h : ‖y - x‖ ≤ δ) : ‖x + ζ s • (y - x) - y‖ ≤ δ := by
    rw [show x + ζ s • (y - x) - y = -((1 - ζ s) • (y - x)) by module, norm_neg, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 (hζ1 s).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hζ1 s).1])).trans h
  have hζM := hζc.contMDiff.contMDiffAt.comp (s, T p) (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)
    (M := ℝ) (N := Y)).contMDiffAt
  refine ⟨h4.add (hζM.smul (h9.sub h4)), h5.add (hζM.smul (h10.sub h5)),
    ⟨hx (fun h => (hd h).1) h2, hx (fun h => (hd h).2) h3⟩, fun h => ?_, fun h => ?_, ?_⟩
  · rw [← h7, ← h8]
    exact ⟨hy (hd h).1, hy (hd h).2⟩
  · have h12 : ζ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [← h7, ← h8, h12, one_smul, add_sub_cancel, and_self]
  · have h12 := norm_pathError_glue_le (he := he) (u := u) (A' := A₁) (φ' := φ₁)
      (w := fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) hn1 (χ := fun t _ => ζ t) (L := L) (δ := δ)
      (hζM.mdifferentiableAt (by simp)) (hζ1 s) ?_ hδ0 (h4.mdifferentiableAt (by simp))
      (h5.mdifferentiableAt (by simp)) ?_
    · rw [h6, h11, norm_zero, mul_zero, mul_zero, add_zero, zero_add] at h12
      exact h12
    · have h12 : HasDerivAt ζ _ s := (Real.smoothTransition.contDiff (n := 1).differentiable
        one_ne_zero _).hasDerivAt.comp s (((hasDerivAt_id s).const_mul ς).sub_const R)
      rw [pathGradient_time, Quaternion.norm_coe, h12.deriv, mul_one, norm_mul]
      rcases hς with rfl | rfl <;> simpa using hL _
    · rcases lt_or_ge (ς * s) R with h' | h'
      · refine .inl ?_
        filter_upwards [(isOpen_lt (continuous_const.mul continuous_fst)
          continuous_const).mem_nhds (x := (s, T p)) h'] with q hq using hζ0 (le_of_lt hq)
      · exact .inr (.inr ⟨h9.mdifferentiableAt (by simp), h10.mdifferentiableAt (by simp),
          (hd h').1, (hd h').2⟩)

end SeibergWitten.VortexEnd
