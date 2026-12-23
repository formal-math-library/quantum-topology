/-
The explicit field along a holomorphic curve is joined with other fields.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Patches
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorContinuity
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldPatches
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowError

/-!
# Joining of fields that nearly solve the equations

Along a curve the explicit field nearly solves the Seiberg-Witten equations. Where it cannot be used
we have finitely many other fields, which are close to it and to each other where they meet. We join
them and estimate the error in the mean over windows of time.

## Main definition

* `SeibergWitten.VortexEnd.IsPatchField`: fields on a part of the product.

## Main results

* `SeibergWitten.VortexEnd.exists_joinedField`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- On the set `D` the pair `(A, φ)` is smooth and solves the equations up to `C / ρ`. It has the
size `C ρ`, and after the time `T` it is constant. -/
structure IsPatchField (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (w : ℝ → Y → Fin 3 → ℝ) (C ρ T : ℝ) (D : Set (ℝ × Y))
    (A φ : ℝ → Y → ℍ[ℝ]) : Prop where
  contMDiffAt (p : ℝ × Y) (hp : p ∈ D) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => A q.1 q.2) p ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => φ q.1 q.2) p
  norm_le (p : ℝ × Y) (hp : p ∈ D) : ‖A p.1 p.2‖ ≤ C * ρ ∧ ‖φ p.1 p.2‖ ≤ C * ρ
  norm_pathError_le (p : ℝ × Y) (hp : p ∈ D) : ‖pathError he u w A φ p.1 p.2‖ ≤ C / ρ
  eq_end (ς : ℝ) (hς : ς = 1 ∨ ς = -1) (p : ℝ × Y) (hp : p ∈ D) (ht : T ≤ ς * p.1) :
    A p.1 p.2 = A (ς * T) p.2 ∧ φ p.1 p.2 = φ (ς * T) p.2

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : ℝ → Y → Fin 3 → ℝ}
  (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B) {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hfoot : IsRetraction e σ d foot R)
  (hr : ∀ p : ℝ × Y, σ p.1 p.2 = 0 → p ∈ regularSet e σ)

include hn hn1 hv hv1 hσ hfoot hr

/-- **The explicit field is joined with other fields.** On `D₀` the pair `(A₀, φ₀)` is good, and the
pairs `(A j, φ j)` are close to it and to each other. -/
theorem exists_joinedField [MeasurableSpace Y] [BorelSpace Y] {J : Type*} [Finite J]
    {χ : J → ℝ → Y → ℝ} {D : J → Set (ℝ × Y)} {D₀ Ω₁ : Set (ℝ × Y)} (hΩ₁ : D₀ ⊆ Ω₁)
    (hχ : ∀ j, HasBoundedDerivs e (χ j)) (h01 : ∀ j t y, χ j t y ∈ Icc 0 1)
    (hD : ∀ j, ∀ p ∉ D j, ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 0)
    (hD₀ : ∀ p ∉ D₀, ∃ j, ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 1) {S : ℝ}
    (hS : ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ j t t' y, S ≤ t → S ≤ t' → χ j (ς * t) y = χ j (ς * t') y)
    {ξ : ℝ → Y → ℝ} (hξ : HasBoundedDerivs e ξ) (hξ0 : ∀ p : ℝ × Y, 0 < ξ p.1 p.2 → p ∈ Ω)
    (hξ1 : ∀ p ∈ D₀, ξ p.1 p.2 = 1) {c : ℝ} (hc : 0 < c) (C : ℝ) : ∃ C' ρ₀ : ℝ,
      ∀ {ρ T : ℝ} {w : ℝ → Y → Fin 3 → ℝ} {A φ : J → ℝ → Y → ℍ[ℝ]} {A₀ φ₀ a f : ℝ → Y → ℍ[ℝ]},
      ρ₀ ≤ ρ → S ≤ T → Continuous (fun p : ℝ × Y => w p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A₀ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ₀ p.1 p.2) →
      (∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ t, T ≤ t → ∀ y,
        A₀ (ς * t) y = A₀ (ς * T) y ∧ φ₀ (ς * t) y = φ₀ (ς * T) y) →
      (∀ t y, (‖A₀ t y‖ ≤ C * ρ ∧ ‖φ₀ t y‖ ≤ C * ρ) ∧
        (‖A₀ t y - a t y‖ ≤ C / ρ ∧ ‖φ₀ t y - f t y‖ ≤ C / ρ) ∧ ((t, y) ∈ D₀ →
          ‖pathError he u w A₀ φ₀ t y‖ ≤ C * (Real.exp (-(c * ρ * ‖σ t y‖)) + ρ⁻¹))) →
      (∀ j, IsPatchField he u w C ρ T (D j) (A j) (φ j)) →
      (∀ j, ∀ p ∈ D j ∩ Ω₁, ‖A j p.1 p.2 - a p.1 p.2‖ ≤ C / ρ ∧
        ‖φ j p.1 p.2 - f p.1 p.2‖ ≤ C / ρ) →
      (∀ i j, ∀ p ∈ D i ∩ D j, ‖A i p.1 p.2 - A j p.1 p.2‖ ≤ C / ρ ∧
        ‖φ i p.1 p.2 - φ j p.1 p.2‖ ≤ C / ρ) →
      ∃ A' φ' : ℝ → Y → ℍ[ℝ],
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) ∧
        (∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ t, T ≤ t → ∀ y,
          A' (ς * t) y = A' (ς * T) y ∧ φ' (ς * t) y = φ' (ς * T) y) ∧
        (∀ p ∈ Ω₁, ‖A' p.1 p.2 - a p.1 p.2‖ ≤ C' / ρ ∧ ‖φ' p.1 p.2 - f p.1 p.2‖ ≤ C' / ρ) ∧
        (∀ j, ∀ p ∈ D j, ‖A' p.1 p.2 - A j p.1 p.2‖ ≤ C' / ρ ∧
          ‖φ' p.1 p.2 - φ j p.1 p.2‖ ≤ C' / ρ) ∧
        (∀ t y, ‖A' t y‖ ≤ C' * ρ ∧ ‖φ' t y‖ ≤ C' * ρ ∧ ‖pathError he u w A' φ' t y‖ ≤ C') ∧
        ∀ s, windowMean e (pathError he u w A' φ') s ≤ C' / ρ := by
  have := Fintype.ofFinite J
  choose L hL using fun j => (hχ j).exists_norm_pathGradient_le
  obtain ⟨L, hL'⟩ := Finite.exists_le L
  have hL (j : J) (t : ℝ) (y : Y) : ‖pathGradient e (χ j) t y‖ ≤ max L 0 :=
    ((hL j t y).trans (hL' j)).trans (le_max_left _ _)
  have hL0 : 0 ≤ max L 0 := le_max_right _ _
  generalize max L 0 = L at hL hL0
  set K := max C 0
  set N := Fintype.card J
  set M := 2 * K + N * (32 * L * K + 64 * K ^ 2)
  have hK0 : 0 ≤ K := le_max_right _ _
  obtain ⟨C₂, ρ₂, hwin⟩ := hσ.exists_windowMean_le hn hn1 hv.contMDiff hv.exists_norm_le hv1 hfoot
    hr hξ.contMDiff hξ.exists_abs_pathDeriv_le hξ0 hc M
  refine ⟨max C₂ (max (3 * K) (2 * M)), max 1 ρ₂, ?_⟩
  intro ρ T w A φ A₀ φ₀ a f hρ hT hw hA₀ hφ₀ ht₀ hb hp hΩ hij
  obtain ⟨hρ1, hρ₂⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hCK : C / ρ ≤ K / ρ ∧ C * ρ ≤ K * ρ := by
    have h1 : C ≤ K := le_max_left _ _
    constructor <;> gcongr
  obtain ⟨A', φ', hA', hφ', ht, hsize, hΩ', hD', hE⟩ := exists_joined (he := he) (u := u) (w := w)
    hn1 (A := A) (φ := φ) (a := a) (f := f) (δ := K / ρ) (η := K / ρ) (M := K * ρ) hL0
    (by positivity) hΩ₁ (fun j => (hχ j).contMDiff) h01 hL hD hD₀ hA₀ hφ₀
    (fun j p hj => (hp j).contMDiffAt p hj)
    (fun t y => (hb t y).1.imp hCK.2.trans' hCK.2.trans')
    (fun j p hj => ((hp j).norm_le p hj).imp hCK.2.trans' hCK.2.trans')
    (fun j p hj => ((hp j).norm_pathError_le p hj).trans hCK.1)
    (fun t y => (hb t y).2.1.imp hCK.1.trans' hCK.1.trans')
    (fun j p hj => (hΩ j p hj).imp hCK.1.trans' hCK.1.trans')
    (fun i j p hj => (hij i j p hj).imp hCK.1.trans' hCK.1.trans')
  -- the error
  have hM0 : 0 ≤ N * (32 * L * K + 64 * K ^ 2) := by positivity
  have hM (t : ℝ) (y : Y) : ‖pathError he u w A' φ' t y‖ ≤
      M * (Real.exp (-(c * ρ * ‖σ t y‖)) + ρ⁻¹) ∧
        (ξ t y < 1 → ‖pathError he u w A' φ' t y‖ ≤ M * ρ⁻¹) := by
    have h2 : K / ρ + N * (32 * L * (K / ρ) + 64 * (K / ρ) ^ 2) ≤ (M - K) * ρ⁻¹ := by
      have h3 : (K / ρ) ^ 2 ≤ K ^ 2 * ρ⁻¹ := by
        rw [div_pow, div_eq_mul_inv]
        gcongr
        exact le_self_pow₀ hρ1 two_ne_zero
      have h4 : (M - K) * ρ⁻¹ = K / ρ + N * (32 * L * (K / ρ) + 64 * (K ^ 2 * ρ⁻¹)) := by ring
      rw [h4]
      gcongr
    have hMK : 0 ≤ M - K := by linarith
    have hexp := Real.exp_pos (-(c * ρ * ‖σ t y‖))
    have h3 := hE (t, y)
    by_cases h4 : (t, y) ∈ D₀
    · rw [indicator_of_mem h4] at h3
      have h5 := (hb t y).2.2 h4
      have h6 : C * (Real.exp (-(c * ρ * ‖σ t y‖)) + ρ⁻¹) ≤
          K * (Real.exp (-(c * ρ * ‖σ t y‖)) + ρ⁻¹) := by
        gcongr
        exact le_max_left _ _
      have h7 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hexp.le : ρ⁻¹ ≤ _ + ρ⁻¹) hMK
      exact ⟨by linarith, fun h => absurd (hξ1 _ h4) h.ne⟩
    · rw [indicator_of_notMem h4] at h3
      have h5 : ‖pathError he u w A' φ' t y‖ ≤ M * ρ⁻¹ := by
        have h6 : 0 ≤ K * ρ⁻¹ := by positivity
        linarith
      exact ⟨h5.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hexp.le) (by linarith)),
        fun _ => h5⟩
  have hle {x : ℝ} (hx : x ≤ 3 * K) : x ≤ max C₂ (max (3 * K) (2 * M)) :=
    hx.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hdiv {x : ℝ} (hx : x ≤ 3 * K) : x / ρ ≤ max C₂ (max (3 * K) (2 * M)) / ρ := by
    gcongr
    exact hle hx
  have hsum : K * ρ + 2 * (K / ρ) ≤ max C₂ (max (3 * K) (2 * M)) * ρ := by
    have h1 := (div_le_self hK0 hρ1).trans (le_mul_of_one_le_right hK0 hρ1)
    have h2 := mul_le_mul_of_nonneg_right (hle le_rfl) hρ0.le
    linarith
  refine ⟨A', φ', hA', hφ', fun ς hς t hst y => ?_, fun p hp => ?_, fun j p hj => ?_,
    fun t y => ⟨(hsize t y).1.trans hsum, (hsize t y).2.trans hsum, ?_⟩, fun s => ?_⟩
  · have hςς : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
    refine ht _ _ y (ht₀ ς hς t hst y).1 (ht₀ ς hς t hst y).2 fun j =>
      ⟨hS ς hς j t _ y (by linarith) hT, fun h => ?_⟩
    refine (hp j).eq_end ς hς (ς * t, y) (by_contra fun h' => h (hD j _ h').self_of_nhds) ?_
    rwa [← mul_assoc, hςς, one_mul]
  · have h1 := hdiv (by linarith : K ≤ 3 * K)
    exact (hΩ' p hp).imp h1.trans' h1.trans'
  · have h1 : 2 * (K / ρ) ≤ max C₂ (max (3 * K) (2 * M)) / ρ := by
      rw [mul_div_assoc']
      exact hdiv (by linarith)
    exact (hD' j p hj).imp h1.trans' h1.trans'
  · have h1 := mul_le_mul_of_nonneg_left (add_le_add (Real.exp_le_one_iff.2 (neg_nonpos.2
      (by positivity : 0 ≤ c * ρ * ‖σ t y‖))) (inv_le_one_of_one_le₀ hρ1)) (by linarith : 0 ≤ M)
    exact ((hM t y).1.trans h1).trans ((by linarith : M * (1 + 1) ≤ 2 * M).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  · refine (hwin ρ _ hρ₂ (continuous_pathError hn hw hA' hφ') hM s).trans ?_
    gcongr
    exact le_max_left _ _

end SeibergWitten.VortexEnd
