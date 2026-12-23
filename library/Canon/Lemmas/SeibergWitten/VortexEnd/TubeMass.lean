/-
The mass of functions in the tubes about the multiple orbits of a current.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CylinderRegion
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexSurface.NearMass

/-!
# The mass of functions in tubes

In the tubes about closed orbits, where the sheets of a current come together, the approximate
solutions of the Seiberg-Witten equations are near fields `P exp g`. So functions are not
concentrated where their spinor is small.

## Main result

* `SeibergWitten.VortexEnd.exists_pathMean_mul_sq_le_of_isTubeStart`
-/

open Complex Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {κ : ℝ}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Near a gauge transform of a spinor another one is almost as large. -/
private theorem norm_le_of_near (hu0 : ∀ x, u x ≠ 0) {θ L : ℝ} (hL : 1 ≤ L) {y : Y} {φ φ' : ℍ[ℝ]}
    (h : ‖φ - spinorSMul (direction he u y) (exp (θ * I)) φ'‖ ≤ 1) : ‖φ'‖ ≤ L * (‖φ‖ + 1) := by
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hL)
  rw [← norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (norm_exp_ofReal_mul_I θ) φ']
  exact (norm_le_norm_add_norm_sub _ _).trans (by gcongr)

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hκ : 0 < κ)

include hu hu0 hv hv1 hκ

section Tube

variable {T : LinearTube e} {ν L : ℝ} (hT : T.IsAdapted he u v b₀)
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hL : 1 ≤ L)

include hT hν hL

/-- The estimate at an end with many sheets. -/
private theorem IsSheets.exists_pathMean_mul_sq_le {ς S₀ : ℝ} (hς : ς = 1 ∨ ς = -1) {m : ℕ}
    {a : Fin m → ℂ → ℂ} (ha : IsSheets T.period (ς * ν * T.period) S₀ a) : ∃ ε S₁ : ℝ, 0 < ε ∧
      ∀ M : ℝ, ∃ C : ℝ, ∀ {ρ S : ℝ} {g : ℂ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {Λ : ℝ → Y → ℝ},
        C ≤ ρ → S₁ ≤ S →
        IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g →
        IsEndVortex κ ρ S (sheetPolynomial ρ a) g →
        IsNearTubeField he u T κ ν ρ 1 M {q | S < ς * q.1 ∧ ‖q.2.2‖ < 2 / 3 * T.radius}
          (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) A φ →
        Continuous (fun p : ℝ × Y => φ p.1 p.2) → (∀ t y, |Λ t y| ≤ L * ρ) → ∀ f : ℝ → Y → ℝ,
        IsTestField {q : ℝ × Y | S + 1 < ς * q.1 ∧ q.2 ∈ T.image (3 / 5 * T.radius)} f →
          pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
            C * ((∑ i, pathMean e (fun t y => VortexSurface.pathDeriv e f t y (unit i)) ^ 2) +
              pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2) := by
  obtain ⟨ε, S₁, hε, -, h1⟩ :=
    ha.exists_isSlowRegion (he := he) hu hu0 hv hv1 hκ hT hν hς
  refine ⟨ε, S₁, hε, fun M => ?_⟩
  obtain ⟨K, ρ₀, h1⟩ := h1 M
  obtain ⟨C, hC⟩ := exists_pathMean_mul_sq_le_of_hasMass he K (zero_le_one.trans hL)
  refine ⟨max C ρ₀, fun {ρ S g A φ Λ} hρ hS hg hg' hA hφ hΛ f hf => ?_⟩
  have hr := T.radius_pos
  obtain ⟨k, θ, hk, hk', -, -, hA⟩ := hA
  obtain ⟨n, A', φ', w, h2, h3⟩ := h1 ρ k S (3 / 5 * T.radius) g ((le_max_right _ _).trans hρ) hk hS
    (by linarith) (by simpa only [(monic_sheetPolynomial ρ a _).2] using hk' 0) hg hg'
  refine (hC ((le_max_left _ _).trans hρ) h2.hasMass hφ (fun t y hp => ⟨hΛ t y, ?_⟩) f hf).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨hs, p, hp, rfl⟩ := hp
  have hp' : ‖p.2‖ < 3 / 5 * T.radius := hp
  rw [(h3 t p hs hp).2.1]
  exact norm_le_of_near hu0 hL (hA t p ⟨by linarith, by linarith⟩).2

/-- The estimate along a multiple cylinder. -/
private theorem exists_pathMean_mul_sq_le_of_cylinder {m : ℕ} (hm : m ≠ 0) (M : ℝ) : ∃ C : ℝ,
    ∀ {ρ r S : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {Λ : ℝ → Y → ℝ}, C ≤ ρ → 0 < r → 4 * r < T.radius →
      IsNearTubeField he u T κ ν ρ 1 M {q | |q.1| < S ∧ ‖q.2.2‖ < 2 * r} (fun _ => X ^ m)
        (fun _ => potential κ (X ^ m)) A φ →
      Continuous (fun p : ℝ × Y => φ p.1 p.2) → (∀ t y, |Λ t y| ≤ L * ρ) → ∀ f : ℝ → Y → ℝ,
      IsTestField {q : ℝ × Y | |q.1| < S ∧ q.2 ∈ T.image (9 / 5 * r)} f →
        pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
          C * ((∑ i, pathMean e (fun t y => VortexSurface.pathDeriv e f t y (unit i)) ^ 2) +
            pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2) := by
  obtain ⟨K, ρ₀, h1⟩ := exists_isSlowRegion_of_cylinder (he := he) hu hu0 hv hv1 hκ hT hν hm M
  obtain ⟨C, hC⟩ := exists_pathMean_mul_sq_le_of_hasMass he K (zero_le_one.trans hL)
  refine ⟨max C ρ₀, fun {ρ r S A φ Λ} hρ hr hrT hA hφ hΛ f hf => ?_⟩
  obtain ⟨k, θ, hk, hk', -, -, hA⟩ := hA
  obtain ⟨n, A', φ', w, h2, h3⟩ := h1 ρ k (9 / 5 * r) ((le_max_right _ _).trans hρ) hk
    (by linarith) (by simpa using hk' 0)
  refine (hC ((le_max_left _ _).trans hρ) (fun f hf => h2.hasMass f ⟨hf.1, hf.2.1,
    hf.2.2.trans fun p hp => hp.2⟩) hφ (fun t y hp => ⟨hΛ t y, ?_⟩) f hf).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨hs, p, hp, rfl⟩ := hp
  have hp' : ‖p.2‖ < 9 / 5 * r := hp
  rw [(h3 t p hp).2.1]
  exact norm_le_of_near hu0 hL (hA t p ⟨hs, by linarith⟩).2

end Tube

variable {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {S₀ L : ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hT : ∀ i, (T i).IsAdapted he u v b₀) (hk : ∀ i, 1 < k i → 1 < m i)
  (hν : ∀ i, 1 < m i ∨ 1 < m' i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
  (ha : ∀ i, 1 < m i → IsSheets (T i).period (-1 * ν i * (T i).period) S₀ (a i))
  (ha' : ∀ i, 1 < m' i → IsSheets (T i).period (1 * ν i * (T i).period) S₀ (a' i)) (hL : 1 ≤ L)

include hT hk hν ha ha' hL

/-- **Functions are not concentrated near the zeros of a start** in the tubes. -/
theorem exists_pathMean_mul_sq_le_of_isTubeStart : ∃ ε S₁ : ℝ, 0 < ε ∧ ∀ M : ℝ, ∃ C : ℝ,
    ∀ {ρ S l r : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {Λ : ℝ → Y → ℝ}, C ≤ ρ → S₁ ≤ S → 0 < r →
      (∀ i, 4 * r < (T i).radius) → IsTubeStart he u T k m m' ν κ ρ S l r 1 ε M a a' A φ →
      (∀ t y, |Λ t y| ≤ L * ρ) → ∀ (i : ι) (f : ℝ → Y → ℝ),
        IsTestField {q | 1 < k i ∧ |q.1| < S + l ∧ q.2 ∈ (T i).image (9 / 5 * r)} f ∨
        IsTestField {q | 1 < m i ∧ q.1 < -(S + 1) ∧ q.2 ∈ (T i).image (3 / 5 * (T i).radius)} f ∨
        IsTestField {q | 1 < m' i ∧ S + 1 < q.1 ∧ q.2 ∈ (T i).image (3 / 5 * (T i).radius)} f →
          pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
            C * ((∑ i, pathMean e (fun t y => VortexSurface.pathDeriv e f t y (unit i)) ^ 2) +
              pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2) := by
  have h1 (i : ι) (hi : 1 < m i) := (ha i hi).exists_pathMean_mul_sq_le (he := he) hu hu0 hv hv1 hκ
    (hT i) (hν i (.inl hi)) hL (.inr rfl)
  have h2 (i : ι) (hi : 1 < m' i) := (ha' i hi).exists_pathMean_mul_sq_le (he := he) hu hu0 hv hv1
    hκ (hT i) (hν i (.inr hi)) hL (.inl rfl)
  have h3 (i : ι) (hi : 1 < k i) := exists_pathMean_mul_sq_le_of_cylinder (he := he) hu hu0 hv hv1
    hκ (hT i) (hν i (.inl (hk i hi))) hL (show k i ≠ 0 by omega)
  choose ε₁ S₁ hε₁ h1 using h1
  choose ε₂ S₂ hε₂ h2 using h2
  choose C₁ h1 using h1
  choose C₂ h2 using h2
  choose C₃ h3 using h3
  obtain ⟨⟨ε, hε⟩, h4⟩ := Finite.exists_ge (α := Ioi (0 : ℝ)) (Sum.elim
    (fun i : {i // 1 < m i} => ⟨ε₁ i.1 i.2, hε₁ i.1 i.2⟩) fun i : {i // 1 < m' i} =>
      ⟨ε₂ i.1 i.2, hε₂ i.1 i.2⟩)
  obtain ⟨S, h5⟩ := Finite.exists_le (Sum.elim (fun i : {i // 1 < m i} => S₁ i.1 i.2)
    fun i : {i // 1 < m' i} => S₂ i.1 i.2)
  refine ⟨ε, S, hε, fun M => ?_⟩
  obtain ⟨C, hC⟩ := Finite.exists_le (Sum.elim (fun i : {i // 1 < m i} => C₁ i.1 i.2 M)
    (Sum.elim (fun i : {i // 1 < m' i} => C₂ i.1 i.2 M) fun i : {i // 1 < k i} => C₃ i.1 i.2 M))
  refine ⟨|C|, fun {ρ S' l r A φ Λ} hρ hS hr hrT h hΛ i f hf => ?_⟩
  have hφ := h.contMDiff_spinor.continuous
  have h0 {P : Prop} (hP : ¬P) {Q : ℝ × Y → Prop} (hf : IsTestField {q | P ∧ Q q} f) (t : ℝ)
      (y : Y) : f t y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => f p.1 p.2) (x := (t, y))
      fun h => hP (hf.2.2 h).1
  have h6 (h : ∀ t y, f t y = 0) : pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
      |C| * ((∑ i, pathMean e (fun t y => VortexSurface.pathDeriv e f t y (unit i)) ^ 2) +
        pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2) := by
    have h7 : pathMean e (fun t y => Λ t y * f t y) = 0 := by simp [h, pathMean]
    rw [h7, zero_pow two_ne_zero]
    positivity
  rcases hf with hf | hf | hf
  · by_cases hi : 1 < k i
    · have hC' : C₃ i hi M ≤ |C| := (hC (.inr (.inr ⟨i, hi⟩))).trans (le_abs_self C)
      exact (h3 i hi M (hC'.trans hρ) hr (hrT i) (h.isNearTubeField_core i hi) hφ hΛ f
        ⟨hf.1, hf.2.1, hf.2.2.trans fun q hq => hq.2⟩).trans
          (mul_le_mul_of_nonneg_right hC' (by positivity))
    · exact h6 (h0 hi hf)
  · by_cases hi : 1 < m i
    · have hC' : C₁ i hi M ≤ |C| := (hC (.inl ⟨i, hi⟩)).trans (le_abs_self C)
      obtain ⟨g, hg1, hg2, hg3⟩ := h.exists_left i hi
      have h7 : {q : ℝ × ℝ × ℂ | S' < -1 * q.1 ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius} =
          {q | q.1 < -S' ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius} :=
        Set.ext fun q => and_congr_left' ⟨fun h => by linarith, fun h => by linarith⟩
      refine (h1 i hi M (g := g) (A := A) (hC'.trans hρ) ((h5 (.inl ⟨i, hi⟩)).trans hS) ?_ hg2 ?_ hφ
        hΛ f ⟨hf.1, hf.2.1, hf.2.2.trans fun q hq => ⟨by linarith [hq.2.1], hq.2.2⟩⟩).trans
          (mul_le_mul_of_nonneg_right hC' (by positivity))
      · simpa using hg1.mono (h4 (.inl ⟨i, hi⟩))
      · rw [h7]
        simpa using hg3
    · exact h6 (h0 hi hf)
  · by_cases hi : 1 < m' i
    · have hC' : C₂ i hi M ≤ |C| := (hC (.inr (.inl ⟨i, hi⟩))).trans (le_abs_self C)
      obtain ⟨g, hg1, hg2, hg3⟩ := h.exists_right i hi
      refine (h2 i hi M (g := g) (A := A) (hC'.trans hρ) ((h5 (.inr ⟨i, hi⟩)).trans hS) ?_ hg2 ?_ hφ
        hΛ f ⟨hf.1, hf.2.1, hf.2.2.trans fun q hq => ⟨by linarith [hq.2.1], hq.2.2⟩⟩).trans
          (mul_le_mul_of_nonneg_right hC' (by positivity))
      · simpa using hg1.mono (h4 (.inr ⟨i, hi⟩))
      · simpa using hg3
    · exact h6 (h0 hi hf)

end SeibergWitten.VortexEnd
