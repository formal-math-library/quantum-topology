/-
The linearised Seiberg-Witten equations and their formal adjoint on normal discs of a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartVector
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowFrame

/-!
# The linearised equations on normal discs

On a normal disc of a holomorphic curve the linearised Seiberg-Witten equations are near those of a
flat vortex, and so are the formal adjoints. On slow fields they bound the second component of the
latter in the normal plane, up to terms that are small near the curve.

## Main results

* `SeibergWitten.VortexSurface.IsFlatFrame.norm_snd_le`: the estimate at one point.
* `SeibergWitten.VortexSurface.exists_norm_snd_flatHessian_le`: the estimate on normal discs.
-/

open Complex Filter Manifold Set SeibergWitten.LargeField MonopoleFloer
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The linearised equations on flat space, for functions of the normal plane. -/
theorem flatHessian_const (s : ℝ) (v n : Fin 3 → ℝ) (τ ν : ℍ[ℝ]) (A φ : ℂ → ℍ[ℝ])
    (U : ℂ → SpinorPair) (b z : ℂ) : flatHessian s v n τ ν A φ (fun _ => U) b z =
      pathSymbol s ν (fderiv ℝ U z 1) + pathSymbol s (imQ v * ν) (fderiv ℝ U z I) +
        fieldTerm s n (A z) (φ z) (U z) := by
  have h1 (q : ℍ[ℝ]) : pathSymbol s q 0 = 0 := map_zero (symbolBilin s q)
  simp only [flatHessian, fderiv_fun_const, Pi.zero_apply, zero_apply, h1, zero_add]

/-- **The linearised equations in a normal plane**, for fields near those of a flat vortex. -/
theorem IsFlatFrame.norm_snd_le {s : ℝ} (hs : s = 1 ∨ s = -1) {v n m v' n' m' : Fin 3 → ℝ}
    {τ ν w : ℍ[ℝ]} (h : IsFlatFrame v' n' τ ν w) (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hm1 : m' ⬝ᵥ m' = 1) (hm : ν * imQ m' = imQ v' * ν) {D : ℍ[ℝ] →ₗ[ℝ] SpinorPair}
    {M E ε ε' : ℝ} (hD : ∀ b, ‖D b‖ ≤ M * ‖b‖)
    (hE : ∀ b, ‖b‖ = 1 → ‖D b - slowHalf s v m n (D b)‖ ≤ E)
    (hε : ‖imQ v - imQ v'‖ + ‖imQ m - imQ m'‖ + ‖imQ n - imQ n'‖ ≤ ε) {X X' : ℍ[ℝ]}
    (hX : ‖X - ν‖ ≤ ε') (hX' : ‖X' - imQ v' * ν‖ ≤ ε') (T Z Z' : SpinorPair) :
    ‖((h.halfIsometry (-s)).symm
      (pathSymbol s ν (D X) + pathSymbol s (imQ v' * ν) (D X') + Z')).snd‖ ≤
      ‖∑ k, pathSymbol s (unit k) (D (unit k)) + T + Z‖ + (‖T‖ + ‖Z' - Z‖) +
        2 * (E + (ε + ε') * M) := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hD 1)
  have h0 (b : ℍ[ℝ]) (hb : ‖b‖ = 1) : ‖D b - slowHalf s v' m' n' (D b)‖ ≤ E + ε * M := by
    have h1 := norm_slowHalf_sub_slowHalf_le (s := s) (n' := n') (m := m) hv h.direction hm1 hn
      (D b)
    have h2 := hD b
    rw [hb, mul_one] at h2
    have h3 := mul_le_mul hε h2 (norm_nonneg _) ((by positivity : (0 : ℝ) ≤ _).trans hε)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (D b) (slowHalf s v m n (D b))
      (slowHalf s v' m' n' (D b))
    linarith [hE b hb]
  have h1 : pathSymbol s ν (D X) + pathSymbol s (imQ v' * ν) (D X') + Z' =
      pathSymbol s ν (D ν) + pathSymbol s (imQ v' * ν) (D (imQ v' * ν)) + Z' +
        (pathSymbol s ν (D (X - ν)) + pathSymbol s (imQ v' * ν) (D (X' - imQ v' * ν))) := by
    simp only [← symbolBilin_apply, map_sub]
    abel
  have h2 := h.norm_snd_sum_pathSymbol_le hm1 hm hs D Z'
  have h3 : ∑ k, pathSymbol s (unit k) (D (unit k)) + Z' =
      ∑ k, pathSymbol s (unit k) (D (unit k)) + T + Z - T + (Z' - Z) := by abel
  have h4 := norm_add_le (∑ k, pathSymbol s (unit k) (D (unit k)) + T + Z - T) (Z' - Z)
  have h5 := norm_sub_le (∑ k, pathSymbol s (unit k) (D (unit k)) + T + Z) T
  rw [← h3] at h4
  have h6 (Z : SpinorPair) : ‖((h.halfIsometry (-s)).symm Z).snd‖ ≤ ‖Z‖ :=
    (WithLp.norm_snd_le _ _).trans_eq ((h.halfIsometry (-s)).symm.norm_map _)
  have h7 := (norm_add_le (pathSymbol s ν (D (X - ν)))
    (pathSymbol s (imQ v' * ν) (D (X' - imQ v' * ν))))
  rw [norm_pathSymbol hs, norm_pathSymbol hs, h.norm_normal, h.norm_imQ_mul.2,
    one_mul, one_mul] at h7
  have h8 := (hD (X - ν)).trans (mul_le_mul_of_nonneg_left hX hM)
  have h9 := (hD (X' - imQ v' * ν)).trans (mul_le_mul_of_nonneg_left hX' hM)
  rw [h1, map_add, WithLp.add_snd]
  refine (norm_add_le _ _).trans ((add_le_add h2 (h6 _)).trans ?_)
  linarith [h0 τ h.norm_base, h0 (imQ v' * τ) h.norm_imQ_mul.1]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivatives along a normal disc. -/
theorem fderiv_comp_disc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ → Y → W}
    {Φ : ℂ × ℂ → ℝ × Y} {x : ℂ × ℂ}
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => F p.1 p.2) (Φ x))
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ x) (w : ℂ) :
    fderiv ℝ (fun z => F (Φ (x.1, z)).1 (Φ (x.1, z)).2) x.2 w =
      pathDeriv e F (Φ x).1 (Φ x).2 (chartVector he Φ x (0, w)) := by
  rw [← fderiv_comp_chart he hF hΦ]
  have h1 : DifferentiableAt ℝ (fun x => F (Φ x).1 (Φ x).2) (x.1, x.2) :=
    (hF.comp x hΦ).differentiableAt
  exact congrArg (fun L : ℂ →L[ℝ] W => L w) (h1.hasFDerivAt.comp x.2
    (hasFDerivAt_prodMk_right x.1 x.2)).fderiv

/-- The size of a flat vortex. -/
theorem norm_flatForm_add_le {κ ρ C δ : ℝ} {g : ℂ → ℝ} (hC : HasRadialBounds g C δ) (hρ : 0 ≤ ρ)
    {v n : Fin 3 → ℝ} {ν w : ℍ[ℝ]} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1)
    (z : ℂ) : ‖flatSpinor κ g ρ n w z‖ + ‖flatForm g ρ v ν z‖ ≤ (2 * √(2 * κ) + 4) * C * ρ := by
  have hr : 0 ≤ ρ * ‖z‖ := by positivity
  have h1 := abs_re_le_norm z
  have h2 := abs_im_le_norm z
  have h3 : ‖z.re • w - z.im • (w * imQ n)‖ ≤ 2 * ‖z‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, norm_imQ hn, hw, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have h4 : ‖imQ v * (z.re • ν + z.im • (imQ v * ν))‖ ≤ 2 * ‖z‖ := by
    rw [norm_mul, norm_imQ hv, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, norm_imQ hv, hν, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have h5 := mul_le_mul_of_nonneg_left (hC.radius_mul_exp_le hr)
    (show 0 ≤ 2 * √(2 * κ) * ρ by positivity)
  have h6 := mul_le_mul_of_nonneg_left (hC.radius_mul_slope_le hr) (show 0 ≤ 4 * ρ by positivity)
  rw [flatSpinor, flatForm, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), norm_mul,
    Real.norm_of_nonneg (show 0 ≤ 2 * ρ ^ 2 by positivity), Real.norm_eq_abs]
  have h7 := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖z‖ : ℝ)) by positivity)
  have h8 := mul_le_mul_of_nonneg_left h4
    (show 0 ≤ 2 * ρ ^ 2 * |slope g (ρ * ‖z‖)| by positivity)
  linarith

/-- The terms of order zero on a normal disc. -/
theorem HasDiscBounds.norm_fieldTerm_sub_le {s : ℝ} (hs : s = 1 ∨ s = -1)
    {v m : ℝ → Y → Fin 3 → ℝ} {κ ρ C C₀ K δ : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {c : ℍ[ℝ]} {p q : ℝ × Y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hC : HasDiscBounds he u v m σ R c C p q) (hp1 : ‖cutSection he u v c p.1 p.2‖ = 1)
    (hq1 : ‖cutSection he u v c q.1 q.2‖ = 1) (hg : IsProfile κ g) (hC₀ : HasRadialBounds g C₀ δ)
    (hK : HasFieldBounds he u v σ P B K) (hρ : 0 < ρ) (hC0 : 0 ≤ C) (hq : q ∈ Ω)
    (h0 : σ q.1 q.2 = 0) (W : SpinorPair) :
    ‖fieldTerm s (direction he u q.2) (flatForm g ρ (v q.1 q.2)
          (normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2))
          (sectionCoordinate he u v c σ p.1 p.2))
        (flatSpinor κ g ρ (direction he u q.2) (cutSection he u v c q.1 q.2)
          (sectionCoordinate he u v c σ p.1 p.2)) W -
      fieldTerm s (direction he u p.2) (vortexForm he u v g ρ P σ p.1 p.2)
        (vortexSpinor κ g ρ σ B p.1 p.2) W‖ ≤
      ((3 * C * C₀ * √(2 * κ) + (2 * √(2 * κ) + 4) * C₀ * C) * (ρ * ‖σ p.1 p.2‖) +
        (√(κ / 2) * C₀ ^ 2 * K + (11 * C₀ * K + 18 * C * C₀))) * ‖W‖ := by
  have ha := imQ_mul_cutSection (he := he) (c := c) hn1 hv1 (t := q.1) (y := q.2)
  have hf := hC.norm_vortexForm_sub_le hn hn1 hv hv1 hσ hp1 hq1 hg hC₀ hK hρ hC0 hq h0
  have hφ := hC.norm_vortexSpinor_sub_le (κ := κ) hn1 hv1 hσ hp1 hq1 hC₀ hK hρ.le
  have hle := norm_flatForm_add_le (κ := κ) hC₀ hρ.le (hv1 q.1 q.2) (hn1 q.2)
    ((hσ.norm_normalVector h0 hq ha).trans hq1) hq1 (sectionCoordinate he u v c σ p.1 p.2)
  have h5 := hC.norm_direction_le
  rw [norm_sub_rev] at hf hφ h5
  have hC₀0 := hC₀.nonneg
  refine (VortexSurface.norm_fieldTerm_sub_le hs (hn1 p.2) _ _ _ _ W).trans
    (mul_le_mul_of_nonneg_right ((add_le_add (add_le_add hφ hf)
      (mul_le_mul hle h5 (norm_nonneg _) (by positivity))).trans_eq ?_) (norm_nonneg W))
  ring

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives in terms of those along the frame. -/
theorem norm_pathDeriv_le_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (U : ℝ → Y → W)
    (t : ℝ) (y : Y) (b : ℍ[ℝ]) :
    ‖pathDeriv e U t y b‖ ≤ (∑ k, ‖pathDeriv e U t y (unit k)‖) * ‖b‖ := by
  rw [pathDeriv_eq_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_unit, one_mul])

/-- A sum of terms of different kinds. -/
private theorem sum_le {L M N s ρ k a₁ a₂ E C C' : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hN : 0 ≤ N) (hs : 0 ≤ s) (hk : 0 ≤ k) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hC' : 0 ≤ C') : L + (k * N + (a₁ * (ρ * s) + a₂) * N) +
      2 * (E * N + (3 * C * s + C' * s) * M) ≤
        (1 + k + a₁ + a₂ + 2 * E + 2 * (3 * C + C')) * (L + s * M + (ρ * s + 1) * N) := by
  have h1 : 0 ≤ (k + a₁ + a₂ + 2 * E + 2 * (3 * C + C')) * L +
      (1 + k + a₁ + a₂ + 2 * E) * (s * M) +
      (1 + k + a₂ + 2 * E + 2 * (3 * C + C')) * (ρ * s * N) +
      (1 + a₁ + 2 * (3 * C + C')) * N := by positivity
  linarith

section Main

variable [T2Space Y] [CompactSpace Y] {v m : ℝ → Y → Fin 3 → ℝ} {κ d r K : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
  (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
  (hσ : IsNormalSection he u v Ω σ P B) (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hg : IsProfile κ g) (hκ : 0 < κ) (hK : 0 ≤ K) (hrd : r ≤ d)
  {s : ℝ} (hs : s = 1 ∨ s = -1)
include hn hn1 hv hvl hv1 hm hml hσ hd hc hg hκ hK hrd hs

/-- **The linearised equations on a normal disc** and the fast part of a slow field, in the frame of
the centre. -/
theorem exists_norm_snd_flatHessian_le : ∃ C, 0 ≤ C ∧ ∀ {ρ : ℝ}, 1 ≤ ρ →
    ∀ {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y},
    IsDiscChart he u v σ foot R r K c A V S Φ → ∀ {U : ℝ → Y → SpinorPair},
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => U p.1 p.2) →
    (∀ t y, slowHalf s (v t y) (m t y) (direction he u y) (U t y) = U t y) →
    ∀ {x : ℂ × ℂ}, x ∈ S ×ˢ Metric.ball 0 r → ∀ {q : ℝ × Y}, foot (Φ x) = q → q ∈ Ω →
    m q.1 q.2 ⬝ᵥ m q.1 q.2 = 1 →
    normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2) * imQ (m q.1 q.2) =
      imQ (v q.1 q.2) * normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2) →
    ∀ {τ : ℍ[ℝ]} (hτ : IsFlatFrame (v q.1 q.2) (direction he u q.2) τ
      (normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2)) (cutSection he u v c q.1 q.2)),
    ‖((hτ.halfIsometry (-s)).symm (flatHessian s (v q.1 q.2) (direction he u q.2) τ
      (normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2))
      (flatForm g ρ (v q.1 q.2) (normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2)))
      (flatSpinor κ g ρ (direction he u q.2) (cutSection he u v c q.1 q.2))
      (fun _ z => U (Φ (x.1, z)).1 (Φ (x.1, z)).2) 0 x.2)).snd‖ ≤
        C * (‖pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) U
          (Φ x).1 (Φ x).2‖ + ‖σ (Φ x).1 (Φ x).2‖ * ∑ k, ‖pathDeriv e U (Φ x).1 (Φ x).2 (unit k)‖ +
            (ρ * ‖σ (Φ x).1 (Φ x).2‖ + 1) * ‖U (Φ x).1 (Φ x).2‖) ∧
      ‖((hτ.halfIsometry s).symm (U (Φ x).1 (Φ x).2)).snd‖ ≤
        C * ‖σ (Φ x).1 (Φ x).2‖ * ‖U (Φ x).1 (Φ x).2‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_hasDiscBounds hn hn1 hv hvl hv1 hm hml hσ hd hc
  obtain ⟨D, hD0, hD⟩ := exists_norm_pathDeriv_sectionCoordinate_sub_le (e := e) hn hn1 hv hv1 hvl
    hσ.contMDiff
  obtain ⟨C₀, δ, hC₀⟩ := hg.exists_radialBounds hκ
  obtain ⟨K₀, hK₀⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_norm_pathDeriv_le_of_forall hvl
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_norm_pathDeriv_le_of_forall hml
  obtain ⟨K₃, hK₃0, hK₃⟩ := exists_norm_pathDeriv_le_of_forall
    (exists_norm_pathDerivs_const_le he hn)
  obtain ⟨K₄, hK₄⟩ : ∃ K, ∀ y, ‖(sliceTerm u 0 he y : SpinorPair →L[ℝ] SpinorPair)‖ ≤ K := by
    have hZ : Continuous (sliceTerm u 0 he) := (contMDiff_sliceTerm_of_direction hn (x := 0)
      ⟨contMDiff_const, contMDiff_const⟩).continuous
    obtain ⟨B, hB⟩ := (isCompact_range (hZ.norm (E := SpinorPair →L[ℝ] SpinorPair))).bddAbove
    exact ⟨B, fun y => hB (mem_range_self y)⟩
  have hC₀0 := hC₀.nonneg
  have hK₀0 : 0 ≤ K₀ := zero_le_one.trans hK₀.one_le
  obtain ⟨C', hC'⟩ : ∃ C', C' = K * (2 * K * C₁ + 10 * C₁ + 2 * D) := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = 3 * C₁ * C₀ * √(2 * κ) + (2 * √(2 * κ) + 4) * C₀ * C₁ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = √(κ / 2) * C₀ ^ 2 * K₀ + (11 * C₀ * K₀ + 18 * C₁ * C₀) := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; positivity
  refine ⟨1 + |K₄| + a₁ + a₂ + 2 * (2 * K₁ + K₂ + K₃) + 2 * (3 * C₁ + C'), by positivity,
    fun {ρ} hρ {c A V S Φ} h {U} hU hUs {x} hx {q} hq hqΩ hmq hmν {τ} hτ => ?_⟩
  subst hq
  have hpV := h.bijOn.mapsTo hx
  have hpd : ‖σ (Φ x).1 (Φ x).2‖ < d := hpV.1.trans_le hrd
  have h0 := hd.eq_zero (Φ x) hpd
  have hff : foot (foot (Φ x)) = foot (Φ x) := hd.eq_self _ h0
  have hb := hC₁ c h.norm_eq_one (Φ x) hpd hqΩ
  have hp1 := h.norm_cutSection (Φ x) hpV.1 hpV.2
  have hq1 : ‖cutSection he u v c (foot (Φ x)).1 (foot (Φ x)).2‖ = 1 := hτ.norm_spinor
  have hz := h.coordinate_eq x hx
  have hX (w : ℂ) := h.norm_chartVector_sub_le hx hn hn1 hv hv1 hσ hd hrd hqΩ hK hb
    (hD c h.norm_eq_one (Φ x).1 (Φ x).2) w
  have hf := hb.norm_fieldTerm_sub_le hs (κ := κ) hn hn1 hv hv1 hσ hp1 hq1 hg hC₀ hK₀
    (zero_lt_one.trans_le hρ) hC₁0 hqΩ h0 (U (Φ x).1 (Φ x).2)
  rw [hz, ← ha₁, ← ha₂] at hf
  have hε : ‖imQ (v (Φ x).1 (Φ x).2) - imQ (v (foot (Φ x)).1 (foot (Φ x)).2)‖ +
      ‖imQ (m (Φ x).1 (Φ x).2) - imQ (m (foot (Φ x)).1 (foot (Φ x)).2)‖ +
        ‖imQ (direction he u (Φ x).2) - imQ (direction he u (foot (Φ x)).2)‖ ≤
          3 * C₁ * ‖σ (Φ x).1 (Φ x).2‖ := by
    linarith [hb.norm_field_le, hb.norm_plane_le, hb.norm_direction_le]
  constructor
  · have hsU (b : ℍ[ℝ]) (hb : ‖b‖ = 1) :
        ‖(isLinearMap_pathDeriv (e := e) U (Φ x).1 (Φ x).2).mk' _ b -
          slowHalf s (v (Φ x).1 (Φ x).2) (m (Φ x).1 (Φ x).2) (direction he u (Φ x).2)
            ((isLinearMap_pathDeriv (e := e) U (Φ x).1 (Φ x).2).mk' _ b)‖ ≤
              (2 * K₁ + K₂ + K₃) * ‖U (Φ x).1 (Φ x).2‖ := by
      refine (norm_pathDeriv_sub_slowHalf_le hv hm (n := fun _ => direction he u)
        (hn.comp contMDiff_snd) hU hv1 (fun _ => hn1) hUs _ _ b).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := hK₁ (Φ x).1 (Φ x).2 b
      have h2 := hK₂ (Φ x).1 (Φ x).2 b
      have h3 := hK₃ (Φ x).1 (Φ x).2 b
      rw [hb, mul_one] at h1 h2 h3
      linarith
    have hX1 := hX 1
    have hX2 := hX I
    simp only [one_re, one_im, I_re, I_im, one_smul, zero_smul, add_zero, zero_add, norm_one,
      norm_I, mul_one, ← hC'] at hX1 hX2
    have h2 := fderiv_comp_disc (he := he) (x := x) (hU.mdifferentiableAt (by simp))
      (h.mdifferentiableAt hx)
    have h4 : ‖sliceTerm u 0 he (Φ x).2 (U (Φ x).1 (Φ x).2)‖ ≤ |K₄| * ‖U (Φ x).1 (Φ x).2‖ :=
      ((sliceTerm u 0 he (Φ x).2 : SpinorPair →L[ℝ] SpinorPair).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hK₄ _).trans (le_abs_self _)) (norm_nonneg _))
    rw [flatHessian_const, h2, h2]
    refine (hτ.norm_snd_le hs (hv1 (Φ x).1 (Φ x).2) (hn1 (Φ x).2) hmq hmν
      (D := (isLinearMap_pathDeriv (e := e) U (Φ x).1 (Φ x).2).mk' _)
      (norm_pathDeriv_le_sum U (Φ x).1 (Φ x).2) hsU hε hX1 hX2
      (sliceTerm u 0 he (Φ x).2 (U (Φ x).1 (Φ x).2))
      (fieldTerm s (direction he u (Φ x).2) (vortexForm he u v g ρ P σ (Φ x).1 (Φ x).2)
        (vortexSpinor κ g ρ σ B (Φ x).1 (Φ x).2) (U (Φ x).1 (Φ x).2)) _).trans
      ((add_le_add (add_le_add le_rfl (add_le_add h4 hf)) le_rfl).trans ?_)
    exact sum_le (zero_le_one.trans hρ) (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (abs_nonneg K₄)
        ha₁0 ha₂0 (by positivity) hC₁0 hC'0
  · have h1 : slowHalf s (v (Φ x).1 (Φ x).2) (m (Φ x).1 (Φ x).2) (direction he u (Φ x).2)
        (U (Φ x).1 (Φ x).2) = U (Φ x).1 (Φ x).2 := hUs _ _
    have h2 := hτ.norm_snd_halfIsometry_symm_le hmν hs (U (Φ x).1 (Φ x).2)
    have h3 := norm_slowHalf_sub_slowHalf_le (s := s) (m := m (Φ x).1 (Φ x).2)
      (n' := direction he u (foot (Φ x)).2) (hv1 (Φ x).1 (Φ x).2)
      (hv1 (foot (Φ x)).1 (foot (Φ x)).2) hmq (hn1 (Φ x).2) (U (Φ x).1 (Φ x).2)
    rw [h1] at h3
    refine h2.trans (h3.trans ?_)
    refine mul_le_mul_of_nonneg_right (hε.trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg K₄]) (norm_nonneg _)

end Main

end SeibergWitten.VortexSurface
