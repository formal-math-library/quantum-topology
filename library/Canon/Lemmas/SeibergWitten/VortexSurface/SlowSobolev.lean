/-
The inequality of Sobolev for slow variations near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyIntegrable
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaneSobolev

/-!
# Slow variations near a holomorphic curve

The slow variations of a vortex along a holomorphic curve are sections of a line bundle. The
linearised Seiberg-Witten equations contain only their derivatives along the planes that are tangent
to the curve. We show that this is enough for an inequality of Sobolev with exponent four, if one of
the two factors contains all derivatives.

## Main results

* `SeibergWitten.VortexSurface.exists_pathMean_planeDeriv_le_of_slow`: the linearised equations
  control the derivatives along the planes.
* `SeibergWitten.VortexSurface.exists_pathFour_sq_le_of_slow`: the inequality of Sobolev.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {m : ℝ → Y → Fin 3 → ℝ}

omit [T2Space Y] in
/-- The zero field changes slowly along all planes. -/
theorem exists_isSlowAlong_zero (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C) : ∃ K₀ : ℝ, ∀ K, K₀ ≤ K →
      ∀ (v : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y)), (∀ t y, (t, y) ∈ Ω → m t y ⬝ᵥ m t y = 1) →
        IsSlowAlong he u v m Ω K 1 (fun _ _ => 0) (fun _ _ => 0) := by
  obtain ⟨C, -, hC⟩ := exists_norm_pathCurvature_le hn
  obtain ⟨D, -, hD⟩ := exists_norm_pathDirac_le hn
  choose M₁ h1 using fun i : Fin 4 => hml [i]
  choose M₂ h2 using fun i : Fin 4 × Fin 4 => hml [i.1, i.2]
  obtain ⟨K₀, hK⟩ := Finset.exists_le (Finset.univ.image M₁ ∪ Finset.univ.image M₂ ∪ {0, C})
  have h0 (t : ℝ) (y : Y) (h : ℍ[ℝ]) : pathDeriv e (fun _ _ => (0 : ℍ[ℝ])) t y h = 0 :=
    pathDeriv_const 0 h
  have hK0 : 0 ≤ K₀ := hK 0 (by simp)
  refine ⟨K₀, fun K hKK v Ω hm1 => ?_⟩
  have hK' := hK0.trans hKK
  have hβ (t : ℝ) (y : Y) : betaPart (v t y) (direction he u y) 0 = 0 := by simp [betaPart]
  exact
    { dotProduct_plane := hm1
      norm_plane_le := fun t y i j _ => ⟨(h1 i t y).trans ((hK _ (by simp)).trans hKK), by
        rw [mul_one]
        exact (h2 (i, j) t y).trans ((hK _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))))).trans hKK)⟩
      norm_le := fun t y _ => by simpa using hK'
      along_le := fun t y h _ _ => by
        simp only [h0, inner_zero_left, abs_zero, norm_zero, mul_one]
        exact ⟨by positivity, by positivity, by positivity, fun _ => by positivity⟩
      norm_betaPart_le := fun t y i _ => by
        simp only [hβ, h0, norm_zero, mul_one]
        exact ⟨hK', hK'⟩
      norm_pathDirac_le := fun t y _ => by
        refine (hD (fun _ _ => 0) t y).trans ?_
        simpa [h0] using hK'
      exists_pathCurvature_le := fun t y _ => ⟨0, le_rfl, by
        rw [zero_smul, add_zero, mul_one]
        refine (hC (fun _ _ => 0) t y 0 (contMDiff_const.mdifferentiableAt (n := ∞) (by simp))
          (by simp) fun k => by rw [h0, norm_zero]).trans ?_
        rw [add_zero, mul_one]
        exact (hK C (by simp)).trans hKK⟩ }

variable [MeasurableSpace Y] [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {d : ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
  (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
  (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
  (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)

include hu hu0 hv hvl hv1 hσ hd hc hΩ hm hml hm1 hm2

/-- **The linearised equations control the derivatives of slow variations along the planes** of a
holomorphic curve. -/
theorem exists_pathMean_planeDeriv_le_of_slow : ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℝ → Y → SpinorPair,
    IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) V →
    (∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) → ∀ k,
    pathMean e (planeDeriv e v m V k) ≤
      C * (pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y)
        (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) +
      (∑ i, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) + pathMean e V) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 := fun y => dotProduct_direction_self he u (hu0 y)
  obtain ⟨K₀, hK₀⟩ := exists_isSlowAlong_zero hn hml
  obtain ⟨K₁, hK₁0, hK₁⟩ :=
    exists_isNearlyIntegrable hn hn1 hv hvl hv1 hσ hd hc hΩ hm hml hm1 hm2
  obtain ⟨C, hC0, hC⟩ := IsNearlyIntegrable.exists_pathMean_planeDeriv_le he hv hvl hv1 hu hu0
  set K := max (max 1 K₀) K₁
  have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  set Ω' := Ω ∩ {p : ℝ × Y | ‖σ p.1 p.2‖ < d}
  refine ⟨C * K, by positivity, fun V hV hs k => ?_⟩
  have hm1' (t : ℝ) (y : Y) (hp : (t, y) ∈ closure (interior Ω')) : m t y ⬝ᵥ m t y = 1 := by
    refine closure_minimal (t := {p : ℝ × Y | m p.1 p.2 ⬝ᵥ m p.1 p.2 = 1})
      (fun p hp => hm1 p.1 p.2 (interior_subset hp).1 (interior_subset hp).2)
      (isClosed_eq (hm.continuous.dotProduct hm.continuous) continuous_const) hp
  have hV' : IsTestField (closure (interior Ω')) V := ⟨hV.1, hV.2.1, closure_mono
    (interior_maximal ((subset_tsupport _).trans hV.2.2) hV.1.continuous.isOpen_support)⟩
  have hD (i : Fin 4) := hV.pathDeriv he (unit i)
  set b := ∑ i, pathMean e fun t y => pathDeriv e V t y (unit i)
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => pathMean_nonneg _
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, C * K * (ε * b) ≤ δ := ⟨δ / (C * K * b + 1), by positivity, by
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith⟩
  set w : ℝ → Y → ℝ := fun t y => √(‖σ t y‖ ^ 2 + ε ^ 2)
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => w p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun q : ℍ[ℝ] => √(‖q‖ ^ 2 + ε ^ 2) :=
      ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun q => by positivity
    exact h1.comp_contMDiff hσ.contMDiff
  have hσw (t : ℝ) (y : Y) : ‖σ t y‖ ≤ |w t y| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  have h1 := hC K 1 (closure (interior Ω')) m (fun _ _ => 0) (fun _ _ => 0) w V hK1 le_rfl hm hw
    (hK₀ K ((le_max_right _ _).trans (le_max_left _ _)) v _ hm1')
    (fun f hf t y hp j k => (hK₁ w hσw f hf t y hp j k).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) hV' hs k
  have h2 (i : Fin 4) : pathMean e (fun t y => w t y • pathDeriv e V t y (unit i)) ≤
      pathMean e (fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) +
        ε * pathMean e fun t y => pathDeriv e V t y (unit i) := by
    have h3 := (IsCompactPath.norm_le_add he (h := fun t y => w t y • pathDeriv e V t y (unit i))
      ((hD i).isCompactPath.of_eq_zero (g := fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i))
        (hσ.contMDiff.continuous.norm.smul (hD i).1.continuous) fun t y h => by rw [h, smul_zero])
      (hD i).isCompactPath zero_le_one hε.le fun t y => ?_).1
    · rwa [one_mul] at h3
    · rw [norm_smul, norm_smul, one_mul, norm_norm, ← add_mul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (norm_nonneg _)
      nlinarith [mul_nonneg (norm_nonneg (σ t y)) hε.le]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C * K)
  linarith

/-- **The inequality of Sobolev for slow variations** along a holomorphic curve: the norm with
exponent four needs only one half of the derivatives across the curve. -/
theorem exists_pathFour_sq_le_of_slow : ∃ C : ℝ, ∀ V : ℝ → Y → SpinorPair,
    IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) V →
    (∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) →
    pathFour e V ^ 2 ≤ C * (pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y)
        (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) +
      (∑ i, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) + pathMean e V) *
        pathMeanOne e V := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_pathMean_planeDeriv_le_of_slow hu hu0 hv hvl hv1 hσ hd hc hΩ hm hml
    hm1 hm2
  obtain ⟨C₂, hC₂, h2⟩ := exists_pathFour_sq_le_of_planes hσ hv hm (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) hvl hv1 hm1 hm2 hml SpinorPair
  refine ⟨C₂ * (4 * C₁ + 1), fun V hV hs => (h2 V hV).trans (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (pathMean_nonneg _) (Finset.sum_nonneg fun k _ => pathMean_nonneg _)))⟩
  have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 V hV hs k
  have h4 := pathMean_nonneg (e := e) fun t y => slowValue (v t y) (m t y) (direction he u y)
    (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  push_cast at h3
  linarith

end SeibergWitten.VortexSurface
