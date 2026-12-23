/-
The linearised Seiberg-Witten equations on the zero modes along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ComodeBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscJets
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroVolume

/-!
# The linearised equation on the modes along a curve

The linearised Seiberg-Witten equations take the zero modes along a holomorphic curve, with a
correction of order zero, to modes of the second type. On the normal fields this is the linearised
equation of the curve.

## Main result

* `SeibergWitten.VortexSurface.exists_pathHessian_mode`
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The estimates at a point: `M` is a mode of the second type, and `T` is nearly orthogonal to the
modes `A` of this type. -/
private theorem norm_add_le_of_parts {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {C c ρ r S n a b : ℝ} {A M T V : W} (hC : 0 ≤ C) (hc : 0 < c) (hρ : 1 ≤ ρ) (hr : 0 ≤ r)
    (hS : 0 ≤ S) (hn : 0 ≤ n) (hA : ‖A‖ ≤ C * ρ * Real.exp (-(c * ρ * r)) * n)
    (hAT : |⟪A, T⟫| ≤ C * Real.exp (-(c * ρ * r)) * n * |b|)
    (hM : ‖M‖ ≤ C * ρ * Real.exp (-(c * ρ * r)) * (r * S)) (hT : ‖T‖ ≤ |a| + |b|)
    (hV : |a| + |b| + ρ * ‖V‖ ≤ C * ρ * Real.exp (-(c * ρ * r)) * S) :
    ‖M + T + V‖ ≤ C * (2 / c + 1) * ρ * Real.exp (-(c / 2 * ρ * r)) * S ∧
      |⟪A, M + T + V⟫| ≤ C ^ 2 * (2 / c + 2) * ρ * Real.exp (-(c / 2 * ρ * r)) * (n * S) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h1 := mul_exp_neg_le hc (ρ * r)
  rw [← mul_assoc c, ← mul_assoc (c / 2)] at h1
  set E := Real.exp (-(c * ρ * r))
  set F := Real.exp (-(c / 2 * ρ * r))
  have hE : 0 < E := Real.exp_pos _
  have hF : 0 < F := Real.exp_pos _
  have hEF : E ≤ F := Real.exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg hc.le hρ0.le) hr])
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h2 : r * E ≤ 2 / c * F := by
    refine le_trans ?_ h1
    rw [mul_comm ρ r, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE.le hρ) hr
  constructor
  · have h3 : ‖V‖ ≤ ρ * ‖V‖ := le_mul_of_one_le_left (norm_nonneg V) hρ
    have h4 := calc C * ρ * E * (r * S) = C * ρ * S * (r * E) := by ring
      _ ≤ C * ρ * S * (2 / c * F) := by gcongr
    have h5 : C * ρ * E * S ≤ C * ρ * F * S := by gcongr
    linarith [norm_add₃_le (a := M) (b := T) (c := V)]
  · have h3 : |⟪A, M⟫| ≤ C ^ 2 * (2 / c) * ρ * F * (n * S) := by
      refine (abs_real_inner_le_norm A M).trans ((mul_le_mul hA hM (norm_nonneg M)
        (by positivity)).trans ?_)
      calc _ = C ^ 2 * ρ * (n * S) * (E * (ρ * r * E)) := by ring
        _ ≤ C ^ 2 * ρ * (n * S) * (1 * (2 / c * F)) := by gcongr
        _ = _ := by ring
    have h4 {x : ℝ} (hx : x ≤ C * ρ * E * S) : C * E * n * x ≤ C ^ 2 * ρ * F * (n * S) := by
      calc _ ≤ C * E * n * (C * ρ * E * S) := by gcongr
        _ = C ^ 2 * ρ * (n * S) * (E * E) := by ring
        _ ≤ C ^ 2 * ρ * (n * S) * (1 * F) := by gcongr
        _ = _ := by ring
    have h5 := h4 (x := |b|) (by linarith [abs_nonneg a, mul_nonneg hρ0.le (norm_nonneg V)])
    have h6 := h4 (x := ρ * ‖V‖) (by linarith [abs_nonneg a, abs_nonneg b])
    have h7 := (abs_real_inner_le_norm A V).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg V))
    rw [inner_add_right, inner_add_right]
    linarith [abs_add_three ⟪A, M⟫ ⟪A, T⟫ ⟪A, V⟫]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hg : IsProfile κ g) (hκ : 0 < κ)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d →
    foot p = foot q → p ∈ Ω → q ∈ Ω) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hn hn1 hv hv1 hσ in
/-- The curve has volume zero. -/
theorem ae_ne_zero :
    ∀ᵐ p : ℝ × Y ∂(volume.prod (frameVolume e)), p ∈ Ω → σ p.1 p.2 ≠ 0 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  refine ae_iff.2 (measure_null_of_locally_null _ fun p hp => ?_)
  obtain ⟨hp, h0⟩ := Classical.not_imp.1 hp
  obtain ⟨U, hU, C, r₀, -, hr₀, h⟩ := hσ.exists_measure_tube_le hn hn1 hv hv1 hp (not_not.1 h0)
  refine ⟨{q ∈ U | ‖σ q.1 q.2‖ ≤ 0}, ?_, ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with q hq hq'
    exact ⟨hq, (norm_eq_zero.2 (not_not.1 (Classical.not_imp.1 hq').2)).le⟩
  · simpa using h 0 le_rfl hr₀.le

include hg hκ hu hu0 hv hvl hv1 hσ in
omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] in
/-- The linearised equations on a mode, at a point off the curve. -/
private theorem exists_norm_pathHessian_mode_sub_le : ∃ C c ρ₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ →
    ∃ Z : ℝ → Y → ℍ[ℝ] →L[ℝ] SpinorPair,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] SpinorPair) ∞ (fun p : ℝ × Y => Z p.1 p.2) ∧
    (∀ t y, (t, y) ∈ Ω → ‖Z t y‖ ≤ C * Real.exp (-(c * ρ * ‖σ t y‖))) ∧
    ∀ N w x : ℝ → Y → ℍ[ℝ], ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => N p.1 p.2) →
    (∀ t y, imQ (v t y) * N t y = N t y * imQ (direction he u y)) → ∀ t y S, (t, y) ∈ Ω →
    σ t y ≠ 0 → ‖N t y‖ + ∑ k, ‖pathDeriv e N t y (unit k)‖ ≤ S →
    ‖curveOperator he u P B σ N t y - w t y‖ ≤ ‖σ t y‖ * S →
      ‖pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
          (fun s z => mode v e κ g ρ σ N s z + Z s z (N s z)) t y - comode he u κ g ρ σ w t y‖ ≤
        C * ρ * Real.exp (-(c * ρ * ‖σ t y‖)) * S ∧
      |⟪comode he u κ g ρ σ x t y,
        pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
          (fun s z => mode v e κ g ρ σ N s z + Z s z (N s z)) t y - comode he u κ g ρ σ w t y⟫| ≤
        C * ρ * Real.exp (-(c * ρ * ‖σ t y‖)) * (‖x t y‖ * S) := by
  obtain ⟨C₁, c₁, ρ₁, hc₁, h1⟩ := exists_pathHessian_mode_apply hu hu0 hg hκ hv hvl hv1 hσ
  obtain ⟨C₂, c₂, ρ₂, hc₂, h2⟩ := exists_norm_comode_le hg hκ (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) hv hvl hv1 hσ
  obtain ⟨c, hc0, hcc₁, hcc₂⟩ : ∃ c > 0, c ≤ c₁ ∧ c ≤ c₂ :=
    ⟨min c₁ c₂, lt_min hc₁ hc₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C, hC0, hC₁, hC₂⟩ : ∃ C ≥ 0, C₁ ≤ C ∧ C₂ ≤ C :=
    ⟨max 0 (max C₁ C₂), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨C + C * (2 / c + 1) + C ^ 2 * (2 / c + 2), c / 2, max 1 (max ρ₁ ρ₂), by positivity,
    half_pos hc0, fun ρ hρ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hCE {C' c' : ℝ} (h : C' ≤ C) (h' : c ≤ c') (t : ℝ) (y : Y) :
      C' * Real.exp (-(c' * ρ * ‖σ t y‖)) ≤ C * Real.exp (-(c * ρ * ‖σ t y‖)) :=
    mul_le_mul h (Real.exp_le_exp.2 (neg_le_neg (by gcongr))) (Real.exp_pos _).le hC0
  have hK1 : 0 ≤ C * (2 / c + 1) := by positivity
  have hK2 : 0 ≤ C ^ 2 * (2 / c + 2) := by positivity
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := h1 ρ hρ₁
  refine ⟨Z, hZ, fun t y hy => (hZ1 t y hy).trans ((hCE hC₁ hcc₁ t y).trans (mul_le_mul
    (by linarith) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity))),
      fun N w x hN hNv t y S hy h0 hS hw => ?_⟩
  · gcongr
    linarith
  obtain ⟨a, b, V, hV, hV'⟩ := hZ2 N hN hNv t y hy h0
  have h3 : pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
      (fun s z => mode v e κ g ρ σ N s z + Z s z (N s z)) t y - comode he u κ g ρ σ w t y =
        comode he u κ g ρ σ (fun t y => curveOperator he u P B σ N t y - w t y) t y +
          WithLp.toLp 2 (a + b • imQ (v t y), 0) + V := by
    rw [hV, comode_sub, add_sub_right_comm, add_sub_right_comm]
  have hS0 : 0 ≤ S := le_trans (by positivity) hS
  have h4 (x : ℝ → Y → ℍ[ℝ]) : ‖comode he u κ g ρ σ x t y‖ ≤
      C * ρ * Real.exp (-(c * ρ * ‖σ t y‖)) * ‖x t y‖ := by
    refine (h2 ρ hρ₂ x t y hy).1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [mul_le_mul_of_nonneg_left (hCE hC₂ hcc₂ t y) hρ0.le]
  have h5 := (h4 fun t y => curveOperator he u P B σ N t y - w t y).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))
  have h6 := ((h2 ρ hρ₂ x t y hy).2 a b).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hCE hC₂ hcc₂ t y) (norm_nonneg _)) (abs_nonneg b))
  have h7 : ‖(WithLp.toLp 2 (a + b • imQ (v t y), 0) : SpinorPair)‖ ≤ |a| + |b| := by
    rw [WithLp.norm_toLp_fst]
    refine (norm_add_le _ _).trans_eq ?_
    rw [Quaternion.norm_coe, norm_smul, norm_imQ (hv1 t y), mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have h8 : |a| + |b| + ρ * ‖V‖ ≤ C * ρ * Real.exp (-(c * ρ * ‖σ t y‖)) * S := by
    refine hV'.trans (mul_le_mul ?_ hS (by positivity) (by positivity))
    linarith [mul_le_mul_of_nonneg_left (hCE hC₁ hcc₁ t y) hρ0.le]
  rw [h3]
  obtain ⟨h9, h10⟩ := norm_add_le_of_parts hC0 hc0 hρ1 (norm_nonneg (σ t y)) hS0
    (norm_nonneg (x t y)) (h4 x) h6 h5 h7 h8
  refine ⟨h9.trans ?_, h10.trans ?_⟩ <;> gcongr <;> linarith

include hn hn1 hv hvl hv1 hσ hd hc in
/-- **Thin tubes**: the squares of functions that are constant on normal discs. -/
theorem exists_integral_exp_mul_spread_le {c : ℝ} (hc0 : 0 < c) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ ρ, ρ₀ ≤ ρ → ∀ f : ℝ → Y → ℍ[ℝ], IsTestField univ f → IsTestField Ω (spread σ d foot f) →
      ∫ p : ℝ × Y, Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) *
        spread σ d foot (fun t y => ‖f t y‖ ^ 2) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤
          (C / ρ * curveMean e σ d foot f) ^ 2 := by
  obtain ⟨C, ρ₀, h⟩ := exists_integral_spread_le hn hn1 hv hvl hv1 hσ hd hc hc0
  have hd0 := hd.pos
  set ρ₁ := max ρ₀ (3 / d)
  have hρ₁ : 0 < ρ₁ := (by positivity : 0 < 3 / d).trans_le (le_max_right _ _)
  refine ⟨|C| * ρ₁ * d, ρ₀, by positivity, fun ρ hρ f hf hF => ?_⟩
  obtain ⟨h1, h2⟩ := hf.isCompactPath_spread_norm_sq hσ hd hF
  have hfc : HasCompactSupport fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2 :=
    hf.2.1.mono fun p hp h0 => hp (by simp [show f p.1 p.2 = 0 from h0])
  have h3 (ρ : ℝ) (hρ : ρ₀ ≤ ρ) :=
    h ρ hρ _ (hf.1.continuous.norm.pow 2) hfc (fun _ _ => sq_nonneg _) h2
  have h4 : ∫ p in {p : ℝ × Y | ρ₁ * ‖σ p.1 p.2‖ ≤ 1}, spread σ d foot (fun t y => ‖f t y‖ ^ 2)
      p.1 p.2 ∂(volume.prod (frameVolume e)) ≤ pathMean e (spread σ d foot f) ^ 2 := by
    have hm : MeasurableSet {p : ℝ × Y | ρ₁ * ‖σ p.1 p.2‖ ≤ 1} :=
      (isClosed_le (continuous_const.mul hσ.contMDiff.continuous.norm)
        continuous_const).measurableSet
    rw [pathMean_sq, setIntegral_congr_fun (g := fun p : ℝ × Y => ‖spread σ d foot f p.1 p.2‖ ^ 2)
      hm fun p hp => ?_]
    · exact setIntegral_le_integral (hF.integrable_norm_sq he) (ae_of_all _ fun _ => sq_nonneg _)
    · have h5 : 3 / d * ‖σ p.1 p.2‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans hp
      rw [div_mul_eq_mul_div, div_le_one hd0] at h5
      simp only [spread, tubeCutoff_eq_one hd0 (by linarith : ‖σ p.1 p.2‖ ≤ d / 3), one_smul]
  have h5 : 0 ≤ ∫ p : ℝ × Y, spread σ d foot (fun t y => ‖f t y‖ ^ 2) p.1 p.2
      ∂(volume.prod (frameVolume e)) :=
    integral_nonneg fun p => mul_nonneg tubeCutoff_mem_Icc.1 (sq_nonneg _)
  calc _ ≤ |C| / ρ ^ 2 * (|C| * ρ₁ ^ 2 * pathMean e (spread σ d foot f) ^ 2) := by
        refine (h3 ρ hρ).1.trans (mul_le_mul (div_le_div_of_nonneg_right (le_abs_self C)
          (sq_nonneg ρ)) ((h3 ρ₁ (le_max_left _ _)).2.trans ?_) h5 (by positivity))
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ρ₁)) h4
          (integral_nonneg fun p => mul_nonneg tubeCutoff_mem_Icc.1 (sq_nonneg _)) (by positivity)
    _ = _ := by
        rw [curveMean]
        field_simp

include hn hn1 hv hvl hv1 hσ hd hΩ hc in
/-- **Thin tubes**: normal fields and their derivatives. -/
theorem exists_integral_exp_mul_curveJet_le {c : ℝ} (hc0 : 0 < c) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ ρ, ρ₀ ≤ ρ → ∀ η : ℝ → Y → ℍ[ℝ], IsTestField univ η → IsTestField Ω (spread σ d foot η) →
      IsCompactPath (spread σ d foot (curveJet e σ d foot η)) ∧
      ∫ p : ℝ × Y, Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) *
        spread σ d foot (curveJet e σ d foot η) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤
          (C / ρ * curveMeanOne e σ d foot η) ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C, ρ₀, hC, h⟩ := exists_integral_exp_mul_spread_le hn hn1 hv hvl hv1 hσ hd hc hc0
  have hd0 := hd.pos
  refine ⟨C, max ρ₀ 0, hC, fun ρ hρ η hη hH => ?_⟩
  have hρ0 : 0 ≤ ρ := (le_max_right _ _).trans hρ
  let F : Option (Fin 4) → ℝ → Y → ℍ[ℝ] := fun i => i.elim η fun k t y =>
    pathDeriv e (spread σ d foot η) t y (unit k)
  have hF (i : Option (Fin 4)) :
      IsTestField univ (F i) ∧ IsTestField Ω (spread σ d foot (F i)) := by
    rcases i with _ | k
    · exact ⟨hη, hH⟩
    · have h1 := hH.pathDeriv he (unit k)
      refine ⟨⟨h1.1, h1.2.1, subset_univ _⟩, isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ
        hc hH h1.1 fun p _ hp => ?_⟩
      change pathDeriv e (spread σ d foot η) p.1 p.2 (unit k) = 0
      rw [pathDeriv_congr (g := fun _ _ => 0) (notMem_tsupport_iff_eventuallyEq.1 hp)]
      simp [pathDeriv, frameDeriv_fun_const]
  have hJ : spread σ d foot (curveJet e σ d foot η) =
      fun t y => ∑ i, spread σ d foot (fun t y => ‖F i t y‖ ^ 2) t y := by
    funext t y
    simp only [spread, curveJet, Fintype.sum_option, smul_add, Finset.smul_sum, F, Option.elim]
  have hm : ∑ i, curveMean e σ d foot (F i) = curveMeanOne e σ d foot η :=
    (Fintype.sum_option _).trans (curveMeanOne_eq hd hσ.contMDiff.continuous η).symm
  have hS (i : Option (Fin 4)) := ((hF i).1.isCompactPath_spread_norm_sq hσ hd (hF i).2).1
  have hE : Continuous fun p : ℝ × Y => Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) :=
    Real.continuous_exp.comp (continuous_const.mul hσ.contMDiff.continuous.norm).neg
  rw [hJ]
  refine ⟨IsCompactPath.sum _ fun i _ => hS i, ?_⟩
  simp only [Finset.mul_sum]
  refine (integral_finsetSum _ fun i _ => (hE.mul (hS i).1).integrable_of_hasCompactSupport
    (hS i).2.mul_left).trans_le ?_
  rw [← hm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => h ρ ((le_max_left _ _).trans hρ) _ (hF i).1 (hF i).2).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => ?_)
  exact mul_nonneg (div_nonneg hC hρ0) (div_nonneg (pathMean_nonneg _) hd0.le)

include hg hκ hu hu0 hv hvl hv1 hσ hd hΩ hc in
/-- **The linearised equation on the modes** is the linearised equation of the curve, for modes with
a correction `Z` of order zero. -/
theorem exists_pathHessian_mode : ∃ C c ρ₀ : ℝ, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ →
    ∃ Z : ℝ → Y → ℍ[ℝ] →L[ℝ] SpinorPair,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] SpinorPair) ∞ (fun p : ℝ × Y => Z p.1 p.2) ∧
    (∀ t y, (t, y) ∈ Ω → ‖Z t y‖ ≤ C * Real.exp (-(c * ρ * ‖σ t y‖))) ∧
    ∀ η w : ℝ → Y → ℍ[ℝ], IsTestField Set.univ η → IsTestField Ω (spread σ d foot η) →
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField Set.univ w →
    (∀ t y, σ t y = 0 →
      w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
    IsConormal he u v σ w ∧ pathMean e (fun t y =>
        pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) (fun s z =>
          mode v e κ g ρ σ (normalField he u v σ d foot η) s z +
            Z s z (normalField he u v σ d foot η s z)) t y -
          comode he u κ g ρ σ (spread σ d foot w) t y) ≤ C * curveMeanOne e σ d foot η ∧
      ∀ x : ℝ → Y → ℍ[ℝ], IsTestField Set.univ x → IsTestField Ω (spread σ d foot x) →
        |∫ p : ℝ × Y, ⟪comode he u κ g ρ σ (spread σ d foot x) p.1 p.2,
          pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) (fun s z =>
            mode v e κ g ρ σ (normalField he u v σ d foot η) s z +
              Z s z (normalField he u v σ d foot η s z)) p.1 p.2 -
            comode he u κ g ρ σ (spread σ d foot w) p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
          C / ρ * curveMean e σ d foot x * curveMeanOne e σ d foot η := by
  have := isFiniteMeasure_frameVolume he
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, c, ρ₁, hC₁, hc0, h1⟩ :=
    exists_norm_pathHessian_mode_sub_le hg hκ hu hu0 hv hvl hv1 hσ
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_normalField_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C₄, ρ₄, hC₄, h4⟩ := exists_integral_exp_mul_spread_le hn hn1 hv hvl hv1 hσ hd hc hc0
  obtain ⟨C₅, ρ₅, hC₅, h5⟩ := exists_integral_exp_mul_curveJet_le hn hn1 hv hvl hv1 hσ hd hΩ hc hc0
  set K := C₁ * (5 * √C₃)
  have hK : 0 ≤ K := by positivity
  refine ⟨C₁ + K * C₅ + K * C₄ * C₅, c, max 1 (max ρ₁ (max ρ₄ ρ₅)), hc0, fun ρ hρ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₄, hρ₅⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hK5 : 0 ≤ K * C₅ := by positivity
  have hK45 : 0 ≤ K * C₄ * C₅ := by positivity
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := h1 ρ hρ₁
  refine ⟨Z, hZ, fun t y hy => (hZ1 t y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.exp_pos _).le), fun η w hη hH hηv hw hwη => ?_⟩
  set N := normalField he u v σ d foot η
  have hN : IsTestField Ω N := isTestField_normalField hn hv hH
  have hNv (t : ℝ) (y : Y) : imQ (v t y) * N t y = N t y * imQ (direction he u y) :=
    imQ_mul_alphaPart (hv1 t y) (hn1 y)
  have hwΩ : IsTestField Ω (spread σ d foot w) := by
    refine isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc hN hw.1 fun p h0 hp => ?_
    rw [hwη p.1 p.2 h0, curveOperator_congr (η' := fun _ _ => 0)
      (notMem_tsupport_iff_eventuallyEq.1 hp), curveOperator_zero]
  obtain ⟨hJ, hJ1⟩ := h5 ρ hρ₅ η hη hH
  set J := spread σ d foot (curveJet e σ d foot η)
  have hJ0 (t : ℝ) (y : Y) : 0 ≤ J t y := mul_nonneg tubeCutoff_mem_Icc.1
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _))
  set D : ℝ → Y → SpinorPair := fun t y =>
    pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) (fun s z =>
      mode v e κ g ρ σ N s z + Z s z (N s z)) t y - comode he u κ g ρ σ (spread σ d foot w) t y
    with hDdef
  have hD : ∀ᵐ p : ℝ × Y ∂(volume.prod (frameVolume e)), ∀ x : ℝ → Y → ℍ[ℝ],
      ‖D p.1 p.2‖ ≤ K * ρ * Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) * √(J p.1 p.2) ∧
      |⟪comode he u κ g ρ σ x p.1 p.2, D p.1 p.2⟫| ≤
        K * ρ * Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) * (‖x p.1 p.2‖ * √(J p.1 p.2)) := by
    filter_upwards [ae_ne_zero hn hn1 hv hv1 hσ] with p hp x
    by_cases hpΩ : p ∈ Ω
    · obtain ⟨h6, h7⟩ := h3 η w hη.1 hH hwη p.1 p.2
      have h8 {x : ℝ} (hx : x ^ 2 ≤ C₃ * J p.1 p.2) : x ≤ √C₃ * √(J p.1 p.2) := by
        rw [← Real.sqrt_mul hC₃]
        exact Real.le_sqrt_of_sq_le hx
      have h9 (k : Fin 4) : ‖pathDeriv e N p.1 p.2 (unit k)‖ ≤ √C₃ * √(J p.1 p.2) :=
        h8 ((Finset.single_le_sum (f := fun k => ‖pathDeriv e N p.1 p.2 (unit k)‖ ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ k)).trans
            ((le_add_of_nonneg_left (sq_nonneg _)).trans h6))
      have h10 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h9 k
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h10
      push_cast at h10
      have h11 := h8 ((le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _)).trans h6)
      have h12 : ‖curveOperator he u P B σ N p.1 p.2 - spread σ d foot w p.1 p.2‖ ≤
          ‖σ p.1 p.2‖ * (5 * √C₃ * √(J p.1 p.2)) := by
        refine le_of_sq_le_sq (h7.trans ?_) (by positivity)
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hJ0 _ _), Real.sq_sqrt hC₃]
        have h12 : 0 ≤ C₃ * ‖σ p.1 p.2‖ ^ 2 * J p.1 p.2 := mul_nonneg (by positivity) (hJ0 _ _)
        linarith
      obtain ⟨h13, h14⟩ := hZ2 N (spread σ d foot w) x hN.1 hNv p.1 p.2 (5 * √C₃ * √(J p.1 p.2)) hpΩ
        (hp hpΩ) (by linarith) h12
      exact ⟨h13.trans_eq (by ring), h14.trans_eq (by ring)⟩
    · have h6 : D p.1 p.2 = 0 := by
        have h6 : ∀ᶠ q : ℝ × Y in 𝓝 p, N q.1 q.2 = 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun h => hpΩ (hN.2.2 h)
        have h7 : ∀ᶠ q : ℝ × Y in 𝓝 p,
            mode v e κ g ρ σ N q.1 q.2 + Z q.1 q.2 (N q.1 q.2) = 0 := by
          filter_upwards [h6] with q hq
          simp [mode, modeValue, normalVector, hq]
        have h8 : spread σ d foot w p.1 p.2 = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => spread σ d foot w p.1 p.2)
            fun h => hpΩ (hwΩ.2.2 h)
        have h9 : comode he u κ g ρ σ (spread σ d foot w) p.1 p.2 = 0 := by
          simp [comode, modeValue, h8]
        rw [hDdef]
        beta_reduce
        rw [h9, sub_zero, VortexSurface.pathHessian, h7.self_of_nhds,
          pathDeriv_congr (g := fun _ _ => 0) h7]
        simp [← symbolBilin_apply, VortexSurface.pathDeriv, frameDeriv_fun_const, fieldTerm]
      rw [h6, inner_zero_right, norm_zero, abs_zero]
      constructor <;> positivity
  have hW (t : ℝ) (y : Y) :
      Real.exp (-(c / 2 * ρ * ‖σ t y‖)) ^ 2 = Real.exp (-(c * ρ * ‖σ t y‖)) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hWc : Continuous fun p : ℝ × Y => Real.exp (-(c / 2 * ρ * ‖σ p.1 p.2‖)) :=
    Real.continuous_exp.comp (continuous_const.mul hσ.contMDiff.continuous.norm).neg
  have hS : IsCompactPath fun t y => Real.exp (-(c / 2 * ρ * ‖σ t y‖)) * √(J t y) :=
    hJ.of_eq_zero (hWc.mul hJ.1.sqrt) fun t y h => by rw [h, Real.sqrt_zero, mul_zero]
  have hm0 := curveMeanOne_nonneg (e := e) (σ := σ) hd.pos foot η
  have hS1 : pathMean e (fun t y => Real.exp (-(c / 2 * ρ * ‖σ t y‖)) * √(J t y)) ≤
      C₅ / ρ * curveMeanOne e σ d foot η := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [pathMean_sq]
    refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans_le hJ1
    simp only [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, hW, Real.sq_sqrt (hJ0 _ _)]
  refine ⟨fun t y h0 a b ha hb => ?_, ?_, fun x hx hxΩ => ?_⟩
  · rw [hwη t y h0]
    exact isConormal_curveOperator hn hn1 hv hv1 hσ hd hη.1 hH hηv t y h0 a b ha hb
  · have h6 : pathMean e D ≤
        K * ρ * pathMean e fun t y => Real.exp (-(c / 2 * ρ * ‖σ t y‖)) * √(J t y) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (pathMean_nonneg _))
      rw [mul_pow, pathMean_sq, pathMean_sq, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (((hS.memLp he 2).integrable_norm_pow two_ne_zero).const_mul _) ?_
      filter_upwards [hD] with p hp
      refine (pow_le_pow_left₀ (norm_nonneg _) ((hp fun _ _ => 0).1.trans ?_) 2).trans_eq
        (mul_pow _ _ _)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
      gcongr
      linarith
    refine h6.trans ((mul_le_mul_of_nonneg_left hS1 (by positivity)).trans ?_)
    have h7 : K * ρ * (C₅ / ρ * curveMeanOne e σ d foot η) =
        K * C₅ * curveMeanOne e σ d foot η := by field_simp
    rw [h7]
    exact mul_le_mul_of_nonneg_right (by linarith) hm0
  · have hmx : 0 ≤ curveMean e σ d foot x := div_nonneg (pathMean_nonneg _) hd.pos.le
    have hX : IsCompactPath fun t y => Real.exp (-(c / 2 * ρ * ‖σ t y‖)) • spread σ d foot x t y :=
      hxΩ.isCompactPath.of_eq_zero (hWc.smul hxΩ.1.continuous) fun t y h => by rw [h, smul_zero]
    have hX1 : pathMean e (fun t y => Real.exp (-(c / 2 * ρ * ‖σ t y‖)) • spread σ d foot x t y) ≤
        C₄ / ρ * curveMean e σ d foot x := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [pathMean_sq]
      obtain ⟨h6, -⟩ := hx.isCompactPath_spread_norm_sq hσ hd hxΩ
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (((hWc.pow 2).mul h6.1).integrable_of_hasCompactSupport h6.2.mul_left)
          (ae_of_all _ fun p => ?_)).trans ((integral_congr_ae (ae_of_all _ fun p => ?_)).trans_le
            (h4 ρ hρ₄ x hx hxΩ))
      · simp only [Pi.mul_apply, Pi.pow_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, spread,
          smul_eq_mul]
        have h7 := tubeCutoff_mem_Icc (σ := σ) (a := d) (t := p.1) (y := p.2)
        gcongr
        exact pow_le_of_le_one h7.1 h7.2 two_ne_zero
      · simp only [Pi.mul_apply, Pi.pow_apply, hW]
    have h6 : |∫ p : ℝ × Y, ⟪comode he u κ g ρ σ (spread σ d foot x) p.1 p.2, D p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤ _ :=
      norm_integral_le_of_norm_le (f := fun p : ℝ × Y =>
        ⟪comode he u κ g ρ σ (spread σ d foot x) p.1 p.2, D p.1 p.2⟫)
          ((hX.integrable_norm_mul_norm he hS).const_mul (K * ρ)) (hD.mono fun p hp => by
            refine (hp (spread σ d foot x)).2.trans_eq ?_
            rw [← hW, norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            ring)
    rw [integral_const_mul] at h6
    refine h6.trans ((mul_le_mul_of_nonneg_left ((hX.integral_norm_mul_norm_le he hS).trans
      (mul_le_mul hX1 hS1 (pathMean_nonneg _) (by positivity))) (by positivity)).trans ?_)
    calc _ = K * C₄ * C₅ / ρ * curveMean e σ d foot x * curveMeanOne e σ d foot η := by field_simp
      _ ≤ _ := by
        gcongr
        linarith

end SeibergWitten.VortexSurface
