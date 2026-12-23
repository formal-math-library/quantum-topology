/-
Solutions of the static equations near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.InvariantSolution
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticDecay
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Solutions of the static equations near a line of zeros

On the product of a line and the plane the static Seiberg-Witten equations near a line of zeros are
a quadratic system of Dirac type that commutes with the half turn about the line. Its linear part at
the solutions on the planes is invertible for pairs that do not change under the half turn, with the
length `fieldSize ^ (-1 / 2)` as local scale. So there is an exact solution near every pair which
solves the equations up to an error that is small in units of this length.

## Main result

* `SeibergWitten.ZeroLine.exists_solution`.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ} {m : ℂ}

/-- The part without derivatives of a smooth family of solutions. -/
private theorem contDiff_staticMass {g : ℝ → ℂ → ℝ}
    (hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => g p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => staticMass κ m (g p.1) p.2 := by
  refine contDiff_clm_apply_iff.2 fun a => ?_
  have h := contDiff_hessian_family (κ := κ) (m := m) (x := fun _ _ => a.fst)
    (y := fun _ _ => a.snd) hg contDiff_const contDiff_const
  exact h

/-- The quadratic terms as a bilinear map. -/
private theorem exists_bracket_eq (κ : ℝ) :
    ∃ q : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      ∀ a b, q a b = bracket κ a b := by
  refine ⟨(LinearMap.mk₂ ℝ (bracket κ) (fun a b c => ?_) (fun r a b => ?_) (fun a b c => ?_)
    fun r a b => ?_).toContinuousBilinearMap, fun a b => rfl⟩ <;>
    refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
      simp [bracket, bracketFirst, bracketSecond] <;> ring

/-- The quadratic terms commute with the half turn. -/
private theorem bracket_halfTurn
    (a b : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    bracket κ (halfTurn a) (halfTurn b) = halfTurn (bracket κ a b) := by
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
    simp [bracket, bracketFirst, bracketSecond, halfTurn]; ring

/-- The half turn about the line. -/
private def turn : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (-ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The linearised static equations as a system that commutes with the half turn. -/
private theorem isInvariantSystem {g : ℝ → ℂ → ℝ}
    (hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => g p.1 p.2) (hgt : ∀ t z, g t (-z) = g t z) :
    IsInvariantSystem staticBasis staticSymbol (fun p => staticMass κ m (g p.1) p.2) turn
      halfTurn where
  inner_symbol i a b := inner_staticSymbol a b i
  clifford i j a := by
    rw [staticSymbol_staticSymbol, ite_smul, zero_smul]
  contDiff := contDiff_staticMass hg
  inner_potential p a b := inner_staticMass a b _ _
  turn_turn p := by simp [turn]
  twist_twist a := ext_parts (fun j => by simp [halfTurn]) fun j => by simp [halfTurn]
  inner_twist a b := by simp [halfTurn, WithLp.prod_inner_apply]
  symbol_comm L := by
    obtain ⟨h0, h1, h2⟩ := staticBasis_apply
    have h3 (v : ℂ) : L (0, -v) = -L (0, v) := by rw [← map_neg, Prod.neg_mk, neg_zero]
    simp [Fin.sum_univ_three, h0, h1, h2, turn, h3, staticSymbol_halfTurn]
  potential_comm p a := by
    have h1 := staticMass_halfTurn (κ := κ) (m := m) a (hgt p.1) (-p.2)
    rwa [neg_neg] at h1

/-- **Solutions of the static equations** near a line of zeros. The terms `T` and `F` belong to the
pair near which we look for a solution. -/
theorem exists_solution (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℂ} {c : ℝ → ℝ}
    {g : ℝ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ t, IsPotential κ (c t) m (g t)) →
    (∀ t, |deriv c t| ≤ ε * ‖m‖) →
      ∀ T : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)), ContDiff ℝ ∞ T →
      (∀ t z v, T (t, -z) (halfTurn v) = halfTurn (T (t, z) v)) →
      (∀ q v, ‖T q v‖ ≤ ε * √(fieldSize (c q.1) m q.2) * ‖v‖) →
      ∀ {F : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))} {δ : ℝ},
      ContDiff ℝ ∞ F → IsEquivariant F → δ ≤ ε → (∀ q, ‖F q‖ ≤ δ * fieldSize (c q.1) m q.2) →
      ∃ V, ContDiff ℝ ∞ V ∧ IsEquivariant V ∧
        (∀ p, staticHessian κ m g V p + T p (V p) + F p + bracket κ (V p) (V p) = 0) ∧
          ∀ p, ‖V p‖ ≤ C * δ * √(fieldSize (c p.1) m p.2) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, h1⟩ := exists_le_static hκ
  obtain ⟨ε₂, C₂, hε₂, hC₂, h2⟩ := exists_norm_le_of_integrable hκ 0
  obtain ⟨q, hq⟩ := exists_bracket_eq κ
  obtain ⟨ε, hε, hεs₁, hεs₂, hεs₃⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧
      2 * C₂ * (ε + 4 * ‖q‖ * C₂ * ε) ≤ 1 :=
    ⟨min (min ε₁ ε₂) (2 * C₂ * (1 + 4 * ‖q‖ * C₂))⁻¹, by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), by
        have h3 := mul_le_mul_of_nonneg_left (min_le_right (min ε₁ ε₂)
          (2 * C₂ * (1 + 4 * ‖q‖ * C₂))⁻¹) (show 0 ≤ 2 * C₂ * (1 + 4 * ‖q‖ * C₂) by positivity)
        rw [mul_inv_cancel₀ (by positivity)] at h3
        linarith⟩
  refine ⟨ε, 2 * C₂, hε, by positivity, fun {m c g} hm hc hg hcm T hT hTt hTε {F δ} hF hFt hδ
    hFδ => ?_⟩
  choose G hG using fun c => exists_isPotential hκ hm c
  obtain rfl : g = fun t => G (c t) := funext fun t => (hG (c t)).eq hκ hm (hg t)
  have hs := isInvariantSystem (κ := κ) (m := m) (g := fun t => G (c t))
    ((contDiff_of_isPotential hκ hm hG).comp ((hc.comp contDiff_fst).prodMk contDiff_snd))
      fun t z => (hG (c t)).eq_of_norm_eq hκ hm (norm_neg z)
  have hD {V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
      (hV : ContDiff ℝ ∞ V) : staticHessian κ m (fun t => G (c t)) V =
        systemOperator staticBasis staticSymbol (fun p => staticMass κ m (G (c p.1)) p.2) V :=
    funext fun p => staticHessian_eq _ (hV.differentiable (by simp) p)
  have hw : Continuous fun p : ℝ × ℂ => fieldSize (c p.1) m p.2 :=
    continuous_fieldSize.comp ((hc.continuous.comp continuous_fst).prodMk continuous_snd)
  have hm' : 0 < ‖m‖ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 hm) _
  have hwm (p : ℝ × ℂ) : ‖m‖ ^ (2 / 3 : ℝ) ≤ fieldSize (c p.1) m p.2 :=
    le_add_of_nonneg_left (by positivity)
  have hw2 (p : ℝ × ℂ) : √(fieldSize (c p.1) m p.2) ^ 2 = fieldSize (c p.1) m p.2 :=
    Real.sq_sqrt (hm'.le.trans (hwm p))
  have hcε {ε' : ℝ} (h : ε ≤ ε') (t : ℝ) : |deriv c t| ≤ ε' * ‖m‖ :=
    (hcm t).trans (mul_le_mul_of_nonneg_right h (norm_nonneg m))
  have hδ0 : 0 ≤ δ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hFδ 0)) (hm'.trans_le (hwm 0))
  have h₀ (V) (hV : IsInvariantField (volume : Measure (ℝ × ℂ)) turn halfTurn V)
      (hVc : HasCompactSupport V) :
      ∫ p, ‖V p‖ ^ 2 ≤ C₁ / ‖m‖ ^ (2 / 3 : ℝ) * ∫ p, ‖systemOperator staticBasis staticSymbol
        (fun p => staticMass κ m (G (c p.1)) p.2) V p‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hm', ← integral_const_mul, ← hD hV.contDiff]
    refine (integral_mono ((integrable_norm_sq hV.contDiff.continuous hVc).const_mul _)
      ((hw.mul (hV.contDiff.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hVc.mono fun p hp hp' => hp (by simp [hp']))) fun p => ?_).trans
      (h1 hm hc (hcε hεs₁) hg V hV.contDiff hVc fun t z => hV.map_turn (t, z))
    exact mul_le_mul_of_nonneg_right (hwm p) (sq_nonneg _)
  have h₁ (V) (hV : IsInvariantField (volume : Measure (ℝ × ℂ)) turn halfTurn V) (B : ℝ)
      (hB : ∀ p, ‖systemOperator staticBasis staticSymbol
        (fun p => staticMass κ m (G (c p.1)) p.2) V p‖ ≤ B * √(fieldSize (c p.1) m p.2) ^ 2)
      (p : ℝ × ℂ) : ‖V p‖ ≤ C₂ * B * √(fieldSize (c p.1) m p.2) := by
    refine h2 hm hc hg (hcε hεs₂) V hV.contDiff (fun t z => hV.map_turn (t, z)) ?_ (fun _ => 0)
      (fun q a => ?_) p B fun q => ?_
    · refine hV.memLp.norm.integrable_sq.mono' (((continuous_const.add continuous_norm).rpow_const
        fun q => .inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg q)).ne').mul
          (hV.contDiff.continuous.norm.pow 2)).aestronglyMeasurable (.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (norm_nonneg q)) (by norm_num))
    · rw [zero_apply, norm_zero]
      positivity
    · rw [zero_apply, add_zero, pow_zero, mul_one, ← hw2, hD hV.contDiff]
      exact hB q
  have : (volume : Measure (ℝ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨V, hV, hVt, hVD, hVL⟩ := hs.exists_solution hT (fun p => hTt p.1 p.2) q
    (fun a b => by rw [hq, hq, bracket_halfTurn]) h₀ hw.sqrt (fun p => Real.sqrt_nonneg _) hC₂.le
    (fun V hV _ => h₁ V hV) hF (fun p => hFt p.1 p.2) hε.le hδ0 hTε
    (fun p => by rw [hw2]; exact hFδ p) (le_trans (by gcongr) hεs₃)
  refine ⟨V, hV, fun t z => hVt (t, z), fun p => ?_, hVL⟩
  rw [hD hV, ← hq, ← hVD p]
  abel

end SeibergWitten.ZeroLine
