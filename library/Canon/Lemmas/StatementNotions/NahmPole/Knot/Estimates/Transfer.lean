/-
Radial pieces of functions of degree -1 on three coordinates.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Dilation
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Graph

/-!
# Radial pieces

The integrals of a function of degree `-1` against radial profiles are proportional to each other.

## Main definitions

* `KapustinWitten.KnotEstimate.radialPiece`: the piece.

## Main results

* `KapustinWitten.KnotEstimate.lintegral_profile`: functions of degree `-1` against a profile.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F]

/-- The density of the mass on the half space. -/
def density (f : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) : ℝ≥0∞ :=
  upperThree.indicator (fun y => ENNReal.ofReal ((radius y)⁻¹ * ‖f y‖ ^ 2)) x

/-- It vanishes off the half space. -/
theorem density_eq_zero (f : (Fin 3 → ℝ) → F) : ∀ x ∉ upperThree, density f x = 0 :=
  fun _ hx => indicator_of_notMem hx _

/-- It is measurable for functions continuous on the half space. -/
theorem measurable_density {f : (Fin 3 → ℝ) → F} (hf : ContinuousOn f upperThree) :
    Measurable (density f) := by
  classical
  have hg : ContinuousOn (fun y => (radius y)⁻¹ * ‖f y‖ ^ 2) upperThree :=
    (continuousOn_of_forall_continuousAt fun x hx => continuousAt_inv_radius hx).mul
      (hf.norm.pow 2)
  refine (congrArg Measurable (funext fun x => ?_)).mp
    (hg.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const
      isOpen_upperThree.measurableSet).ennreal_ofReal
  by_cases hx : x ∈ upperThree <;> simp [density, hx]

variable [NormedSpace ℝ F]

/-- The piece of a function. -/
def radialPiece (χ : ℝ → ℝ) (f : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) : F := χ (radius x) • f x

/-- The density of a function of degree `-1` has degree `-3`. -/
theorem density_smul {f : (Fin 3 → ℝ) → F}
    (hf : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, f (c • x) = c⁻¹ • f x) {c : ℝ} (hc : 0 < c)
    {x : Fin 3 → ℝ} (hx : x ∈ upperThree) :
    density f (c • x) = ENNReal.ofReal (c ^ 3)⁻¹ * density f x := by
  have hcx : c • x ∈ upperThree := show 0 < (c • x) 2 from mul_pos hc hx
  simp only [density, indicator_of_mem hx, indicator_of_mem hcx,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hc.le 3)), radius_smul hc.le, hf c hc x hx,
    norm_smul, norm_inv, Real.norm_of_nonneg hc.le]
  congr 1
  field_simp

/-- The logarithmic length of a profile. -/
def profileLength (ψ : ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ s in Ioi (0 : ℝ), ψ s⁻¹ * ENNReal.ofReal s⁻¹

/-- A profile supported in a compact set of positive numbers and bounded has finite length. -/
theorem profileLength_ne_top {ψ : ℝ → ℝ≥0∞} {a b : ℝ} (ha : 0 < a) (M : ℝ)
    (hψ : ∀ s, ψ s ≤ (Icc a b).indicator (fun _ => ENNReal.ofReal M) s) :
    profileLength ψ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ s in Icc b⁻¹ a⁻¹, ENNReal.ofReal M * ENNReal.ofReal b)
    ?_ ?_
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (by simp [Real.volume_Icc])
  · rw [profileLength, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun s => ?_
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
      by_cases hm : s⁻¹ ∈ Icc a b
      · have hb : 0 < b := (inv_pos.2 hs).trans_le hm.2
        rw [indicator_of_mem (show s ∈ Icc b⁻¹ a⁻¹ from
          ⟨(inv_le_comm₀ hb hs).2 hm.2, (le_inv_comm₀ ha hs).1 hm.1⟩)]
        exact mul_le_mul' ((hψ _).trans_eq (indicator_of_mem hm _))
          (ENNReal.ofReal_le_ofReal hm.2)
      · have h0 : ψ s⁻¹ = 0 := nonpos_iff_eq_zero.1 ((hψ _).trans_eq (indicator_of_notMem hm _))
        simp [h0]
    · simp [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]

/-- A profile equal to one on `[2, 3]` has positive length. -/
theorem profileLength_ne_zero {ψ : ℝ → ℝ≥0∞} (hψ : ∀ s ∈ Icc (2 : ℝ) 3, 1 ≤ ψ s) :
    profileLength ψ ≠ 0 := by
  have h1 : ∫⁻ _ in Icc (1 / 3 : ℝ) (1 / 2), ENNReal.ofReal 2 ≤ profileLength ψ := by
    refine (setLIntegral_mono' measurableSet_Icc fun s hs => ?_).trans
      (lintegral_mono_set fun s hs => show (0 : ℝ) < s from lt_of_lt_of_le (by norm_num) hs.1)
    have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
    refine le_trans ?_ (le_mul_of_one_le_left' (hψ _
      ⟨(le_inv_comm₀ two_pos hs0).2 (by linarith [hs.2]),
        (inv_le_comm₀ hs0 three_pos).2 (by linarith [hs.1])⟩))
    exact ENNReal.ofReal_le_ofReal ((le_inv_comm₀ two_pos hs0).2 (by linarith [hs.2]))
  refine ne_of_gt (lt_of_lt_of_le ?_ h1)
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_pos (by simp) (by norm_num)

/-- The ratio of the integrals against a profile and against the annulus `2 ≤ R ≤ 3`. -/
def profileRatio (ψ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  profileLength ψ / ∫⁻ s in Ioi (0 : ℝ), (Icc (2 : ℝ) 3).indicator 1 s * ENNReal.ofReal s⁻¹

/-- The integral of the density over the annulus `2 ≤ R ≤ 3`. -/
def baseMass (f : (Fin 3 → ℝ) → F) : ℝ≥0∞ :=
  ∫⁻ x, (Icc (2 : ℝ) 3).indicator 1 (radius x) * density f x

omit [NormedSpace ℝ F] in
/-- The logarithmic length of the annulus is positive and finite. -/
theorem annulusLength_ne :
    (∫⁻ s in Ioi (0 : ℝ), (Icc (2 : ℝ) 3).indicator 1 s * ENNReal.ofReal s⁻¹) ≠ 0 ∧
      (∫⁻ s in Ioi (0 : ℝ), (Icc (2 : ℝ) 3).indicator 1 s * ENNReal.ofReal s⁻¹) ≠ ⊤ := by
  have e : ∫⁻ s in Ioi (0 : ℝ), (Icc (2 : ℝ) 3).indicator 1 s * ENNReal.ofReal s⁻¹ =
      ∫⁻ s in Icc (2 : ℝ) 3, ENNReal.ofReal s⁻¹ := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Icc (2 : ℝ) 3
    · simp [hs, show (0 : ℝ) < s by linarith [hs.1]]
    · by_cases h0 : 0 < s <;> simp [hs, h0]
  rw [e]
  constructor
  · refine ne_of_gt (lt_of_lt_of_le ?_ (setLIntegral_mono' measurableSet_Icc
      fun s hs => ENNReal.ofReal_le_ofReal ((inv_le_inv₀ three_pos (by linarith [hs.1])).2 hs.2)))
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_pos (by simp) (by norm_num)
  · refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Icc
      fun s hs => ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (by linarith [hs.1]) two_pos).2 hs.1))
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [Real.volume_Icc])

/-- **Functions of degree `-1` against a profile.** -/
theorem lintegral_profile {f : (Fin 3 → ℝ) → F} (hf : ContinuousOn f upperThree)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, f (c • x) = c⁻¹ • f x) {ψ : ℝ → ℝ≥0∞}
    (hψ : Measurable ψ) :
    ∫⁻ x, ψ (radius x) * density f x = profileRatio ψ * baseMass f := by
  have h := lintegral_homogeneous (measurable_density hf) (fun c hc x hx => density_smul hhom hc hx)
    (density_eq_zero f) hψ ((measurable_one.indicator measurableSet_Icc :
      Measurable ((Icc (2 : ℝ) 3).indicator (1 : ℝ → ℝ≥0∞))))
  rw [profileRatio, ← ENNReal.mul_div_right_comm,
    ENNReal.eq_div_iff annulusLength_ne.1 annulusLength_ne.2]
  exact h

end KapustinWitten.KnotEstimate

end
