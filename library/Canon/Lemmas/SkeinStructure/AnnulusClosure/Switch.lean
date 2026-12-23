/-
Changing a crossing of a closed braid in the framed skein of the annulus.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Skein.LensSpace.Shell
import Canon.Lemmas.SkeinStructure.AnnulusClosure.ScaledWindow
import Canon.Lemmas.SkeinStructure.CrossingWindow.Triple
import Canon.Lemmas.SkeinStructure.TurnSpeed
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The skein relation at a letter of a closed braid

The bands of the loops with a narrow crossing or smoothing, in logarithmic radii, follow the
pictures of a crossing window in an affine chart of the cylinder, and agree outside it up to the
exchange of the two slots.  So the closed braids satisfy the skein relation at every letter.

## Main results

* `SkeinStructure.AnnulusClosure.closure_switch`: the skein relation at a letter.
-/

noncomputable section

namespace SkeinStructure.AnnulusClosure

open Set Filter Topology Braid Braid.ClosedBraid Skein Homfly AnnulusLoop
open SkeinStructure.CrossingWindow (radius point crossingPoint smoothingPoint window core windowSet
  IsWindowed strandSign)
open scoped Manifold ContDiff

variable {n m : ℕ}

/-! ### Parameters of the bands of a loop -/

section Bands

variable {σ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- A band of a loop at a parameter of a given angle and turn. -/
theorem band_of_angle_eq (h : IsConfLoop σ r z) (ε : ℝ) (k : Fin n) {t θ : ℝ} {q : ℤ}
    (ht : LoopBands.angle σ k t = θ + q * (2 * Real.pi)) (s : ℝ) :
    LoopBands.band σ r z ε k (t, s) =
      ((Circle.exp θ, -r ((σ ^ q) k) θ + ε * s), z ((σ ^ q) k) θ) := by
  obtain ⟨hr, hz⟩ := LoopBands.add_turns h k θ q
  simp only [LoopBands.band, ht, hr, hz]
  exact Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨q, rfl⟩) rfl) rfl

/-- The parameter at which a band is at an angle after a number of turns. -/
def paramAt (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : ℝ) : ℝ :=
  x / (2 * Real.pi * Function.minimalPeriod σ k)

/-- The angle at the parameter of an angle. -/
theorem angle_paramAt (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : ℝ) :
    LoopBands.angle σ k (paramAt σ k x) = x := by
  rw [LoopBands.angle, paramAt, mul_div_cancel₀ _ (two_pi_mul_minimalPeriod_pos σ k).ne']

/-- The angle determines the parameter. -/
theorem angle_injective (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    Function.Injective (LoopBands.angle σ k) := fun _ _ h =>
  mul_left_cancel₀ (two_pi_mul_minimalPeriod_pos σ k).ne' h

/-- The angle is linear in the parameter. -/
theorem angle_add_mul (σ : Equiv.Perm (Fin n)) (k : Fin n) (x y θ : ℝ) :
    LoopBands.angle σ k (x + y * θ) = LoopBands.angle σ k x + LoopBands.angle σ k y * θ := by
  unfold LoopBands.angle
  ring

variable {f : Fin m → Fin n}

/-- Two windows of angles around `π / 2`, in given slots, are windows of parameters of the
bands. -/
theorem exists_windows (hf : LoopBands.IsBase σ f) (sl : Fin 2 → Fin n) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (idx : Fin 2 → Fin m) (pos speed : Fin 2 → ℝ), (∀ w, 0 < speed w) ∧
      (∀ w θ, ∃ q : ℤ, LoopBands.angle σ (f (idx w)) (pos w + speed w * θ) =
          Real.pi / 2 + κ * θ + q * (2 * Real.pi) ∧ (σ ^ q) (f (idx w)) = sl w) ∧
      ∀ k t, t ∈ windowSet idx pos speed k ↔ ∃ (w : Fin 2) (θ : ℝ) (q : ℤ),
        |θ - Real.pi / 2| < κ * radius ∧ LoopBands.angle σ (f k) t = θ + q * (2 * Real.pi) ∧
          (σ ^ q) (f k) = sl w := by
  choose idx hidx using fun w => (hf (sl w)).exists
  choose q hq using hidx
  refine ⟨idx, fun w => paramAt σ (f (idx w)) (Real.pi / 2 + q w * (2 * Real.pi)),
    fun w => paramAt σ (f (idx w)) κ, fun w => div_pos hκ (two_pi_mul_minimalPeriod_pos _ _), ?_, ?_⟩
  · refine fun w θ => ⟨q w, ?_, hq w⟩
    rw [angle_add_mul, angle_paramAt, angle_paramAt]
    ring
  intro k t
  have hang : ∀ w θ (l : ℤ), LoopBands.angle σ (f (idx w))
      (paramAt σ (f (idx w)) (Real.pi / 2 + q w * (2 * Real.pi)) + paramAt σ (f (idx w)) κ * θ + l)
          =
        Real.pi / 2 + κ * θ +
          ((q w + Function.minimalPeriod σ (f (idx w)) * l : ℤ) : ℝ) * (2 * Real.pi) := by
    intro w θ l
    rw [← mul_one ((l : ℤ) : ℝ), mul_comm ((l : ℤ) : ℝ) 1, angle_add_mul, angle_add_mul,
      angle_paramAt, angle_paramAt, LoopBands.angle]
    push_cast
    ring
  have hpow : ∀ (k : Fin n) (a l : ℤ),
      (σ ^ (a + (Function.minimalPeriod σ k : ℤ) * l)) k = (σ ^ a) k := fun k a l => by
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_mul,
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (LoopBands.pow_period σ k)]
  constructor
  · rintro ⟨⟨w, l, θ⟩, hi, hθ, ht⟩
    simp only at hi hθ ht
    subst hi ht
    refine ⟨w, Real.pi / 2 + κ * θ, _, ?_, hang w θ l, by rw [hpow, hq]⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hκ]
    exact mul_lt_mul_of_pos_left hθ hκ
  · rintro ⟨w, θ, p, hθ, ht, hp⟩
    obtain rfl : idx w = k := (hf (sl w)).unique ⟨q w, hq w⟩ ⟨p, hp⟩
    obtain ⟨l, hl⟩ : (Function.minimalPeriod σ (f (idx w)) : ℤ) ∣ p - q w := by
      refine (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := f (idx w))).1 ?_
      show (σ ^ (p - q w)) (f (idx w)) = f (idx w)
      refine (σ ^ (q w)).injective ?_
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, hp, hq]
    refine ⟨(w, l, (θ - Real.pi / 2) / κ), rfl, ?_, angle_injective σ (f (idx w)) ?_⟩
    · rw [abs_div, abs_of_pos hκ, div_lt_iff₀ hκ, mul_comm radius]
      exact hθ
    · simp only
      rw [hang, ← hl, add_sub_cancel, ht, mul_div_cancel₀ _ hκ.ne']
      ring

/-- A band runs along the band of another loop near a parameter where the loops agree. -/
theorem exists_run {σ' : Equiv.Perm (Fin n)} {r' z' : Fin n → ℝ → ℝ} {m' : ℕ}
    {g : Fin m' → Fin n} (h : IsConfLoop σ r z) (h' : IsConfLoop σ' r' z')
    (hg : LoopBands.IsBase σ' g) (ε : ℝ) (k : Fin m) {t θ : ℝ} {q : ℤ}
    (ht : LoopBands.angle σ (f k) t = θ + q * (2 * Real.pi)) {a a' : Fin n}
    (hk : (σ ^ q) (f k) = a) (he : ∀ᶠ φ in 𝓝 θ, r a φ = r' a' φ ∧ z a φ = z' a' φ) :
    ∃ (i : Fin m') (c v : ℝ) (q' : ℤ), 0 < v ∧
      LoopBands.angle σ' (g i) (c + v * t) = θ + q' * (2 * Real.pi) ∧ (σ' ^ q') (g i) = a' ∧
      ∀ᶠ u in 𝓝 t, ∀ s, |s| ≤ 1 →
        LoopBands.band σ r z ε (f k) (u, s) = LoopBands.band σ' r' z' ε (g i) (c + v * u, s) := by
  obtain ⟨i, q', hq'⟩ := (hg a').exists
  set d : ℝ := 2 * Real.pi * Function.minimalPeriod σ (f k)
  have hd : 0 < d := two_pi_mul_minimalPeriod_pos σ (f k)
  refine ⟨i, paramAt σ' (g i) ((q' - q) * (2 * Real.pi)), paramAt σ' (g i) d, q',
    div_pos hd (two_pi_mul_minimalPeriod_pos _ _), ?_, hq', ?_⟩
  · rw [angle_add_mul, angle_paramAt, angle_paramAt, show d * t = θ + q * (2 * Real.pi) from ht]
    ring
  have hc : Tendsto (fun u => LoopBands.angle σ (f k) u - q * (2 * Real.pi)) (𝓝 t) (𝓝 θ) := by
    have hc : Continuous fun u => LoopBands.angle σ (f k) u - q * (2 * Real.pi) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have := hc.tendsto t
    rwa [ht, add_sub_cancel_right] at this
  filter_upwards [hc.eventually he] with u hu s _
  have hu' : LoopBands.angle σ' (g i)
      (paramAt σ' (g i) ((q' - q) * (2 * Real.pi)) + paramAt σ' (g i) d * u) =
        (LoopBands.angle σ (f k) u - q * (2 * Real.pi)) + q' * (2 * Real.pi) := by
    rw [angle_add_mul, angle_paramAt, angle_paramAt, show LoopBands.angle σ (f k) u = d * u from
        rfl]
    ring
  rw [band_of_angle_eq h ε (f k) (q := q) (sub_add_cancel _ _).symm,
    band_of_angle_eq h' ε (g i) hu', hk, hq', hu.1, hu.2]

end Bands

/-! ### The chart -/

/-- The angle of a unit of the chart. -/
def angleScale (n : ℕ) : ℝ :=
  Real.pi / 40 * scale n

/-- The chart about the middle of the window, between the slots `i` and `i + 1`. -/
def chart (i : Fin (n - 1)) (p : EuclideanSpace ℝ (Fin 3)) : (Circle × ℝ) × ℝ :=
  Lens.solidCover (angleScale n) (!₂[Real.pi / 2 / angleScale n, -winCentre i, 0] +
    !₂[p 1, -(winSlope i * scale n) * p 0, p 2])

/-- The angle of a unit is positive. -/
theorem angleScale_pos (n : ℕ) : 0 < angleScale n :=
  mul_pos (by positivity) (scale_pos n)

/-- A window spans less than a half turn. -/
theorem angleScale_mul_le (n : ℕ) : angleScale n * (radius + 2) ≤ Real.pi / 40 := by
  rw [angleScale, mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (scale_mul_le n)

/-- The chart in coordinates. -/
theorem chart_point (i : Fin (n - 1)) (x θ h : ℝ) :
    chart i (point x θ h) = ((Circle.exp (Real.pi / 2 + angleScale n * θ),
      -(winCentre i + winSlope i * scale n * x)), h) := by
  have := (angleScale_pos n).ne'
  simp [chart, point, Lens.solidCover_apply, mul_add, mul_div_cancel₀ _ this]
  ring_nf

/-- The chart is smooth. -/
theorem contMDiff_chart (i : Fin (n - 1)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (chart i) :=
  (Lens.contMDiff_solidCover _).comp (ContDiff.contMDiff (by
    rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp <;> fun_prop))

/-- The chart preserves orientation. -/
theorem preserves_chart (i : Fin (n - 1)) :
    (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation annulusOrientation)
      (chart i) := by
  have hl : 0 < winSlope i * scale n := mul_pos (winSlope_pos i) (scale_pos n)
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p 1, -(winSlope i * scale n) * p 0, p 2]
      map_add' := fun p q => by
        ext k
        fin_cases k <;> simp [mul_add]
      map_smul' := fun a p => by
        ext k
        fin_cases k <;> simp [mul_left_comm] }
  have hdet : LinearMap.det L = winSlope i * scale n := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, L]
  have hA : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      fun p => L p :=
    Manifold.Orientation.euclidean_preserves_of_det_pos
      (LinearMap.equivOfDetNeZero L (hdet.trans_ne hl.ne')).toContinuousLinearEquiv
      (by simpa [LinearMap.equivOfDetNeZero] using hdet ▸ hl)
  intro p
  refine ((Lens.preserves_solidCover (angleScale_pos n)) _).comp
    ((Manifold.Orientation.euclidean_preserves_add_left _ _).comp (hA p) ?_ ?_)
    ((Lens.contMDiff_solidCover _).mdifferentiableAt (by simp)) ?_
  · exact ((contDiff_const.add contDiff_id).contMDiff (n := ∞)).mdifferentiableAt (by simp)
  · exact L.toContinuousLinearMap.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  · exact ((contDiff_const.add L.toContinuousLinearMap.contDiff).contMDiff
      (n := ∞)).mdifferentiableAt (by simp)

/-- The chart is injective on the window. -/
theorem injOn_chart (i : Fin (n - 1)) : InjOn (chart i) window := by
  intro p hp q hq h
  have hl : 0 < winSlope i * scale n := mul_pos (winSlope_pos i) (scale_pos n)
  have hκ := angleScale_pos n
  simp only [chart, Lens.solidCover_apply, Prod.mk.injEq, Circle.exp_eq_exp] at h
  simp at h
  obtain ⟨⟨⟨l, hl'⟩, h0⟩, h2⟩ := h
  have hb : |angleScale n * (p 1 - q 1)| < 2 * Real.pi := by
    have hp1 := abs_le.1 hp.2.1
    have hq1 := abs_le.1 hq.2.1
    rw [abs_mul, abs_of_pos hκ]
    calc angleScale n * |p 1 - q 1| ≤ angleScale n * (2 * (radius + 2)) :=
          mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hκ.le
      _ < 2 * Real.pi := by nlinarith [angleScale_mul_le n, Real.pi_pos]
  have hl0 : l = 0 := by
    refine Int.abs_lt_one_iff.1 ?_
    have e : angleScale n * (p 1 - q 1) = l * (2 * Real.pi) := by linarith
    rw [e, abs_mul, abs_of_pos Real.two_pi_pos] at hb
    exact_mod_cast (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hb
  rw [hl0, Int.cast_zero, zero_mul, add_zero] at hl'
  have h1 : p 1 = q 1 := mul_left_cancel₀ hκ.ne' (by linarith)
  have h0' : p 0 = q 0 := h0.resolve_right (by simp [(winSlope_pos i).ne', (scale_pos n).ne'])
  ext k
  fin_cases k
  · exact h0'
  · exact h1
  · exact h2

/-! ### Outside the windows -/

variable (i : Fin (n - 1)) (v : List (Fin (n - 1) × Bool))

/-- The angle `θ` is the representative about the window, and outside it unless the slot `a` is
neither `i` nor `i + 1`. -/
def IsClear (i : Fin (n - 1)) (θ : ℝ) (a : Fin n) : Prop :=
  θ ∈ Ioc (Real.pi / 2 - angleScale n * radius) (Real.pi / 2 - angleScale n * radius + 2 * Real.pi)
      ∧
    (Real.pi / 2 + angleScale n * radius ≤ θ ∨ ((a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1))

/-- The exchange of the slots does not change where a parameter is clear. -/
theorem IsClear.swap {θ : ℝ} {a : Fin n} (h : IsClear i θ a) :
    IsClear i θ (BraidGroup.adjSwap n i a) := by
  refine ⟨h.1, h.2.imp_right fun ⟨h₀, h₁⟩ => ?_⟩
  rw [adjSwap_val_other i h₀ h₁]
  exact ⟨h₀, h₁⟩

/-- The coordinate along the window at an angle of the chart. -/
theorem winTime_chart (u : ℝ) : winTime (Real.pi / 2 + angleScale n * u) = scale n * u := by
  rw [winTime, angleScale]
  field_simp
  ring

/-- Where the windows rest, the smoothing and a crossing have the same places in the slots, up to
the exchange after the crossing. -/
theorem slotPos_smooth_eq {u : ℝ} (b : Bool) (a : Fin n) :
    ((a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1 ∨ 3 / 2 * scale n ≤ u →
      slotPos i (smoothLeft (scale n)) (smoothRight (scale n)) a u =
        slotPos i (crossLeft (scale n) b) (crossRight (scale n) b) (BraidGroup.adjSwap n i a) u) ∧
    (u ≤ -(3 / 2 * scale n) → slotPos i (smoothLeft (scale n)) (smoothRight (scale n)) a u =
      slotPos i (crossLeft (scale n) b) (crossRight (scale n) b) a u) := by
  have hμ := scale_pos n
  constructor
  · intro hu
    by_cases ha : (a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1
    · have := adjSwap_val_other i ha.1 ha.2
      rw [slotPos_other i _ _ ha.1 ha.2, slotPos_other i _ _ (by omega) (by omega), this]
    replace hu := hu.resolve_left ha
    have hu0 : |u| = u := abs_of_nonneg (by linarith)
    have h0 := hill_div_eq_zero hμ (u := u) (by rw [hu0]; linarith)
    have h1 := mul_smoothAbs_div hμ (u := u) (by rwa [hu0])
    by_cases h₀ : (a : ℕ) = i
    · rw [slotPos_left i _ _ h₀, slotPos_right i _ _ (adjSwap_val_left i h₀)]
      simp [smoothLeft, crossRight, h1, h0, hu0]
    · have h₁ : (a : ℕ) = i + 1 := by omega
      rw [slotPos_right i _ _ h₁, slotPos_left i _ _ (adjSwap_val_right i h₁)]
      simp [smoothRight, crossLeft, h1, h0, hu0]
  · intro hu
    have hu0 : |u| = -u := abs_of_nonpos (by linarith)
    have h0 := hill_div_eq_zero hμ (u := u) (by rw [hu0]; linarith)
    have h1 := mul_smoothAbs_div hμ (u := u) (by rw [hu0]; linarith)
    by_cases h₀ : (a : ℕ) = i
    · rw [slotPos_left i _ _ h₀, slotPos_left i _ _ h₀]
      simp [smoothLeft, crossLeft, h1, h0, hu0, hold_neg]
    by_cases h₁ : (a : ℕ) = i + 1
    · rw [slotPos_right i _ _ h₁, slotPos_right i _ _ h₁]
      simp [smoothRight, crossRight, h1, h0, hu0, hold_neg]
    rw [slotPos_other i _ _ h₀ h₁, slotPos_other i _ _ h₀ h₁]

/-- **Outside the window the smoothing agrees with a crossing**, up to the exchange of the
slots. -/
theorem eventually_eq_of_isClear {θ : ℝ} {a : Fin n} (h : IsClear i θ a) (b : Bool) :
    ∀ᶠ φ in 𝓝 θ, logR i v (smoothLeft (scale n)) (smoothRight (scale n)) false a φ =
        logR i v (crossLeft (scale n) b) (crossRight (scale n) b) true (BraidGroup.adjSwap n i a) φ
            ∧
      winZ i v (smoothLeft (scale n)) (smoothRight (scale n)) false a φ =
        winZ i v (crossLeft (scale n) b) (crossRight (scale n) b) true
          (BraidGroup.adjSwap n i a) φ := by
  have hμ := scale_pos n
  have hπ := Real.pi_pos
  have hR := CrossingWindow.six_le_radius
  have hκ := angleScale_mul_le n
  have hκ0 := angleScale_pos n
  have hz := isWindow_smoothScaled hμ (scale_le_one n)
  have hb := isWindow_crossScaled hμ (scale_le_one n) b
  set δ : ℝ := angleScale n * (3 / 2) with hδ
  have key : ∀ φ, φ ∈ Ioo (Real.pi / 2 + δ) (5 * Real.pi / 2 - δ) ∨
      φ ∈ Ioo 0 Real.pi ∧ (a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1 →
      winR i v (smoothLeft (scale n)) (smoothRight (scale n)) false a φ =
        winR i v (crossLeft (scale n) b) (crossRight (scale n) b) true
          (BraidGroup.adjSwap n i a) φ ∧
      winZ i v (smoothLeft (scale n)) (smoothRight (scale n)) false a φ =
        winZ i v (crossLeft (scale n) b) (crossRight (scale n) b) true
          (BraidGroup.adjSwap n i a) φ := by
    intro φ hφ
    have htime : ∀ x, Real.pi / 2 + δ ≤ x → 3 / 2 * scale n ≤ winTime x := fun x hx => by
      have := winTime_le_winTime hx
      rw [hδ, winTime_chart] at this
      linarith
    by_cases hle : φ ≤ Real.pi
    · have hφ' : φ ∈ Icc (0 : ℝ) Real.pi := ⟨by
        rcases hφ with hφ | hφ
        · linarith [hφ.1, show 0 ≤ δ by positivity]
        · exact hφ.1.1.le, hle⟩
      have e := (slotPos_smooth_eq i (u := winTime φ) b a).1
        (hφ.elim (fun h => Or.inr (htime φ h.1.le)) fun h => Or.inl h.2)
      rw [(win_of_mem_Icc hz a hφ').1, (win_of_mem_Icc hz a hφ').2,
        (win_of_mem_Icc hb _ hφ').1, (win_of_mem_Icc hb _ hφ').2, e]
      exact ⟨rfl, rfl⟩
    obtain ⟨hφ₁, hφ₂⟩ : φ ∈ Ioo (Real.pi / 2 + δ) (5 * Real.pi / 2 - δ) :=
      hφ.resolve_right fun h => hle h.1.2.le
    by_cases hle₂ : φ ≤ 2 * Real.pi
    · have hφ' : φ ∈ Icc Real.pi (2 * Real.pi) := ⟨(not_le.1 hle).le, hle₂⟩
      rw [(win_of_mem_Icc' hz a hφ').1, (win_of_mem_Icc' hz a hφ').2,
        (win_of_mem_Icc' hb _ hφ').1, (win_of_mem_Icc' hb _ hφ').2]
      simp [endPerm, adjSwap_adjSwap]
    · have hφ' : φ - 2 * Real.pi ∈ Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [not_le.1 hle₂], by linarith [show 0 ≤ δ by positivity]⟩
      have hu : winTime (φ - 2 * Real.pi) ≤ -(3 / 2 * scale n) := by
        have := winTime_le_winTime (show φ - 2 * Real.pi ≤
          Real.pi / 2 + angleScale n * -(3 / 2) by linarith)
        rw [winTime_chart] at this
        linarith
      have hcz := isConfLoop_win (i := i) (v := v) hz
      have hcb := isConfLoop_win (i := i) (v := v) hb
      have hs : (strandPerm v * endPerm i true) (BraidGroup.adjSwap n i a) =
          (strandPerm v * endPerm i false) a := by
        simp [endPerm, adjSwap_adjSwap]
      have e : φ = φ - 2 * Real.pi + 2 * Real.pi := (sub_add_cancel _ _).symm
      rw [e, hcz.shift_r, hcz.shift_z, hcb.shift_r, hcb.shift_z, hs,
        (win_of_mem_Icc hz _ hφ').1, (win_of_mem_Icc hz _ hφ').2,
        (win_of_mem_Icc hb _ hφ').1, (win_of_mem_Icc hb _ hφ').2,
        (slotPos_smooth_eq i b _).2 hu]
      exact ⟨rfl, rfl⟩
  have hδR : δ < angleScale n * radius := mul_lt_mul_of_pos_left (by linarith) hκ0
  suffices ∀ᶠ φ in 𝓝 θ, φ ∈ Ioo (Real.pi / 2 + δ) (5 * Real.pi / 2 - δ) ∨
      φ ∈ Ioo 0 Real.pi ∧ (a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1 from
    this.mono fun φ hφ => ⟨by simp only [logR, (key φ hφ).1], (key φ hφ).2⟩
  by_cases hfar : Real.pi / 2 + angleScale n * radius ≤ θ
  · exact Filter.Eventually.mono (Ioo_mem_nhds (a := Real.pi / 2 + δ) (b := 5 * Real.pi / 2 - δ)
      (by linarith) (by linarith [h.1.2])) fun φ hφ => Or.inl hφ
  · exact Filter.Eventually.mono (Ioo_mem_nhds (a := (0 : ℝ)) (b := Real.pi)
      (by nlinarith [h.1.1]) (by nlinarith [not_le.1 hfar]))
      fun φ hφ => Or.inr ⟨hφ, h.2.resolve_left hfar⟩

variable {σ : Equiv.Perm (Fin n)} {f : Fin m → Fin n} {idx : Fin 2 → Fin m} {pos speed : Fin 2 → ℝ}
  {sl : Fin 2 → Fin n}

/-- Outside the windows a parameter has a clear angle and slot. -/
theorem exists_isClear_of_notMem
    (hmem : ∀ k t, t ∈ windowSet idx pos speed k ↔ ∃ (w : Fin 2) (θ : ℝ) (q : ℤ),
      |θ - Real.pi / 2| < angleScale n * radius ∧
        LoopBands.angle σ (f k) t = θ + q * (2 * Real.pi) ∧ (σ ^ q) (f k) = sl w)
    (hsl : ∀ a : Fin n, (a : ℕ) = i ∨ (a : ℕ) = i + 1 → ∃ w, a = sl w) {k : Fin m} {t : ℝ}
    (ht : t ∉ windowSet idx pos speed k) :
    ∃ (θ : ℝ) (q : ℤ), LoopBands.angle σ (f k) t = θ + q * (2 * Real.pi) ∧
      IsClear i θ ((σ ^ q) (f k)) := by
  obtain ⟨q, hq, -⟩ := existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos (LoopBands.angle σ (f k) t)
    (Real.pi / 2 - angleScale n * radius)
  simp only [zsmul_eq_mul] at hq
  refine ⟨_, q, (sub_add_cancel _ _).symm, hq, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨w, hw⟩ := hsl ((σ ^ q) (f k)) (by tauto)
  refine ht ((hmem k t).2 ⟨w, _, q, ?_, (sub_add_cancel _ _).symm, hw⟩)
  rw [abs_lt]
  constructor <;> linarith [hq.1, hc.1]

/-- A clear angle and slot are outside the windows. -/
theorem notMem_of_isClear
    (hmem : ∀ k t, t ∈ windowSet idx pos speed k ↔ ∃ (w : Fin 2) (θ : ℝ) (q : ℤ),
      |θ - Real.pi / 2| < angleScale n * radius ∧
        LoopBands.angle σ (f k) t = θ + q * (2 * Real.pi) ∧ (σ ^ q) (f k) = sl w)
    (hsl : ∀ w, (sl w : ℕ) = i ∨ (sl w : ℕ) = i + 1) {k : Fin m} {t θ : ℝ} {q : ℤ}
    (ht : LoopBands.angle σ (f k) t = θ + q * (2 * Real.pi))
    (hc : IsClear i θ ((σ ^ q) (f k))) : t ∉ windowSet idx pos speed k := by
  rw [hmem]
  rintro ⟨w, θ', q', hθ', ht', hs⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hθ'
  have hκ := angleScale_mul_le n
  have hπ := Real.pi_pos
  have hκ0 := angleScale_pos n
  obtain rfl : q = q' := by
    have he : (q' : ℝ) * (2 * Real.pi) - q * (2 * Real.pi) = θ - θ' := by linarith
    have : |((q' - q : ℤ) : ℝ)| < 1 := by
      rw [← mul_lt_mul_iff_left₀ Real.two_pi_pos, one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul,
        Int.cast_sub, sub_mul, abs_of_pos Real.two_pi_pos, he, abs_lt]
      constructor <;> nlinarith [hc.1.1, hc.1.2]
    have := Int.abs_lt_one_iff.1 (by exact_mod_cast this : |q' - q| < 1)
    omega
  obtain rfl : θ = θ' := by linarith
  rcases hc.2 with h | ⟨h₀, h₁⟩
  · linarith
  · rw [hs] at h₀ h₁
    rcases hsl w with e | e
    · exact h₀ e
    · exact h₁ e

/-- A band of a crossing at a clear parameter is outside the core of the chart. -/
theorem notMem_core_of_isClear {b : Bool} {k : Fin n} {t θ : ℝ} {q : ℤ}
    (ht : LoopBands.angle (strandPerm v * endPerm i true) k t = θ + q * (2 * Real.pi))
    (hc : IsClear i θ (((strandPerm v * endPerm i true) ^ q) k)) {s : ℝ} (hs : |s| ≤ 1) :
    LoopBands.band (strandPerm v * endPerm i true) (logR i v (crossLeft (scale n) b)
      (crossRight (scale n) b) true) (winZ i v (crossLeft (scale n) b) (crossRight (scale n) b)
          true)
        (winSlope i * scale n / 2) k (t, s) ∉ chart i '' core := by
  have hμ := scale_pos n
  have hρ := winSlope_pos i
  have hb := isWindow_crossScaled hμ (scale_le_one n) b
  rw [band_of_angle_eq (isConfLoop_logR hb) _ k ht s]
  generalize ((strandPerm v * endPerm i true) ^ q) k = a at hc ⊢
  rintro ⟨p, ⟨hp0, hp1, -⟩, hp⟩
  have hpt : p = point (p 0) (p 1) (p 2) := by
    ext l
    fin_cases l <;> rfl
  rw [hpt, chart_point] at hp
  simp only [Prod.mk.injEq, Circle.exp_eq_exp] at hp
  obtain ⟨⟨⟨l, hl⟩, hr⟩, -⟩ := hp
  have hπ := Real.pi_pos
  have hκ := angleScale_mul_le n
  have hκ0 := angleScale_pos n
  have h6 : |angleScale n * p 1| < angleScale n * radius := by
    rw [abs_mul, abs_of_pos hκ0]
    exact mul_lt_mul_of_pos_left (hp1.trans_lt CrossingWindow.six_lt_radius) hκ0
  rw [abs_lt] at h6
  obtain rfl : l = 0 := by
    have : |(l : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hc.1.1, hc.1.2]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [Int.cast_zero, zero_mul, add_zero] at hl
  obtain ⟨h₀, h₁⟩ := hc.2.resolve_left (by linarith)
  have hθ : θ ∈ Icc (0 : ℝ) Real.pi := by
    constructor <;> nlinarith [CrossingWindow.six_le_radius]
  rw [logR, (win_of_mem_Icc hb a hθ).1, slotPos_other i _ _ h₀ h₁] at hr
  set w := scale n * (p 0 + s / 2) with hw
  have hs' := abs_le.1 hs
  have hp0' := abs_le.1 hp0
  have hw' : |w| ≤ 10 := by
    rw [hw, abs_mul, abs_of_pos hμ]
    nlinarith [scale_le_one n, abs_le.2 (show -(7 : ℝ) ≤ p 0 + s / 2 ∧ p 0 + s / 2 ≤ 7 from
      ⟨by linarith, by linarith⟩), abs_nonneg (p 0 + s / 2)]
  have hlog : Real.log ((n : ℝ) - a) = Real.log (winRadius i w) := by
    have h := one_add_log_winRadius i w
    have e : winSlope i * w = winSlope i * scale n * p 0 + winSlope i * scale n / 2 * s := by
      rw [hw]
      ring
    linarith
  have hpos : (0 : ℝ) < (n : ℝ) - a := by simp
  have := Real.log_injOn_pos hpos (winRadius_pos i w) hlog
  have hm := winRadius_mem i hw'
  rcases other_radius (i := i) a h₀ h₁ with h | h <;> linarith

/-! ### The windows -/

/-- The bands of a crossing follow the picture of the crossing in the windows. -/
theorem isWindowed_cross {b : Bool} {f : Fin m → Fin n}
    (hidx : ∀ w θ, ∃ q : ℤ, LoopBands.angle (strandPerm v * endPerm i true) (f (idx w))
      (pos w + speed w * θ) = Real.pi / 2 + angleScale n * θ + q * (2 * Real.pi) ∧
      ((strandPerm v * endPerm i true) ^ q) (f (idx w)) = sl w)
    (hspeed : ∀ w, 0 < speed w) (h0 : (sl 0 : ℕ) = i + 1) (h1 : (sl 1 : ℕ) = i) :
    IsWindowed (chart i) (crossingPoint (crossSign b) (-1))
      (fun c => LoopBands.band (strandPerm v * endPerm i true) (logR i v (crossLeft (scale n) b)
        (crossRight (scale n) b) true)
        (winZ i v (crossLeft (scale n) b) (crossRight (scale n) b) true)
        (winSlope i * scale n / 2) (f c)) idx pos speed := by
  refine ⟨hspeed, fun w θ s hθ => ?_⟩
  have hμ := scale_pos n
  have hb := isWindow_crossScaled hμ (scale_le_one n) b
  obtain ⟨q, hq, hs⟩ := hidx w θ
  rw [band_of_angle_eq (isConfLoop_logR hb) _ _ hq s, hs, crossingPoint, chart_point]
  have hθ' := abs_le.1 hθ
  have hmul := scale_mul_le n
  have hu : |scale n * θ| ≤ 7 := by
    rw [abs_mul, abs_of_pos hμ]
    nlinarith [abs_nonneg θ]
  have hI : Real.pi / 2 + angleScale n * θ ∈ Icc (0 : ℝ) Real.pi := by
    have := angleScale_mul_le n
    have := angleScale_pos n
    have := Real.pi_pos
    constructor <;> nlinarith
  rw [logR, (win_of_mem_Icc hb _ hI).1, (win_of_mem_Icc hb _ hI).2, winTime_chart]
  rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
  · rw [slotPos_right i _ _ h0]
    simp [crossRight, strandSign, one_add_log_winRadius, hold_of_abs_le hu,
      mul_div_cancel_left₀ _ hμ.ne']
    ring
  · rw [slotPos_left i _ _ h1]
    simp [crossLeft, strandSign, one_add_log_winRadius, hold_of_abs_le hu,
      mul_div_cancel_left₀ _ hμ.ne']
    ring

/-- The bands of the smoothing follow its picture in the windows. -/
theorem isWindowed_smooth {f : Fin m → Fin n}
    (hidx : ∀ w θ, ∃ q : ℤ, LoopBands.angle (strandPerm v * endPerm i false) (f (idx w))
      (pos w + speed w * θ) = Real.pi / 2 + angleScale n * θ + q * (2 * Real.pi) ∧
      ((strandPerm v * endPerm i false) ^ q) (f (idx w)) = sl w)
    (hspeed : ∀ w, 0 < speed w) (h0 : (sl 0 : ℕ) = i) (h1 : (sl 1 : ℕ) = i + 1) :
    IsWindowed (chart i) (smoothingPoint (-1))
      (fun c => LoopBands.band (strandPerm v * endPerm i false) (logR i v (smoothLeft (scale n))
        (smoothRight (scale n)) false)
        (winZ i v (smoothLeft (scale n)) (smoothRight (scale n)) false)
        (winSlope i * scale n / 2) (f c)) idx pos speed := by
  refine ⟨hspeed, fun w θ s hθ => ?_⟩
  have hμ := scale_pos n
  have hz := isWindow_smoothScaled hμ (scale_le_one n)
  obtain ⟨q, hq, hs⟩ := hidx w θ
  rw [band_of_angle_eq (isConfLoop_logR hz) _ _ hq s, hs, smoothingPoint, chart_point]
  have hθ' := abs_le.1 hθ
  have hmul := scale_mul_le n
  have hu : |scale n * smoothAbs θ| ≤ 7 := by
    rw [abs_mul, abs_of_pos hμ, abs_of_pos (smoothAbs_pos θ)]
    nlinarith [smoothAbs_le θ]
  have hI : Real.pi / 2 + angleScale n * θ ∈ Icc (0 : ℝ) Real.pi := by
    have := angleScale_mul_le n
    have := angleScale_pos n
    have := Real.pi_pos
    constructor <;> nlinarith
  rw [logR, (win_of_mem_Icc hz _ hI).1, (win_of_mem_Icc hz _ hI).2, winTime_chart]
  rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
  · rw [slotPos_left i _ _ h0]
    simp [smoothLeft, strandSign, one_add_log_winRadius, hold_of_abs_le hu,
      mul_div_cancel_left₀ _ hμ.ne']
    ring
  · rw [slotPos_right i _ _ h1]
    simp [smoothRight, strandSign, one_add_log_winRadius, hold_of_abs_le hu,
      mul_div_cancel_left₀ _ hμ.ne']
    ring

/-! ### The relation -/

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The relation at the first letter. -/
theorem closure_switch_cons :
    FramedAnnulus.closure a z δ ((i, true) :: v) - FramedAnnulus.closure a z δ ((i, false) :: v) =
      z • FramedAnnulus.closure a z δ v := by
  have hμ := scale_pos n
  have hμ1 := scale_le_one n
  have hin : (i : ℕ) + 1 < n := by omega
  have hf := existsUnique_sameCycle_cycleMin (strandPerm v * endPerm i true)
  have hg := existsUnique_sameCycle_cycleMin (strandPerm v * endPerm i false)
  have hεp := isWidth_window (i := i) (v := v) (isWindow_crossScaled hμ hμ1 true) (sep_cross true)
  have hεm := isWidth_window (i := i) (v := v) (isWindow_crossScaled hμ hμ1 false) (sep_cross false)
  have hεz := isWidth_window (i := i) (v := v) (isWindow_smoothScaled hμ hμ1) fun u _ => sep_smooth
      u
  rw [closure_eq_mk_window a z δ (isWindow_crossScaled hμ hμ1 true)
      (readsOn_crossScaled hμ hμ1 true) hεp hf,
    closure_eq_mk_window a z δ (isWindow_crossScaled hμ hμ1 false)
      (readsOn_crossScaled hμ hμ1 false) hεm hf,
    closure_eq_mk_window a z δ (isWindow_smoothScaled hμ hμ1)
      (readsOn_smoothScaled hμ hμ1) hεz hg]
  set slc : Fin 2 → Fin n := ![⟨i + 1, hin⟩, ⟨i, by omega⟩]
  set slz : Fin 2 → Fin n := ![⟨i, by omega⟩, ⟨i + 1, hin⟩]
  obtain ⟨idx, pos, speed, hsp, hidx, hmem⟩ := exists_windows hf slc (angleScale_pos n)
  obtain ⟨idx', pos', speed', hsp', hidx', hmem'⟩ := exists_windows hg slz (angleScale_pos n)
  have hslc : ∀ w, (slc w : ℕ) = i ∨ (slc w : ℕ) = i + 1 := by
    intro w
    fin_cases w <;> simp [slc]
  have hslz : ∀ w, (slz w : ℕ) = i ∨ (slz w : ℕ) = i + 1 := by
    intro w
    fin_cases w <;> simp [slz]
  have hslc' : ∀ x : Fin n, (x : ℕ) = i ∨ (x : ℕ) = i + 1 → ∃ w, x = slc w := fun x hx =>
    hx.elim (fun h => ⟨1, Fin.ext h⟩) fun h => ⟨0, Fin.ext h⟩
  have hslz' : ∀ x : Fin n, (x : ℕ) = i ∨ (x : ℕ) = i + 1 → ∃ w, x = slz w := fun x hx =>
    hx.elim (fun h => ⟨0, Fin.ext h⟩) fun h => ⟨1, Fin.ext h⟩
  refine CrossingWindow.mk_sub_mk_eq_smul (e := -1) (contMDiff_chart i) (preserves_chart i)
    (injOn_chart i) (by simp) _ _ _ (isWindowed_cross i v (b := true) hidx hsp rfl rfl)
    (isWindowed_cross i v (b := false) hidx hsp rfl rfl) (isWindowed_smooth i v hidx' hsp' rfl rfl)
    ?_ ?_ ?_ ?_
  · -- the crossings agree outside their windows
    intro k t ht s _
    obtain ⟨θ, q, hq, hc⟩ := exists_isClear_of_notMem i hmem hslc' ht
    have e₁ := (eventually_eq_of_isClear i v (hc.swap i) true).self_of_nhds
    have e₀ := (eventually_eq_of_isClear i v (hc.swap i) false).self_of_nhds
    rw [adjSwap_adjSwap] at e₁ e₀
    rw [band_of_angle_eq (isConfLoop_logR (isWindow_crossScaled hμ hμ1 false)) _ _ hq s,
      band_of_angle_eq (isConfLoop_logR (isWindow_crossScaled hμ hμ1 true)) _ _ hq s,
      ← e₁.1, ← e₁.2, e₀.1, e₀.2]
  · -- the crossing leaves the core free
    intro k t ht s hs
    obtain ⟨θ, q, hq, hc⟩ := exists_isClear_of_notMem i hmem hslc' ht
    exact notMem_core_of_isClear i v hq hc hs
  · -- the smoothing runs along the crossing
    intro k t ht
    obtain ⟨θ, q, hq, hc⟩ := exists_isClear_of_notMem i hmem' hslz' ht
    obtain ⟨c, x, y, q', hy, hq', hs, hev⟩ := exists_run
      (isConfLoop_logR (isWindow_smoothScaled hμ hμ1))
      (isConfLoop_logR (isWindow_crossScaled hμ hμ1 true)) hf (winSlope i * scale n / 2) k hq rfl
      (eventually_eq_of_isClear i v hc true)
    exact ⟨c, x, y, hy, notMem_of_isClear i hmem hslc hq' (hs ▸ hc.swap i), hev⟩
  · -- the crossing runs along the smoothing
    intro k t ht
    obtain ⟨θ, q, hq, hc⟩ := exists_isClear_of_notMem i hmem hslc' ht
    have he := eventually_eq_of_isClear i v (hc.swap i) true
    rw [adjSwap_adjSwap] at he
    obtain ⟨c, x, y, q', hy, hq', hs, hev⟩ := exists_run
      (isConfLoop_logR (isWindow_crossScaled hμ hμ1 true))
      (isConfLoop_logR (isWindow_smoothScaled hμ hμ1)) hg (winSlope i * scale n / 2) k hq rfl
      (he.mono fun φ hφ => ⟨hφ.1.symm, hφ.2.symm⟩)
    exact ⟨c, x, y, hy, notMem_of_isClear i hmem' hslz hq' (hs ▸ hc.swap i), hev⟩

/-- **The skein relation at a letter of a closed braid.** -/
theorem closure_switch (u w : List (Fin (n - 1) × Bool)) (l : Fin (n - 1)) :
    FramedAnnulus.closure a z δ (u ++ (l, true) :: w) -
      FramedAnnulus.closure a z δ (u ++ (l, false) :: w) =
        z • FramedAnnulus.closure a z δ (u ++ w) := by
  rw [closure_append_comm a z δ u ((l, true) :: w), closure_append_comm a z δ u ((l, false) :: w),
    closure_append_comm a z δ u w]
  exact closure_switch_cons l (w ++ u) a z δ

end SkeinStructure.AnnulusClosure
