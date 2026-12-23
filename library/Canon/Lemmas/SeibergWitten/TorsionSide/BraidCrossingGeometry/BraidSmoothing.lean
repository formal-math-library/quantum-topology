/-
The oriented smoothing at a box of a crossing of a closed braid.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BoxAuxiliary
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BraidBox
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.ResolvedStrand

/-!
# The oriented smoothing at a crossing of a closed braid

In a box the oriented smoothing lies in the band plane: outside the box the link is unchanged,
inside the segments `z = ± 1` are replaced by the two turns `± (√D v, v / √D v)`, with
`D v = 1` near `0` and `D v = v ^ 2` for `1 ≤ |v|`, so the segments continue into them.  At a
crossing of a closed braid of `α σᵢ γ` the turns run forwards in the angle: the smoothed link is
the closed braid of `α γ` with a moving pair.

## Main definitions

* `Kirby.CrossingCircle.bandTurns`: the two turns.
* `Kirby.CrossingCircle.IsSmoothing`: the oriented smoothings of a link at a box.

## Main results

* `SeibergWitten.TorsionSide.exists_isBox_crossing_smoothing`: at a box at a crossing, the
  smoothing is a closure of the braid without the crossing.
* `SeibergWitten.TorsionSide.isSmoothing_stepLink`: smoothed steps give oriented smoothings.
-/

open Kirby.CrossingCircle Braid Braid.ClosedBraid Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.CrossingCircle

/-- The half width of a band at the parameter `v`: the denominator of the clamped profile. -/
def bandWidth (v : ℝ) : ℝ :=
  √(1 + Real.smoothTransition ((v ^ 2 - 1 / 4) / (3 / 4)) * (v ^ 2 - 1))

/-- The two turns of a smoothing in the window. -/
def bandTurns : Set (ℝ × ℂ) :=
  {p ∈ window | ∃ σ v : ℝ, (σ = 1 ∨ σ = -1) ∧
    p = (σ * bandWidth v, ((σ * clampProfile v : ℝ) : ℂ))}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- `L₀` is an oriented smoothing of `L` at the box `Φ`: in the window it consists of the two
turns, outside it has the points of `L`, and off the moved part it runs along `L` forwards. -/
structure IsSmoothing {m m₀ : ℕ} (L : Knot.Link (𝓡 3) M m) (Φ : ℝ × ℂ → M)
    (L₀ : Knot.Link (𝓡 3) M m₀) : Prop where
  inside : ∀ p ∈ window, Φ p ∈ L₀.carrier ↔ p ∈ bandTurns
  outside : L₀.carrier \ Φ '' window = L.carrier \ Φ '' window
  locally : ∀ c t, L₀ c t ∉ Φ '' core →
    ∃ k, ∃ s r : ℝ, 0 < r ∧ ∀ᶠ τ in nhds t, L₀ c τ = L k (s + r * (τ - t))

end Kirby.CrossingCircle

namespace SeibergWitten.TorsionSide

/-- Near `0` the half width is `1`. -/
theorem bandWidth_of_abs_le {v : ℝ} (hv : |v| ≤ 1 / 2) : bandWidth v = 1 := by
  rw [bandWidth, Real.smoothTransition.zero_of_nonpos]
  · simp
  · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs v, abs_nonneg v]) (by norm_num)

/-- Away from the middle the half width is `|v|`. -/
theorem bandWidth_of_one_le {v : ℝ} (hv : 1 ≤ |v|) : bandWidth v = |v| := by
  rw [bandWidth, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_abs v]),
    show 1 + 1 * (v ^ 2 - 1) = v ^ 2 by ring, Real.sqrt_sq_eq_abs]

/-- The square under the root of the half width is positive. -/
theorem bandWidth_sq_pos (v : ℝ) :
    0 < 1 + Real.smoothTransition ((v ^ 2 - 1 / 4) / (3 / 4)) * (v ^ 2 - 1) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  · exact lt_of_lt_of_le (by positivity) (sq_le_clampDenom v)

/-- The half width is positive. -/
theorem bandWidth_pos (v : ℝ) : 0 < bandWidth v :=
  Real.sqrt_pos.2 (bandWidth_sq_pos v)

/-- The half width is smooth. -/
theorem contDiff_bandWidth : ContDiff ℝ ∞ bandWidth :=
  (contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _)).mul
      ((contDiff_id.pow 2).sub contDiff_const))).sqrt fun v => (bandWidth_sq_pos v).ne'

/-- The half width is even. -/
theorem bandWidth_neg (v : ℝ) : bandWidth (-v) = bandWidth v := by
  simp [bandWidth]

/-- The clamped profile divides by the half width. -/
theorem clampProfile_eq_div (v : ℝ) : clampProfile v = v / bandWidth v :=
  rfl

/-- The clamped profile is odd. -/
theorem clampProfile_neg (v : ℝ) : clampProfile (-v) = -clampProfile v := by
  rw [clampProfile_eq_div, clampProfile_eq_div, bandWidth_neg, neg_div]

/-- The half width dominates the parameter. -/
theorem abs_le_bandWidth (v : ℝ) : |v| ≤ bandWidth v := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_clampDenom v)

/-- In the middle the half width is at most `1`. -/
theorem bandWidth_le_one {v : ℝ} (hv : |v| ≤ 1) : bandWidth v ≤ 1 := by
  rw [bandWidth, Real.sqrt_le_one]
  have h := mul_nonpos_of_nonneg_of_nonpos
    (Real.smoothTransition.nonneg ((v ^ 2 - 1 / 4) / (3 / 4)))
    (show v ^ 2 - 1 ≤ 0 by nlinarith [sq_abs v, abs_nonneg v])
  linarith

/-- The path of the pair at a smoothed crossing. -/
def smoothedPath (s : ℝ) : ℂ :=
  ((bandWidth (32 * (2 * s - 1)) / (32 * bandWidth (2 * s - 1)) : ℝ) : ℂ) +
    ((crossCutoff (2 * s - 1) * clampProfile (32 * (2 * s - 1)) : ℝ) : ℂ) * Complex.I

/-- Its real part. -/
theorem smoothedPath_re (s : ℝ) :
    (smoothedPath s).re = bandWidth (32 * (2 * s - 1)) / (32 * bandWidth (2 * s - 1)) := by
  simp only [smoothedPath, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  ring

/-- The path is smooth. -/
theorem contDiff_smoothedPath : ContDiff ℝ ∞ smoothedPath := by
  have hx : ContDiff ℝ ∞ fun s : ℝ => 2 * s - 1 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_bandWidth.comp (contDiff_const.mul hx)).div
      (contDiff_const.mul (contDiff_bandWidth.comp hx))
      fun s => (mul_pos (by norm_num) (bandWidth_pos _)).ne')).add
    ((Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.sub (contDiff_switchProfile.comp hx)).div_const _).mul
        (contDiff_clampProfile.comp (contDiff_const.mul hx)))).mul contDiff_const)

/-- Away from the middle it is the straight path up to the sign of the side. -/
theorem smoothedPath_of_one_le {s : ℝ} (hs : 1 ≤ |32 * (2 * s - 1)|) :
    smoothedPath s =
      if 2 * s - 1 < 0 then crossPath (fun _ => -1) s else -crossPath (fun _ => -1) s := by
  have hne : 2 * s - 1 ≠ 0 := fun e => by rw [e] at hs; norm_num at hs
  rw [smoothedPath, bandWidth_of_one_le hs, clampProfile_of_one_le hs, crossPath,
    clampProfile_eq_div]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, abs_of_neg (by linarith : 32 * (2 * s - 1) < 0), div_neg,
      div_self (by linarith : 32 * (2 * s - 1) ≠ 0), neg_mul_eq_mul_neg,
      mul_div_mul_left _ _ (by norm_num : (32 : ℝ) ≠ 0)]
    push_cast
    ring
  · rw [if_neg (not_lt.2 h.le), abs_of_pos (by linarith : 0 < 32 * (2 * s - 1)),
      div_self (by linarith : 32 * (2 * s - 1) ≠ 0),
      mul_div_mul_left _ _ (by norm_num : (32 : ℝ) ≠ 0)]
    push_cast
    ring

/-- Outside the rest the path stands at `1`. -/
theorem smoothedPath_of_notMem (s : ℝ) (hs : s ≤ 0 ∨ 1 ≤ s) : smoothedPath s = 1 := by
  have h1 : 1 ≤ |2 * s - 1| := by
    rcases hs with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have h32 : 1 ≤ |32 * (2 * s - 1)| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith
  rw [smoothedPath_of_one_le h32, crossPath_of_notMem hs]
  rcases hs with h | h
  · rw [if_pos (by linarith), if_pos h]
  · rw [if_neg (by linarith), if_neg (by linarith), neg_neg]

/-- The real part is positive. -/
theorem smoothedPath_re_pos (s : ℝ) : 0 < (smoothedPath s).re := by
  rw [smoothedPath_re]
  exact div_pos (bandWidth_pos _) (mul_pos (by norm_num) (bandWidth_pos _))

/-- The path stays in the strip. -/
theorem abs_smoothedPath_re_le (s : ℝ) : |(smoothedPath s).re| ≤ 1 := by
  have hstraight := isStepPath_crossPath (contDiff_const (c := (-1 : ℝ))) (by norm_num)
  rcases le_or_gt 1 |32 * (2 * s - 1)| with h | h
  · rw [smoothedPath_of_one_le h]
    split_ifs
    · exact hstraight.abs_re_le s
    · rw [Complex.neg_re, abs_neg]
      exact hstraight.abs_re_le s
  · have hx : |2 * s - 1| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h
      linarith [abs_nonneg (2 * s - 1)]
    rw [abs_of_pos (smoothedPath_re_pos s), smoothedPath_re, bandWidth_of_abs_le hx]
    linarith [bandWidth_le_one h.le]

/-- Segments to `1` avoid `0`. -/
theorem smoothedPath_segment {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (1 - a) • smoothedPath s + a • (1 : ℂ) ≠ 0 := fun e => by
  have h := congrArg Complex.re e
  simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, Complex.zero_re] at h
  rcases ha.1.eq_or_lt with rfl | h0
  · linarith [smoothedPath_re_pos s]
  · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (smoothedPath_re_pos s).le]

/-- The step of the pair at a smoothed crossing. -/
@[simps]
def smoothedStep {n : ℕ} (i : Fin (n - 1)) : BraidStep n :=
  ⟨i, false, smoothedPath,
    ⟨contDiff_smoothedPath, fun s hs => smoothedPath_of_notMem s (.inl hs),
      fun s hs => smoothedPath_of_notMem s (.inr hs),
      fun s e => by simpa [e] using smoothedPath_re_pos s, abs_smoothedPath_re_le⟩⟩

/-- The smoothed step is joined to the resting one. -/
theorem joined_smoothedStep {n : ℕ} (i : Fin (n - 1)) : (restStep i).Joined (smoothedStep i) :=
  ⟨rfl, rfl, fun x hx s => by
    simpa [add_comm] using
      smoothedPath_segment (a := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ s⟩

private theorem perm_apply_inv {β : Type*} (π : Equiv.Perm β) (x : β) : π (π⁻¹ x) = x := by
  simp

variable {n : ℕ} (u : List (BraidStep n)) (i : Fin (n - 1)) (v : List (BraidStep n))

/-- The strand of the closed braid of `u σᵢ v` that runs along the strand `k` of the smoothing
after the crossing. -/
private def afterStrand : Equiv.Perm (Fin n) :=
  (stepPerm u).trans ((BraidGroup.adjSwap n i).trans (stepPerm u).symm)

/-- Off the moving part the smoothing runs along the straightened closed braid. -/
private theorem smoothed_eq_before (k : Fin n) {t : ℝ} (ht : t < (u.length : ℝ) + 1 / 2)
    (h : 1 ≤ |32 * (2 * (t - u.length) - 1)| ∨
      ((stepPerm u k).val ≠ i.val ∧ (stepPerm u k).val ≠ i.val + 1)) :
    stepStrand (u ++ smoothedStep i :: v) k t = stepStrand (u ++ straightStep i :: v) k t := by
  rcases le_or_gt t (u.length : ℝ) with h1 | h1
  · rw [stepStrand_append_of_le _ _ _ h1, stepStrand_append_of_le _ _ _ h1]
  rw [stepStrand_append_cons_of_mem _ _ _ _ h1.le (by linarith),
    stepStrand_append_cons_of_mem _ _ _ _ h1.le (by linarith)]
  simp only [smoothedStep_index, smoothedStep_path, straightStep_index, straightStep_path]
  rcases h with h | ⟨hq, hq'⟩
  · rw [smoothedPath_of_one_le h, if_pos (by linarith)]
  · rw [slotPoint_other hq hq', slotPoint_other hq hq']

/-- After the crossing the smoothing runs along the exchanged strand. -/
private theorem smoothed_eq_after (k : Fin n) {t : ℝ} (ht : (u.length : ℝ) + 1 / 2 ≤ t)
    (h : 1 ≤ |32 * (2 * (t - u.length) - 1)| ∨
      ((stepPerm u k).val ≠ i.val ∧ (stepPerm u k).val ≠ i.val + 1)) :
    stepStrand (u ++ smoothedStep i :: v) k t =
      stepStrand (u ++ straightStep i :: v) (afterStrand u i k) t := by
  have hk : stepPerm u (afterStrand u i k) = BraidGroup.adjSwap n i (stepPerm u k) := by
    simp [afterStrand]
  rcases le_or_gt t (u.length + 1 : ℝ) with h1 | h1
  · rw [stepStrand_append_cons_of_mem _ _ _ _ (by linarith) h1,
      stepStrand_append_cons_of_mem _ _ _ _ (by linarith) h1]
    simp only [smoothedStep_index, smoothedStep_path, straightStep_index, straightStep_path, hk]
    rcases h with h | ⟨hq, hq'⟩
    · rw [smoothedPath_of_one_le h, if_neg (by linarith), slotPoint_neg]
    · rw [slotPoint_other hq hq', slotPoint_other (by rwa [adjSwap_val_other i hq hq'])
        (by rwa [adjSwap_val_other i hq hq']), adjSwap_val_other i hq hq']
  · rw [stepStrand_append_cons_of_ge _ _ _ _ h1.le, stepStrand_append_cons_of_ge _ _ _ _ h1.le,
      hk]
    simp [BraidStep.perm, BraidGroup.adjSwap]

/-- The position of the smoothing, by the depth in the list with the straight step. -/
private theorem smoothedPos_eq (k : Fin n) (θ : ℝ) :
    stepPos (u ++ smoothedStep i :: v) k θ = pagePos n (stepStrand (u ++ smoothedStep i :: v)
      ((stepPerm (u ++ smoothedStep i :: v) ^ ⌊θ / (2 * Real.pi)⌋) k)
      ((u ++ straightStep i :: v).length * Int.fract (θ / (2 * Real.pi)))) := by
  have hlen : (u ++ smoothedStep i :: v).length = (u ++ straightStep i :: v).length := by simp
  rw [stepPos_eq, hlen]

/-- Near a point off the moved part the smoothing runs along one strand of the braid. -/
private theorem exists_strand_eventually (k₀ : Fin n) (θ₀ : ℝ)
    (h : cyl (stepPos (u ++ smoothedStep i :: v) k₀ θ₀) θ₀ ∉
      crossingBox n i.val u.length (u ++ straightStep i :: v).length '' core) :
    ∃ k, ∀ᶠ θ in nhds θ₀,
      stepPos (u ++ smoothedStep i :: v) k₀ θ = stepPos (u ++ straightStep i :: v) k θ := by
  set ℓ : ℝ := ((u ++ straightStep i :: v).length : ℝ) with hℓ
  have hℓu : ℓ = u.length + 1 + v.length := length_stepList _ u v
  have hℓ0 : 0 < ℓ := by rw [hℓu]; positivity
  have hv0 : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
  have hu0 : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  set ρ := stepPerm (u ++ straightStep i :: v)
  set ρ₀ := stepPerm (u ++ smoothedStep i :: v)
  set y₀ := θ₀ / (2 * Real.pi) with hy₀
  have hpos : ∀ (q : ℤ) (θ : ℝ), ⌊θ / (2 * Real.pi)⌋ = q → stepPos (u ++ smoothedStep i :: v) k₀ θ =
      pagePos n (stepStrand (u ++ smoothedStep i :: v) ((ρ₀ ^ q) k₀)
        (ℓ * (θ / (2 * Real.pi) - q))) := fun q θ hq => by
    rw [smoothedPos_eq, Int.fract, hq]
  have hpos' : ∀ (q : ℤ) (k : Fin n) (θ : ℝ), ⌊θ / (2 * Real.pi)⌋ = q →
      stepPos (u ++ straightStep i :: v) k θ =
      pagePos n (stepStrand (u ++ straightStep i :: v) ((ρ ^ q) k) (ℓ * (θ / (2 * Real.pi) - q))) :=
    fun q k θ hq => by rw [stepPos_eq, Int.fract, hq]
  have hρ : ∀ k, ρ (afterStrand u i k) = ρ₀ k := fun k => by
    simp [ρ, ρ₀, afterStrand, stepPerm_append, BraidStep.perm, BraidGroup.adjSwap]
  have hy : Continuous fun θ : ℝ => θ / (2 * Real.pi) := continuous_id.div_const _
  set q₁ := ⌊y₀⌋
  set t₁ := ℓ * (y₀ - q₁) with ht₁
  have hq₁ : (q₁ : ℝ) ≤ y₀ ∧ y₀ < q₁ + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have ht₁0 : 0 ≤ t₁ ∧ t₁ < ℓ := ⟨mul_nonneg hℓ0.le (by linarith), by rw [ht₁]; nlinarith⟩
  by_cases hfar : 1 < |32 * (2 * (t₁ - u.length) - 1)|
  · -- away from the middle: between two crossings
    set q : ℤ := if t₁ < u.length + 1 / 2 then q₁ else q₁ + 1 with hq
    set D : ℝ → ℝ := fun θ => ℓ * (θ / (2 * Real.pi) - q) with hD
    have hD₀ : D θ₀ ∈ Ioo ((u.length : ℝ) + 1 / 2 + 1 / 64 - ℓ) (u.length + 1 / 2 - 1 / 64) := by
      simp only [hD, ← hy₀, hq]
      split_ifs with hlt
      · rw [abs_of_nonpos (by nlinarith)] at hfar
        rw [← ht₁]
        constructor <;> linarith
      · rw [abs_of_nonneg (by nlinarith)] at hfar
        push_cast
        rw [show ℓ * (y₀ - ((q₁ : ℝ) + 1)) = t₁ - ℓ by rw [ht₁]; ring]
        constructor <;> linarith
    have hev : ∀ᶠ θ in nhds θ₀, D θ ∈ Ioo ((u.length : ℝ) + 1 / 2 + 1 / 64 - ℓ)
        (u.length + 1 / 2 - 1 / 64) :=
      (continuous_const.mul (hy.sub continuous_const)).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds hD₀.1 hD₀.2)
    refine ⟨(ρ ^ q)⁻¹ ((ρ₀ ^ q) k₀), hev.mono fun θ hθ => ?_⟩
    obtain ⟨hθ1, hθ2⟩ := hθ
    simp only [hD] at hθ1 hθ2
    rcases lt_or_ge (θ / (2 * Real.pi)) (q : ℝ) with hlt | hge
    · have hneg : ℓ * (θ / (2 * Real.pi) - q) < 0 := mul_neg_of_pos_of_neg hℓ0 (by linarith)
      have hfl : ⌊θ / (2 * Real.pi)⌋ = q - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        refine ⟨?_, by linarith⟩
        by_contra hc
        nlinarith
      rw [hpos _ _ hfl, hpos' _ _ _ hfl]
      push_cast
      rw [show ℓ * (θ / (2 * Real.pi) - ((q : ℝ) - 1)) = ℓ * (θ / (2 * Real.pi) - q) + ℓ by ring,
        smoothed_eq_after u i v _ (by linarith) (.inl (by
          rw [abs_of_nonneg (by linarith)]; linarith))]
      congr 2
      apply ρ.injective
      rw [hρ, ← Equiv.Perm.mul_apply, ← zpow_one_add, show 1 + (q - 1) = q by ring,
        ← Equiv.Perm.mul_apply, ← zpow_one_add, show 1 + (q - 1) = q by ring,
        perm_apply_inv]
    · have hfl : ⌊θ / (2 * Real.pi)⌋ = q := by
        rw [Int.floor_eq_iff]
        refine ⟨hge, ?_⟩
        by_contra hc
        nlinarith
      rw [hpos _ _ hfl, hpos' _ _ _ hfl, smoothed_eq_before u i v _ (by linarith) (.inl (by
        rw [abs_of_nonpos (by linarith)]; linarith)), perm_apply_inv]
  · -- near the middle the strand is not one of the pair
    rw [not_lt, abs_le] at hfar
    set k₁ := (ρ₀ ^ q₁) k₀
    have hq : (stepPerm u k₁).val ≠ i.val ∧ (stepPerm u k₁).val ≠ i.val + 1 := by
      by_contra hc
      refine h ?_
      rw [hpos q₁ θ₀ rfl, ← hy₀, ← ht₁]
      have hθ : θ₀ = 2 * Real.pi * t₁ / ℓ + (q₁ : ℤ) * (2 * Real.pi) := by
        rw [ht₁, hy₀]; field_simp; ring
      conv => arg 2; arg 2; rw [hθ]
      rw [cyl_add_int_mul_two_pi]
      set V := -(32 * (2 * (t₁ - u.length) - 1)) with hV
      have hVle : |V| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      set σ : ℝ := if (stepPerm u k₁).val = i.val then -1 else 1
      refine ⟨(σ * bandWidth V, ((σ * clampProfile V : ℝ) : ℂ)), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos (bandWidth_pos V)]
        have : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
        rw [this, one_mul]
        exact bandWidth_le_one hVle
      · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
        rw [this, one_mul]
        linarith [abs_clampProfile_le_one V]
      · have hs : |2 * (t₁ - u.length) - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        rw [stepStrand_append_cons_of_mem _ _ _ _ (by linarith) (by linarith)]
        simp only [smoothedStep_index, smoothedStep_path]
        have hsp : smoothedPath (t₁ - u.length) =
            ((bandWidth V / 32 : ℝ) : ℂ) + ((-clampProfile V : ℝ) : ℂ) * Complex.I := by
          rw [smoothedPath, bandWidth_of_abs_le hs, crossCutoff_of_abs_le hs, hV, bandWidth_neg,
            clampProfile_neg, neg_neg, mul_one, one_mul]
        have hVw : clampProfile V * bandWidth V = V := by
          rw [clampProfile_eq_div, div_mul_cancel₀ _ (bandWidth_pos V).ne']
        rw [hsp, show bandWidth V / 32 = -(-bandWidth V / 32) by ring, pagePos_slotPoint,
          crossingBox]
        have ht : (u.length : ℝ) + 1 / 2 - V / 64 = t₁ := by rw [hV]; ring
        by_cases hl : (stepPerm u k₁).val = i.val
        · simp only [σ, if_pos hl, neg_one_mul]
          have e1 : ((((-clampProfile V : ℝ) : ℂ)) *
              (1 + ((-bandWidth V : ℝ) : ℂ) * Complex.I)).im = V := by
            simp; exact hVw
          rw [e1, ht, hℓ]
          congr 1
          refine Prod.ext (by simp [k₁] at hl ⊢; simp [hl]; ring) (by simp [k₁] at hl ⊢; simp [hl])
        · have hr : (stepPerm u k₁).val = i.val + 1 := by omega
          simp only [σ, if_neg hl, one_mul]
          have e1 : (((clampProfile V : ℝ) : ℂ) *
              (1 + ((bandWidth V : ℝ) : ℂ) * Complex.I)).im = V := by
            simp; exact hVw
          rw [e1, ht, hℓ]
          congr 1
          refine Prod.ext (by simp [k₁] at hl hr ⊢; simp [hr]; ring)
            (by simp [k₁] at hl hr ⊢; simp [hr]; ring)
    have hmem : t₁ ∈ Ioo (u.length : ℝ) (u.length + 1) := ⟨by linarith, by linarith⟩
    have hev : ∀ᶠ θ in nhds θ₀, ℓ * (θ / (2 * Real.pi) - q₁) ∈
        Ioo (u.length : ℝ) (u.length + 1) :=
      (continuous_const.mul (hy.sub continuous_const)).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds hmem.1 hmem.2)
    refine ⟨(ρ ^ q₁)⁻¹ k₁, hev.mono fun θ hθ => ?_⟩
    obtain ⟨hθ1, hθ2⟩ := hθ
    have hfl : ⌊θ / (2 * Real.pi)⌋ = q₁ := by
      rw [Int.floor_eq_iff]
      constructor <;> nlinarith
    rw [hpos _ _ hfl, hpos' _ _ _ hfl, perm_apply_inv,
      stepStrand_append_cons_of_mem _ _ _ _ hθ1.le hθ2.le,
      stepStrand_append_cons_of_mem _ _ _ _ hθ1.le hθ2.le]
    simp only [smoothedStep_index, straightStep_index]
    rw [slotPoint_other hq.1 hq.2, slotPoint_other hq.1 hq.2]

variable {m₀ : ℕ} (f₀ : Fin m₀ → Fin n)
  (hf₀ : ∀ k : Fin n, ∃! c : Fin m₀, (stepPerm (u ++ smoothedStep i :: v)).SameCycle (f₀ c) k)

/-- In the window the smoothing consists of the two turns. -/
private theorem smoothedLink_inside {p : ℝ × ℂ} (hp : p ∈ window) :
    crossingBox n i.val u.length (u ++ straightStep i :: v).length p ∈
        (stepLink (u ++ smoothedStep i :: v) f₀ hf₀).carrier ↔
      p ∈ bandTurns := by
  set ℓ : ℝ := ((u ++ straightStep i :: v).length : ℝ) with hℓ
  have hℓu : ℓ = u.length + 1 + v.length := length_stepList _ u v
  have hℓ0 : 0 < ℓ := by rw [hℓu]; positivity
  have hj : u.length < (u ++ straightStep i :: v).length := by simp
  have hi : i.val + 2 ≤ n := by omega
  have hcar := carrier_eq_of_strands _ _ (stepPos_add_two_pi _) hf₀
    (stepLink (u ++ smoothedStep i :: v) f₀ hf₀) fun c t => rfl
  have hp' := crossingBox_depth_mem hj hp
  have hw := abs_lt.1 (abs_im_shear_lt hp)
  set T : ℝ := (u.length : ℝ) + 1 / 2 - (p.2 * (1 + p.1 * Complex.I)).im / 64 with hT
  have hres : ∀ k : Fin n, stepStrand (u ++ smoothedStep i :: v) k T = slotPoint i
      ((-(-bandWidth (-(32 * (2 * (T - u.length) - 1))) / 32) : ℝ) +
        ((-clampProfile (-(32 * (2 * (T - u.length) - 1))) : ℝ) : ℂ) * Complex.I)
      (stepPerm u k) := fun k => by
    have hs : |2 * (T - u.length) - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [stepStrand_append_cons_of_mem _ _ _ _ (by linarith) (by linarith), smoothedStep_index,
      smoothedStep_path, smoothedPath,
      bandWidth_of_abs_le hs, crossCutoff_of_abs_le hs, clampProfile_neg, bandWidth_neg]
    push_cast
    ring_nf
  have hV : -(32 * (2 * (T - u.length) - 1)) = (p.2 * (1 + p.1 * Complex.I)).im := by
    rw [hT]; ring
  rw [hcar]
  constructor
  · rintro ⟨k, θ, e⟩
    rw [smoothedPos_eq] at e
    set k' := (stepPerm (u ++ smoothedStep i :: v) ^ ⌊θ / (2 * Real.pi)⌋) k
    set t := ((u ++ straightStep i :: v).length : ℝ) * Int.fract (θ / (2 * Real.pi))
    have hθ : θ = 2 * Real.pi * t / ℓ + (⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      have := Int.fract_add_floor (θ / (2 * Real.pi))
      simp only [t, hℓ] at *
      field_simp at this ⊢
      linarith
    have e' : crossingBox n i.val u.length (u ++ straightStep i :: v).length p =
        cyl (pagePos n (stepStrand (u ++ smoothedStep i :: v) k' t)) (2 * Real.pi * t / ℓ) := by
      rw [e]; conv_lhs => arg 2; rw [hθ]
      exact cyl_add_int_mul_two_pi _ _ _
    have hr : 0 < (pagePos n (stepStrand (u ++ smoothedStep i :: v) k' t)).1 :=
      sub_pos.2 ((stepStrand_re_le _ _ _).trans_lt (sub_one_lt _))
    obtain ⟨h1, h2⟩ := eq_of_cyl_eq hℓ0 hp'
      ⟨mul_nonneg hℓ0.le (Int.fract_nonneg _), mul_lt_of_lt_one_right hℓ0 (Int.fract_lt_one _)⟩
      (crossingBox_radius_pos hi hp) hr e'
    have h2' : t = T := h2.symm
    rw [h2', hres, hV, pagePos_slotPoint] at h1
    set V := (p.2 * (1 + p.1 * Complex.I)).im with hVdef
    have hVw : clampProfile V * bandWidth V = V := by
      rw [clampProfile_eq_div, div_mul_cancel₀ _ (bandWidth_pos V).ne']
    have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → p.1 = σ * bandWidth V →
        (p.2 * (1 + p.1 * Complex.I)).re = σ * clampProfile V → p ∈ bandTurns := by
      intro σ hσ hu hre
      refine ⟨hp, σ, V, hσ, Prod.ext hu (mul_right_cancel₀ (shearPoint_ne_zero p.1) ?_)⟩
      refine Complex.ext ?_ ?_
      · rw [hre]; simp
      · rw [← hVdef, hu]
        rcases hσ with rfl | rfl <;> simp <;> linarith
    split_ifs at h1 with hl hrt <;>
      have e1 := congrArg Prod.fst h1 <;> have e2 := congrArg Prod.snd h1 <;>
      simp only at e1 e2
    · exact key (-1) (.inr rfl) (by linarith) (by linarith)
    · exact key 1 (.inl rfl) (by linarith) (by linarith)
    · exfalso
      have hu := abs_lt.1 hp.1
      rcases Nat.lt_or_ge (stepPerm u k').val i.val with h | h
      · have : ((stepPerm u k').val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
        linarith
      · have : (i.val : ℝ) + 2 ≤ (stepPerm u k').val := by
          have : i.val + 2 ≤ (stepPerm u k').val := by omega
          exact_mod_cast this
        linarith
  · rintro ⟨-, σ, V, hσ, rfl⟩
    have hVw : clampProfile V * bandWidth V = V := by
      rw [clampProfile_eq_div, div_mul_cancel₀ _ (bandWidth_pos V).ne']
    have him : (((σ * clampProfile V : ℝ) : ℂ) *
        (1 + ((σ * bandWidth V : ℝ) : ℂ) * Complex.I)).im = V := by
      rcases hσ with rfl | rfl <;> simp <;> exact hVw
    simp only [him] at hT hV
    set slot : Fin n := if σ = 1 then ⟨i.val + 1, by omega⟩ else ⟨i.val, by omega⟩
    refine ⟨(stepPerm u).symm slot, 2 * Real.pi * T / ℓ, ?_⟩
    have hy : 2 * Real.pi * T / ℓ / (2 * Real.pi) = T / ℓ := by field_simp
    have hfl : ⌊T / ℓ⌋ = 0 :=
      Int.floor_eq_zero_iff.2 ⟨div_nonneg hp'.1 hℓ0.le, (div_lt_one hℓ0).2 hp'.2⟩
    rw [smoothedPos_eq, hy, hfl, zpow_zero, Int.fract, hfl, Int.cast_zero, sub_zero, ← hℓ,
      mul_div_cancel₀ _ hℓ0.ne', Equiv.Perm.one_apply, hres, hV, pagePos_slotPoint,
      Equiv.apply_symm_apply, crossingBox]
    dsimp only
    rw [him, ← hT, ← hℓ]
    congr 1
    rcases hσ with rfl | rfl
    · refine Prod.ext ?_ ?_ <;> simp [slot] <;> ring
    · have : (-1 : ℝ) ≠ 1 := by norm_num
      refine Prod.ext ?_ ?_ <;> simp [slot, this]
      ring

variable {m : ℕ} (f : Fin m → Fin n)
  (hf : ∀ k : Fin n, ∃! c : Fin m, (stepPerm (u ++ straightStep i :: v)).SameCycle (f c) k)

/-- Outside the window the smoothing has the points of the braid. -/
private theorem smoothedLink_outside :
    (stepLink (u ++ smoothedStep i :: v) f₀ hf₀).carrier \
        crossingBox n i.val u.length (u ++ straightStep i :: v).length '' window =
      (stepLink (u ++ straightStep i :: v) f hf).carrier \
        crossingBox n i.val u.length (u ++ straightStep i :: v).length '' window := by
  set ℓ : ℝ := ((u ++ straightStep i :: v).length : ℝ) with hℓ
  have hcar := carrier_eq_of_strands _ _ (stepPos_add_two_pi _) hf₀
    (stepLink (u ++ smoothedStep i :: v) f₀ hf₀) fun c t => rfl
  have hcar' := carrier_eq_of_strands _ _ (stepPos_add_two_pi _) hf
    (stepLink (u ++ straightStep i :: v) f hf) fun c t => rfl
  ext x
  rw [hcar, hcar']
  constructor
  · rintro ⟨⟨k, θ, rfl⟩, hx⟩
    obtain ⟨k', hk'⟩ := exists_strand_eventually u i v k θ
      fun h => hx (image_mono core_subset_window h)
    exact ⟨⟨k', θ, by rw [hk'.self_of_nhds]⟩, hx⟩
  · rintro ⟨⟨k, θ, rfl⟩, hx⟩
    refine ⟨?_, hx⟩
    set q := ⌊θ / (2 * Real.pi)⌋
    set t := ℓ * Int.fract (θ / (2 * Real.pi)) with ht
    set k₁ := (stepPerm (u ++ straightStep i :: v) ^ q) k with hk₁
    have hp : stepPos (u ++ straightStep i :: v) k θ =
        pagePos n (stepStrand (u ++ straightStep i :: v) k₁ t) := stepPos_eq _ _ _
    have hfar : 1 ≤ |32 * (2 * (t - u.length) - 1)| ∨
        ((stepPerm u k₁).val ≠ i.val ∧ (stepPerm u k₁).val ≠ i.val + 1) := by
      by_contra hc
      rw [not_or, not_le, abs_lt] at hc
      obtain ⟨⟨hc1, hc2⟩, hc⟩ := hc
      set σ : ℂ := if (stepPerm u k₁).val = i.val then -1 else 1
      have hσ : ((stepPerm u k₁).val = i.val + 1 ∧ σ = 1) ∨
          ((stepPerm u k₁).val = i.val ∧ σ = -1) := by
        by_cases h : (stepPerm u k₁).val = i.val
        · exact .inr ⟨h, if_pos h⟩
        · exact .inl ⟨by omega, if_neg h⟩
      have hσre : σ.re = 1 ∨ σ.re = -1 := by rcases hσ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
      set y : ℝ := -σ.re * (32 * (2 * (t - u.length) - 1)) with hy
      have hy2 : |y| < 2 := by
        rw [hy]; rcases hσre with h | h <;> rw [h, abs_lt] <;> constructor <;> linarith
      refine hx ⟨(y, σ), ⟨hy2, by rcases hσ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]⟩, ?_⟩
      rw [crossingBox_segment u i v hσ hy2,
        show (u.length : ℝ) + 1 / 2 - σ.re * y / 64 = t by
          rw [hy]; rcases hσre with h | h <;> rw [h] <;> ring, hp]
      have hθ : θ = 2 * Real.pi * t / ℓ + (q : ℤ) * (2 * Real.pi) := by
        have h := Int.fract_add_floor (θ / (2 * Real.pi))
        have hℓ0 : ℓ ≠ 0 := by rw [hℓ, length_stepList]; positivity
        rw [ht]
        simp only [q]
        field_simp at h ⊢
        linarith
      conv_rhs => arg 2; rw [hθ]
      rw [cyl_add_int_mul_two_pi]
    refine ⟨(stepPerm (u ++ smoothedStep i :: v) ^ q)⁻¹
      (if t < u.length + 1 / 2 then k₁ else (afterStrand u i).symm k₁), θ, ?_⟩
    rw [smoothedPos_eq, hp, ← ht, perm_apply_inv]
    congr 2
    split_ifs with hlt
    · exact (smoothed_eq_before u i v _ hlt hfar).symm
    · refine (Eq.trans (smoothed_eq_after u i v _ (not_lt.1 hlt) ?_)
        (by rw [Equiv.apply_symm_apply])).symm
      refine hfar.imp id fun ⟨hq, hq'⟩ => ?_
      have : stepPerm u ((afterStrand u i).symm k₁) = stepPerm u k₁ := by
        simp [afterStrand, BraidGroup.adjSwap]
        rw [Equiv.swap_apply_of_ne_of_ne] <;> exact fun e => by simp [e] at hq hq'
      rw [this]
      exact ⟨hq, hq'⟩

/-- **Smoothed steps give oriented smoothings**, at the box of the straight step. -/
theorem isSmoothing_stepLink :
    IsSmoothing (stepLink (u ++ straightStep i :: v) f hf)
      (crossingBox n i.val u.length (u ++ straightStep i :: v).length)
      (stepLink (u ++ smoothedStep i :: v) f₀ hf₀) := by
  refine ⟨fun p hp => smoothedLink_inside u i v f₀ hf₀ hp,
    smoothedLink_outside u i v f₀ hf₀ f hf, fun c t ht => ?_⟩
  set ρ₀ := stepPerm (u ++ smoothedStep i :: v)
  set ρ := stepPerm (u ++ straightStep i :: v)
  set d : ℝ := (minimalPeriod ρ₀ (f₀ c) : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 (minimalPeriod_pos _ _)
  obtain ⟨k, hk⟩ := exists_strand_eventually u i v (f₀ c) (d * t) ht
  obtain ⟨c', ⟨q, hq⟩, -⟩ := hf k
  set d' : ℝ := (minimalPeriod ρ (f c') : ℝ)
  have hd' : 0 < d' := Nat.cast_pos.2 (minimalPeriod_pos _ _)
  refine ⟨c', (d * t + q * (2 * Real.pi)) / d', d / d', div_pos hd hd', ?_⟩
  have hev := ((continuous_const.mul continuous_id).tendsto t).eventually hk
  filter_upwards [hev] with τ hτ
  simp only [Pi.mul_apply, id_eq] at hτ
  show cyl (stepPos (u ++ smoothedStep i :: v) _ (d * τ)) (d * τ) =
    cyl (stepPos (u ++ straightStep i :: v) _ (d' * _)) (d' * _)
  have harg : d' * ((d * t + q * (2 * Real.pi)) / d' + d / d' * (τ - t)) =
      d * τ + q * (2 * Real.pi) := by field_simp; ring
  rw [harg, apply_add_int_mul_two_pi ρ _ (stepPos_add_two_pi _), hq, cyl_add_int_mul_two_pi, hτ]

omit u v f₀ hf₀ f hf in
/-- **At a crossing of a closed braid the oriented smoothing closes the braid without it**: a
box, its auxiliary knot, and the smoothing. -/
theorem exists_isBox_crossing_smoothing (α γ : BraidGroup n) :
    ∃ (m : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (a b : Fin m)
      (Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)), IsBox L a b Φ ∧
        IsClosure (α * BraidGroup.σ i * γ) L ∧
        (∀ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
          (∀ k t, L' k t = twistMap Φ (L k t)) → IsClosure (α * (BraidGroup.σ i)⁻¹ * γ) L') ∧
        (∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 2),
          (∀ k t, K k.castSucc.castSucc t = L k t) ∧
          (∀ t : ℝ, K (Fin.last (m + 1)) t = Φ (0, 3 * Complex.exp (t * Complex.I))) ∧
          (K.linkingNumber (Fin.last (m + 1)) (Fin.last m).castSucc = 1 ∨
            K.linkingNumber (Fin.last (m + 1)) (Fin.last m).castSucc = -1) ∧
          ∑ k : Fin m, K.linkingNumber (Fin.last m).castSucc k.castSucc.castSucc ≠ 0) ∧
        ∃ (m₀ : ℕ) (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m₀),
          IsClosure (α * γ) L₀ ∧ IsSmoothing L Φ L₀ := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n α
  obtain ⟨y, rfl⟩ := BraidGroup.mk_surjective n γ
  obtain ⟨u, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  obtain ⟨v, rfl⟩ : ∃ w, FreeGroup.mk w = y := Quot.exists_rep y
  obtain ⟨a, b, hbox, hcl, hcl'⟩ := exists_isBox_crossing_of_words i u v (cycleMin _)
    (existsUnique_sameCycle_cycleMin _)
  obtain ⟨K, τ, ν, hτ, hν, hKL, hKc, -, hlk, hsum⟩ := hbox.exists_auxiliary
  refine ⟨_, _, a, b, _, hbox, hcl, hcl', ⟨K, hKL, hKc, by rwa [K.linkingNumber_symm, hlk],
    by rw [hsum]; rcases hτ with rfl | rfl <;> norm_num⟩, _,
    stepLink (u.map BraidStep.ofLetter ++ smoothedStep i :: v.map BraidStep.ofLetter) (cycleMin _)
      (existsUnique_sameCycle_cycleMin _), ?_, ?_⟩
  · exact isClosure_stepLink_rest u i v (List.rel_append (List.forall₂_same.2 fun a _ => .refl a)
      (.cons (joined_smoothedStep i) (List.forall₂_same.2 fun a _ => .refl a))) _ _
  · have h := isSmoothing_stepLink (u.map BraidStep.ofLetter) i (v.map BraidStep.ofLetter)
      (cycleMin _) (existsUnique_sameCycle_cycleMin _) (cycleMin _)
      (existsUnique_sameCycle_cycleMin _)
    simpa using h

end SeibergWitten.TorsionSide

end
