import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The collapse of the strands and beads of the strand region

In a standard cell the gaps of each direction are the intervals of radius one round the multiples of
four.  The strand region is moved towards the lines through the centres of the gaps of the first two
directions, and near the centres of the gaps of the last direction towards these points.  At the end
of the motion a tube round every line lies on it, and the points near a centre lie there.

## Main definitions

* `Supplements.gapOffset x`: the distance of `x` from the centre of the nearest gap.
* `Supplements.regionCollapse s`: the motion at the time `s`.

## Main results

* `Supplements.contDiff_comp_gapVector`: smooth functions of the offsets.
* `Supplements.contDiff_regionCollapse`: the motion is smooth.
* `Supplements.gapVector_regionCollapse`: the offsets after the motion.
-/

open scoped ContDiff Topology

noncomputable section

namespace Supplements

/-- The distance of a number from the nearest multiple of four, with its sign. -/
def gapOffset (x : ℝ) : ℝ := x - 4 * round (x / 4)

/-- The speed of the collapse at the square of an offset. -/
def coreWeight (r : ℝ) : ℝ := Real.smoothTransition (2 - 4 * r)

/-- The way of a point under the collapse. -/
def coreDisplacement (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) •
    ![gapOffset (q 0), gapOffset (q 1), coreWeight (gapOffset (q 2) ^ 2) * gapOffset (q 2)]

/-- The collapse at the time `s`. -/
def regionCollapse (s : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ := q - s • coreDisplacement q

/-! ### Functions of the offsets -/

/-- The offsets of the coordinates from the centres of the gaps. -/
def gapVector (q : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => gapOffset (q i)

/-- Near a point the offset is the distance from a fixed centre, as long as it is small. -/
theorem eventually_gapOffset (x : ℝ) : ∀ᶠ y in 𝓝 x, gapOffset y = y - 4 * round (x / 4) ∨
    (1 ≤ |gapOffset y| ∧ 1 ≤ |y - 4 * round (x / 4)|) := by
  filter_upwards [Metric.ball_mem_nhds x one_half_pos] with y hy
  have hx := abs_le.1 (abs_sub_round (x / 4))
  have hy' := abs_le.1 (abs_sub_round (y / 4))
  have hxy := abs_lt.1 (Real.dist_eq y x ▸ Metric.mem_ball.1 hy)
  by_cases h : round (y / 4) = round (x / 4)
  · exact Or.inl (by rw [gapOffset, h])
  · have h₁ : (1 : ℝ) ≤ |(round (y / 4) : ℝ) - round (x / 4)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
    refine Or.inr ⟨?_, ?_⟩
    · rw [gapOffset]
      rcases le_abs.1 h₁ with h₂ | h₂
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    · rcases le_abs.1 h₁ with h₂ | h₂
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))

/-- A smooth function which does not see the coordinates that are at least one, together with the
offsets is a smooth function on space. -/
theorem contDiff_comp_gapVector {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Y × (Fin 3 → ℝ) → E} (hf : ContDiff ℝ ∞ f)
    (h : ∀ y z z', (∀ i, z i = z' i ∨ (1 ≤ |z i| ∧ 1 ≤ |z' i|)) → f (y, z) = f (y, z')) :
    ContDiff ℝ ∞ fun p : Y × (Fin 3 → ℝ) => f (p.1, gapVector p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hc := hf.comp ((contDiff_fst (𝕜 := ℝ) (E := Y) (F := Fin 3 → ℝ)).prodMk (contDiff_snd.sub
    (contDiff_const (c := fun i => 4 * (round (p.2 i / 4) : ℝ)))))
  refine hc.contDiffAt.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q : Fin 3 → ℝ in 𝓝 p.2, ∀ i,
      gapOffset (q i) = q i - 4 * (round (p.2 i / 4) : ℝ) ∨
      (1 ≤ |gapOffset (q i)| ∧ 1 ≤ |q i - 4 * (round (p.2 i / 4) : ℝ)|) :=
    Filter.eventually_all.2 fun i =>
      (continuous_apply i).continuousAt.eventually (eventually_gapOffset (p.2 i))
  exact (continuous_snd.continuousAt.eventually hev).mono fun q hq => h _ _ _ hq

/-- A small motion moves the offset with the point. -/
theorem gapOffset_sub {x d : ℝ} (h : |gapOffset x - d| < 2) :
    gapOffset (x - d) = gapOffset x - d := by
  have h₁ : round ((x - d) / 4) = round (x / 4) := by
    rw [round_eq, Int.floor_eq_iff]
    obtain ⟨h₂, h₃⟩ := abs_lt.1 h
    rw [gapOffset] at h₂ h₃
    constructor <;> linarith
  rw [gapOffset, h₁, gapOffset]
  ring

/-- The square of the offset is continuous. -/
theorem continuous_gapOffset_sq : Continuous fun x : ℝ => gapOffset x ^ 2 := by
  have h : (fun x : ℝ => gapOffset x ^ 2) = fun x : ℝ => ‖(x : AddCircle (4 : ℝ))‖ ^ 2 :=
    funext fun x => by
      rw [AddCircle.norm_eq, sq_abs, gapOffset, mul_comm (round _ : ℝ), inv_mul_eq_div]
  rw [h]
  exact (continuous_norm.comp (AddCircle.continuous_mk' (4 : ℝ))).pow 2

/-- The centre of a gap has no offset. -/
theorem gapOffset_sub_self (x : ℝ) : gapOffset (x - gapOffset x) = 0 := by
  rw [gapOffset_sub (by simp), sub_self]

/-! ### The collapse -/

/-- The offset after a motion towards the centre. -/
theorem gapOffset_sub_mul {x θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (h : 1 ≤ |gapOffset x| → θ = 0) :
    gapOffset (x - θ * gapOffset x) = (1 - θ) * gapOffset x := by
  rcases le_or_gt 1 |gapOffset x| with h₂ | h₂
  · rw [h h₂, zero_mul, sub_zero, sub_zero, one_mul]
  · have h₃ : gapOffset x - θ * gapOffset x = (1 - θ) * gapOffset x := by ring
    rw [gapOffset_sub, h₃]
    rw [h₃, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - θ)]
    nlinarith [abs_nonneg (gapOffset x)]

/-- The weights of the collapse lie between zero and one. -/
theorem coreWeight_mem (r : ℝ) : 0 ≤ coreWeight r ∧ coreWeight r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The weights of the collapse vanish away from the cores. -/
theorem coreWeight_of_le {r : ℝ} (h : 1 / 2 ≤ r) : coreWeight r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The offsets after the collapse. -/
theorem gapVector_regionCollapse {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) (q : Fin 3 → ℝ) :
    gapVector (regionCollapse s q) =
      ![(1 - s * coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)) * gapOffset (q 0),
        (1 - s * coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)) * gapOffset (q 1),
        (1 - s * coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) *
          coreWeight (gapOffset (q 2) ^ 2)) * gapOffset (q 2)] := by
  obtain ⟨w₀, w₁⟩ := coreWeight_mem (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)
  obtain ⟨v₀, v₁⟩ := coreWeight_mem (gapOffset (q 2) ^ 2)
  have hsq : ∀ {x : ℝ}, 1 ≤ |x| → 1 ≤ x ^ 2 := fun {x} hx => (one_le_sq_iff_one_le_abs x).2 hx
  ext i
  fin_cases i
  · show gapOffset (q 0 - s * (coreWeight _ * gapOffset (q 0))) = _
    rw [← mul_assoc]
    refine gapOffset_sub_mul (mul_nonneg h₀ w₀) (mul_le_one₀ h₁ w₀ w₁) fun h => ?_
    rw [coreWeight_of_le (by linarith [hsq h, sq_nonneg (gapOffset (q 1))]), mul_zero]
  · show gapOffset (q 1 - s * (coreWeight _ * gapOffset (q 1))) = _
    rw [← mul_assoc]
    refine gapOffset_sub_mul (mul_nonneg h₀ w₀) (mul_le_one₀ h₁ w₀ w₁) fun h => ?_
    rw [coreWeight_of_le (by linarith [hsq h, sq_nonneg (gapOffset (q 0))]), mul_zero]
  · show gapOffset (q 2 - s * (coreWeight _ * (coreWeight _ * gapOffset (q 2)))) = _
    rw [← mul_assoc, ← mul_assoc]
    refine gapOffset_sub_mul (mul_nonneg (mul_nonneg h₀ w₀) v₀)
      (mul_le_one₀ (mul_le_one₀ h₁ w₀ w₁) v₀ v₁) fun h => ?_
    rw [coreWeight_of_le (r := gapOffset (q 2) ^ 2) (by linarith [hsq h]), mul_zero]

/-- Outside of a part of the core the collapse is the identity. -/
theorem regionCollapse_of_le {q : Fin 3 → ℝ}
    (h : 1 / 2 ≤ gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) (s : ℝ) : regionCollapse s q = q := by
  rw [regionCollapse, coreDisplacement, coreWeight_of_le h, zero_smul, smul_zero, sub_zero]

/-- The collapse is a smooth function of the time and the point. -/
theorem contDiff_regionCollapse :
    ContDiff ℝ ∞ fun p : ℝ × (Fin 3 → ℝ) => regionCollapse p.1 p.2 := by
  have hz : ∀ i, ContDiff ℝ ∞ fun p : ℝ × (Fin 3 → ℝ) => p.2 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  have hw : ContDiff ℝ ∞ coreWeight :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  refine contDiff_snd.sub (contDiff_comp_gapVector (f := fun p : ℝ × (Fin 3 → ℝ) =>
    p.1 • coreWeight (p.2 0 ^ 2 + p.2 1 ^ 2) • ![p.2 0, p.2 1, coreWeight (p.2 2 ^ 2) * p.2 2])
    (contDiff_fst.smul ((hw.comp (((hz 0).pow 2).add ((hz 1).pow 2))).smul
      (contDiff_pi.2 fun i => ?_))) fun s z z' h => ?_)
  · fin_cases i
    · exact hz 0
    · exact hz 1
    · exact (hw.comp ((hz 2).pow 2)).mul (hz 2)
  · have hsq : ∀ {x : ℝ}, 1 ≤ |x| → 1 ≤ x ^ 2 := fun {x} hx => (one_le_sq_iff_one_le_abs x).2 hx
    have hfar : ∀ {z : Fin 3 → ℝ}, (1 ≤ |z 0| ∨ 1 ≤ |z 1|) → coreWeight (z 0 ^ 2 + z 1 ^ 2) = 0 :=
      fun {z} hz => coreWeight_of_le (by
        rcases hz with hz | hz
        · linarith [hsq hz, sq_nonneg (z 1)]
        · linarith [hsq hz, sq_nonneg (z 0)])
    rcases h 0 with h₀ | ⟨h₀, h₀'⟩
    · rcases h 1 with h₁ | ⟨h₁, h₁'⟩
      · have h₂ : coreWeight (z 2 ^ 2) * z 2 = coreWeight (z' 2 ^ 2) * z' 2 := by
          rcases h 2 with h₂ | ⟨h₂, h₂'⟩
          · rw [h₂]
          · rw [coreWeight_of_le (by linarith [hsq h₂]), coreWeight_of_le (by linarith [hsq h₂']),
              zero_mul, zero_mul]
        simp only [h₀, h₁, h₂]
      · simp only [hfar (Or.inr h₁), hfar (Or.inr h₁'), zero_smul]
    · simp only [hfar (Or.inl h₀), hfar (Or.inl h₀'), zero_smul]

end Supplements
