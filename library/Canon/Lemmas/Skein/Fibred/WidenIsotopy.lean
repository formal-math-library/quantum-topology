/-
Widening a thin flat strip of `ℝ³` by a compactly supported isotopy.
-/
import Canon.Lemmas.Skein.Fibred.CompactLinear
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Skein.Projections

/-!
# Widening isotopies of `ℝ³`

A thin flat strip of `ℝ³` along one coordinate axis, of half-width `κ`, is widened to the
half-width `1 / 4` by an ambient isotopy which moves one coordinate only.

* `Skein.Fibred.exists_widenProfile`: an increasing diffeomorphism of the line which multiplies
  by `1 / (4 κ)` on `[-κ, κ]` and is the identity outside `[-7 / 8, 7 / 8]`.
* `Skein.Fibred.widenMap`: the maps `q ↦ q + c s q • (g (q j) - q j) • e j`, for a cut-off
  `c = Skein.Fibred.widenCoeff` which does not depend on the coordinate `q j`;
  `Skein.Fibred.isCompactIsotopy_widenMap`: they form a compactly supported isotopy.
* `Skein.Fibred.exists_isCompactIsotopy_widen`: the widening isotopy with its properties: it
  fixes the plane `q j = 0`, fixes the surface on which the other strand of the standard
  crossing lies, preserves the standard ball and widens the strip.
* `Skein.Fibred.exists_isCompactIsotopy_widen_crossing`: the two widening isotopies of the
  strands of the standard crossing, composed.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open BallStandard

/-- The derivative of a function which passes from `f₁` to `f₂` by means of a cut-off `θ`. -/
theorem hasDerivAt_cutoff_blend {f₁ f₂ θ : ℝ → ℝ} {f₁' f₂' θ' y : ℝ} (h₁ : HasDerivAt f₁ f₁' y)
    (h₂ : HasDerivAt f₂ f₂' y) (hθ : HasDerivAt θ θ' y) :
    HasDerivAt (fun y => (1 - θ y) * f₁ y + θ y * f₂ y)
      ((1 - θ y) * f₁' + θ y * f₂' + θ' * (f₂ y - f₁ y)) y := by
  refine (((hθ.const_sub 1).mul h₁).add (hθ.mul h₂)).congr_deriv ?_
  ring

/-- **The widening profile.**  For `0 < κ ≤ 1/4` there is an increasing diffeomorphism of the
line which multiplies by `1 / (4 κ)` on `[-κ, κ]`, so that it maps this interval onto
`[-1/4, 1/4]`, and which is the identity outside `[-7/8, 7/8]`. -/
theorem exists_widenProfile {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧
      (∀ y, |y| ≤ κ → g y = y / (4 * κ)) ∧ ∀ y, 7 / 8 ≤ |y| → g y = y := by
  have hκκ : 0 < κ * κ := mul_pos hκ hκ
  set c : ℝ := 1 / (4 * κ) with hc
  have hcκ : c * κ = 1 / 4 := by
    rw [hc]
    field_simp
  have hc1 : 1 ≤ c := by
    rw [hc, le_div_iff₀ (by positivity)]
    linarith
  set A : ℝ := 1 / 2 - κ / 4 with hA
  have hA0 : 0 < A := by rw [hA]; linarith
  have hAle : A ≤ 1 / 2 := by rw [hA]; linarith
  -- the cut-offs: `θ₁` rises for `κ ≤ |y| ≤ 2 κ`, `θ₂` for `3/4 ≤ |y| ≤ 7/8`, and `sg` is the
  -- sign of `y` for `κ ≤ |y|`
  set θ₁ : ℝ → ℝ := fun y => Real.smoothTransition ((y * y - κ * κ) / (3 * (κ * κ))) with hθ₁
  set θ₂ : ℝ → ℝ := fun y => Real.smoothTransition ((y * y - 9 / 16) * (64 / 13)) with hθ₂
  set sg : ℝ → ℝ := fun y => 2 * Real.smoothTransition ((y + κ) / (2 * κ)) - 1 with hsg
  set U : ℝ → ℝ := fun y => y / 8 + A * sg y with hU
  set m : ℝ → ℝ := fun y => (1 - θ₂ y) * U y + θ₂ y * y with hm
  have hθ₁s : ContDiff ℝ ∞ θ₁ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hθ₂s : ContDiff ℝ ∞ θ₂ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hsgs : ContDiff ℝ ∞ sg :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const
  have hUs : ContDiff ℝ ∞ U := (contDiff_id.div_const 8).add (contDiff_const.mul hsgs)
  have hms : ContDiff ℝ ∞ m :=
    ((contDiff_const.sub hθ₂s).mul hUs).add (hθ₂s.mul contDiff_id)
  have hT := Real.deriv_smoothTransition_nonneg
  have hTd := Real.hasDerivAt_smoothTransition
  -- the values of the cut-offs
  have hθ₁0 : ∀ y, y * y ≤ κ * κ → θ₁ y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity))
  have hθ₁1 : ∀ y, 4 * (κ * κ) ≤ y * y → θ₁ y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hθ₂0 : ∀ y, y * y ≤ 9 / 16 → θ₂ y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hθ₂1 : ∀ y, 49 / 64 ≤ y * y → θ₂ y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le (by nlinarith)
  have hsg1 : ∀ y, κ ≤ y → sg y = 1 := fun y hy => by
    have : Real.smoothTransition ((y + κ) / (2 * κ)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    simp only [hsg, this]
    norm_num
  have hsg0 : ∀ y, y ≤ -κ → sg y = -1 := fun y hy => by
    have : Real.smoothTransition ((y + κ) / (2 * κ)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity))
    simp only [hsg, this]
    norm_num
  -- the derivatives of the cut-offs
  have hθ₁d : ∀ y, ∃ d, HasDerivAt θ₁ d y ∧ (0 < y → 0 ≤ d) ∧ (y < 0 → d ≤ 0) ∧
      (y * y < κ * κ → d = 0) ∧ (4 * (κ * κ) < y * y → d = 0) := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => (y * y - κ * κ) / (3 * (κ * κ)))
        ((1 * y + y * 1) / (3 * (κ * κ))) y :=
      (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).sub_const _).div_const _
    refine ⟨_, (hTd _).comp y h1, fun hy => mul_nonneg (hT _) (by positivity),
      fun hy => mul_nonpos_of_nonneg_of_nonpos (hT _)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), fun hy => ?_, fun hy => ?_⟩
    · rw [Real.deriv_smoothTransition_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
        zero_mul]
    · rw [Real.deriv_smoothTransition_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith),
        zero_mul]
  have hθ₂d : ∀ y, ∃ d, HasDerivAt θ₂ d y ∧ (0 < y → 0 ≤ d) ∧ (y < 0 → d ≤ 0) ∧
      (y * y < 9 / 16 → d = 0) := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => (y * y - 9 / 16) * (64 / 13))
        ((1 * y + y * 1) * (64 / 13)) y :=
      (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).sub_const _).mul_const _
    refine ⟨_, (hTd _).comp y h1, fun hy => mul_nonneg (hT _) (by positivity),
      fun hy => mul_nonpos_of_nonneg_of_nonpos (hT _) (by nlinarith), fun hy => ?_⟩
    rw [Real.deriv_smoothTransition_of_nonpos (by nlinarith), zero_mul]
  have hUd : ∀ y, ∃ d, HasDerivAt U d y ∧ 1 / 8 ≤ d := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => (y + κ) / (2 * κ)) (1 / (2 * κ)) y :=
      ((hasDerivAt_id' y).add_const κ).div_const _
    have h2 := (((hTd _).comp y h1).const_mul 2).sub_const 1
    refine ⟨_, ((hasDerivAt_id' y).div_const 8).add (h2.const_mul A), ?_⟩
    have : 0 ≤ A * (2 * (deriv Real.smoothTransition ((y + κ) / (2 * κ)) * (1 / (2 * κ)))) :=
      mul_nonneg hA0.le (mul_nonneg zero_le_two (mul_nonneg (hT _) (by positivity)))
    linarith
  have h01 : ∀ x, 0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hmd : ∀ y, ∃ d, HasDerivAt m d y ∧ 1 / 8 ≤ d := fun y => by
    obtain ⟨d₂, hd₂, hpos, hneg, hzero⟩ := hθ₂d y
    obtain ⟨dU, hdU, hdU'⟩ := hUd y
    refine ⟨_, hasDerivAt_cutoff_blend hdU (hasDerivAt_id' y) hd₂, ?_⟩
    have hs : 0 ≤ d₂ * (y - U y) := by
      rcases lt_or_ge (y * y) (9 / 16) with h | h
      · rw [hzero h, zero_mul]
      · rcases lt_trichotomy y 0 with hy | hy | hy
        · have hy' : y ≤ -(3 / 4) := by nlinarith
          have : y - U y ≤ 0 := by
            simp only [hU, hsg0 y (by linarith)]
            linarith
          exact mul_nonneg_of_nonpos_of_nonpos (hneg hy) this
        · rw [hy] at h
          norm_num at h
        · have hy' : 3 / 4 ≤ y := by nlinarith
          have : 0 ≤ y - U y := by
            simp only [hU, hsg1 y (by linarith)]
            linarith
          exact mul_nonneg (hpos hy) this
    have h0 := (h01 ((y * y - 9 / 16) * (64 / 13))).1
    have h1 := (h01 ((y * y - 9 / 16) * (64 / 13))).2
    have : 1 / 8 ≤ (1 - θ₂ y) * dU + θ₂ y * 1 := by
      have : 1 / 8 * (1 - θ₂ y) ≤ (1 - θ₂ y) * dU := by nlinarith
      nlinarith
    linarith
  refine ⟨fun y => (1 - θ₁ y) * (c * y) + θ₁ y * m y,
    ((contDiff_const.sub hθ₁s).mul (contDiff_const.mul contDiff_id)).add (hθ₁s.mul hms),
    fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨d₁, hd₁, hpos, hneg, hzero, hzero'⟩ := hθ₁d y
    obtain ⟨dm, hdm, hdm'⟩ := hmd y
    have hcd : HasDerivAt (fun y : ℝ => c * y) c y := by
      simpa using (hasDerivAt_id' y).const_mul c
    have hd := hasDerivAt_cutoff_blend hcd hdm hd₁
    rw [hd.deriv]
    have hs : 0 ≤ d₁ * (m y - c * y) := by
      rcases lt_or_ge (y * y) (κ * κ) with h | h
      · rw [hzero h, zero_mul]
      rcases lt_or_ge (4 * (κ * κ)) (y * y) with h' | h'
      · rw [hzero' h', zero_mul]
      have hmU : m y = U y := by
        simp only [hm, hθ₂0 y (by nlinarith)]
        ring
      rcases lt_trichotomy y 0 with hy | hy | hy
      · have hy1 : y ≤ -κ := by nlinarith
        have hy2 : -(2 * κ) ≤ y := by nlinarith
        have : m y - c * y ≤ 0 := by
          rw [hmU]
          simp only [hU, hsg0 y hy1]
          nlinarith
        exact mul_nonneg_of_nonpos_of_nonpos (hneg hy) this
      · rw [hy] at h
        nlinarith
      · have hy1 : κ ≤ y := by nlinarith
        have hy2 : y ≤ 2 * κ := by nlinarith
        have : 0 ≤ m y - c * y := by
          rw [hmU]
          simp only [hU, hsg1 y hy1]
          nlinarith
        exact mul_nonneg (hpos hy) this
    have h0 := (h01 ((y * y - κ * κ) / (3 * (κ * κ)))).1
    have h1 := (h01 ((y * y - κ * κ) / (3 * (κ * κ)))).2
    have : 1 / 8 ≤ (1 - θ₁ y) * c + θ₁ y * dm := by
      have : 1 / 8 * (1 - θ₁ y) ≤ (1 - θ₁ y) * c := by nlinarith
      nlinarith
    linarith
  · have : θ₁ y = 0 := hθ₁0 y (by nlinarith [abs_le.1 hy])
    simp only [this, hc]
    field_simp
    ring
  · have hyy : 49 / 64 ≤ y * y := by
      rw [← abs_mul_abs_self]
      nlinarith [abs_nonneg y]
    have h1 : θ₁ y = 1 := hθ₁1 y (by nlinarith)
    have h2 : θ₂ y = 1 := hθ₂1 y hyy
    simp only [h1, hm, h2]
    ring

/-- The cut-off of the widening isotopy at the time `s`: a function of the coordinates `q i`
and `q k` of the point `q` with values in `[0, 1]`.  It is `1` at the time `1` for `|q i| ≤ 3`
and `0 ≤ ε * q k ≤ 1`, and it vanishes at the time `0`, for `13 / 4 ≤ |q i|`, for
`ε * q k ≤ -hill (7 / 8)` and for `2 ≤ ε * q k`. -/
def widenCoeff (i k : Fin 3) (ε s : ℝ) (q : E3) : ℝ :=
  Real.smoothTransition s * Real.smoothTransition ((169 / 16 - q i * q i) * (16 / 25)) *
    (Real.smoothTransition ((ε * q k + hill (7 / 8)) / hill (7 / 8)) *
      Real.smoothTransition (2 - ε * q k))

/-- The coordinates of a point of `ℝ³` depend smoothly on a parameter and the point. -/
theorem contDiff_snd_apply (l : Fin 3) : ContDiff ℝ ∞ fun z : ℝ × E3 => z.2 l :=
  contDiff_euclidean.1 contDiff_snd l

/-- The cut-off of the widening isotopy is smooth in the time and the point. -/
theorem contDiff_widenCoeff (i k : Fin 3) (ε : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × E3 => widenCoeff i k ε z.1 z.2 := by
  have hi := contDiff_snd_apply i
  have hk := contDiff_snd_apply k
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((hT.comp contDiff_fst).mul
    (hT.comp (((contDiff_const.sub (hi.mul hi)).mul contDiff_const)))).mul
    ((hT.comp (((contDiff_const.mul hk).add contDiff_const).div_const _)).mul
      (hT.comp (contDiff_const.sub (contDiff_const.mul hk))))

/-- The cut-off of the widening isotopy is not negative. -/
theorem widenCoeff_nonneg (i k : Fin 3) (ε s : ℝ) (q : E3) : 0 ≤ widenCoeff i k ε s q :=
  mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))

/-- The cut-off of the widening isotopy is at most `1`. -/
theorem widenCoeff_le_one (i k : Fin 3) (ε s : ℝ) (q : E3) : widenCoeff i k ε s q ≤ 1 := by
  have h := fun x => Real.smoothTransition.nonneg x
  have h' := fun x => Real.smoothTransition.le_one x
  exact mul_le_one₀ (mul_le_one₀ (h' _) (h _) (h' _)) (mul_nonneg (h _) (h _))
    (mul_le_one₀ (h' _) (h _) (h' _))

/-- The cut-off of the widening isotopy depends on the coordinates `q i` and `q k` only. -/
theorem widenCoeff_congr {i k : Fin 3} (ε s : ℝ) {q q' : E3} (hi : q i = q' i)
    (hk : q k = q' k) : widenCoeff i k ε s q = widenCoeff i k ε s q' := by
  rw [widenCoeff, widenCoeff, hi, hk]

/-- The cut-off of the widening isotopy vanishes at the time `0`. -/
theorem widenCoeff_zero (i k : Fin 3) (ε : ℝ) (q : E3) : widenCoeff i k ε 0 q = 0 := by
  rw [widenCoeff, Real.smoothTransition.zero, zero_mul, zero_mul]

/-- The cut-off of the widening isotopy vanishes where `13 / 4 ≤ |q i|`. -/
theorem widenCoeff_of_le_abs (i k : Fin 3) (ε s : ℝ) {q : E3} (h : 13 / 4 ≤ |q i|) :
    widenCoeff i k ε s q = 0 := by
  have h1 : (169 / 16 - q i * q i) * (16 / 25) ≤ 0 := by
    have : 169 / 16 ≤ q i * q i := by
      rw [← abs_mul_abs_self]
      nlinarith
    linarith
  rw [widenCoeff, Real.smoothTransition.zero_of_nonpos h1, mul_zero, zero_mul]

/-- The cut-off of the widening isotopy vanishes where `ε * q k ≤ -hill (7 / 8)`. -/
theorem widenCoeff_of_le (i k : Fin 3) {ε : ℝ} (s : ℝ) {q : E3}
    (h : ε * q k ≤ -hill (7 / 8)) : widenCoeff i k ε s q = 0 := by
  have h0 : 0 < hill (7 / 8) := Real.smoothTransition.pos_of_pos (by norm_num)
  have h1 : (ε * q k + hill (7 / 8)) / hill (7 / 8) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le
  rw [widenCoeff, Real.smoothTransition.zero_of_nonpos h1, zero_mul, mul_zero]

/-- The cut-off of the widening isotopy vanishes where `2 ≤ ε * q k`. -/
theorem widenCoeff_of_two_le (i k : Fin 3) {ε : ℝ} (s : ℝ) {q : E3} (h : 2 ≤ ε * q k) :
    widenCoeff i k ε s q = 0 := by
  rw [widenCoeff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h), mul_zero, mul_zero]

/-- At the time `1` the cut-off of the widening isotopy is `1` where `|q i| ≤ 3` and
`0 ≤ ε * q k ≤ 1`. -/
theorem widenCoeff_one {i k : Fin 3} {ε : ℝ} {q : E3} (h1 : |q i| ≤ 3) (h2 : 0 ≤ ε * q k)
    (h3 : ε * q k ≤ 1) : widenCoeff i k ε 1 q = 1 := by
  have h0 : 0 < hill (7 / 8) := Real.smoothTransition.pos_of_pos (by norm_num)
  have e1 : 1 ≤ (169 / 16 - q i * q i) * (16 / 25) := by
    have : q i * q i ≤ 9 := by
      rw [← abs_mul_abs_self]
      nlinarith [abs_nonneg (q i)]
    linarith
  have e2 : 1 ≤ (ε * q k + hill (7 / 8)) / hill (7 / 8) := by
    rw [le_div_iff₀ h0]
    linarith
  rw [widenCoeff, Real.smoothTransition.one, Real.smoothTransition.one_of_one_le e1,
    Real.smoothTransition.one_of_one_le e2,
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 - ε * q k)]
  norm_num

/-- The widening map at the time `s`: it moves the coordinate `q j` of the point `q` towards
`g (q j)`, as far as the cut-off allows, and keeps the other coordinates. -/
def widenMap (i j k : Fin 3) (ε : ℝ) (g : ℝ → ℝ) (s : ℝ) (q : E3) : E3 :=
  q + (widenCoeff i k ε s q * (g (q j) - q j)) • EuclideanSpace.single j (1 : ℝ)

/-- The widening map keeps the coordinates other than `q j`. -/
theorem widenMap_apply_of_ne (i : Fin 3) {j : Fin 3} (k : Fin 3) (ε : ℝ) (g : ℝ → ℝ) (s : ℝ)
    (q : E3) {l : Fin 3} (hl : l ≠ j) : widenMap i j k ε g s q l = q l := by
  simp [widenMap, hl]

/-- The coordinate `q j` of the image of a point under the widening map. -/
theorem widenMap_apply_self (i j k : Fin 3) (ε : ℝ) (g : ℝ → ℝ) (s : ℝ) (q : E3) :
    widenMap i j k ε g s q j = q j + widenCoeff i k ε s q * (g (q j) - q j) := by
  simp [widenMap]

/-- The widening map fixes the points `q` with `g (q j) = q j`. -/
theorem widenMap_of_eq (i j k : Fin 3) (ε : ℝ) {g : ℝ → ℝ} (s : ℝ) {q : E3}
    (h : g (q j) = q j) : widenMap i j k ε g s q = q := by
  rw [widenMap, h, sub_self, mul_zero, zero_smul, add_zero]

/-- The widening map fixes the points where its cut-off vanishes. -/
theorem widenMap_of_coeff_eq_zero {i j k : Fin 3} {ε : ℝ} (g : ℝ → ℝ) {s : ℝ} {q : E3}
    (h : widenCoeff i k ε s q = 0) : widenMap i j k ε g s q = q := by
  rw [widenMap, h, zero_mul, zero_smul, add_zero]

/-- Three distinct indices exhaust `Fin 3`. -/
theorem fin_three_eq_or_eq_or_eq {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
  revert i j k l
  decide

/-- The blend of the identity and an increasing function is increasing. -/
theorem strictMono_add_mul_sub {g : ℝ → ℝ} (hg : StrictMono g) {c : ℝ} (h0 : 0 ≤ c)
    (h1 : c ≤ 1) : StrictMono fun y => y + c * (g y - y) := by
  intro x y hxy
  have h := hg hxy
  change x + c * (g x - x) < y + c * (g y - y)
  rcases le_or_gt (g y - g x) (y - x) with h' | h'
  · nlinarith
  · nlinarith

/-- The widening maps form a compactly supported isotopy, when `g` is an increasing
diffeomorphism of the line which is the identity outside `[-7 / 8, 7 / 8]`. -/
theorem isCompactIsotopy_widenMap {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {ε : ℝ} (hε : |ε| = 1) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y)
    (hgid : ∀ y, 7 / 8 ≤ |y| → g y = y) :
    IsCompactIsotopy (widenMap i j k ε g) (centredCube (13 / 4)) := by
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hc : ContDiff ℝ ∞ fun z : ℝ × E3 => widenCoeff i k ε z.1 z.2 * (g (z.2 j) - z.2 j) :=
    (contDiff_widenCoeff i k ε).mul ((hg.comp (contDiff_snd_apply j)).sub (contDiff_snd_apply j))
  have hline : ∀ (x : E3) (t : ℝ) (l : Fin 3), l ≠ j →
      (x + t • EuclideanSpace.single j (1 : ℝ)) l = x l := fun x t l hl => by
    simp [hl]
  refine isCompactIsotopy_of_injective ?_ ?_ ?_ ?_ (isCompact_centredCube (by norm_num)) ?_
  · exact contDiff_snd.add (hc.smul contDiff_const)
  · intro x
    exact widenMap_of_coeff_eq_zero g (widenCoeff_zero i k ε x)
  · intro s x y hxy
    have hl : ∀ l, l ≠ j → x l = y l := fun l hl => by
      rw [← widenMap_apply_of_ne i k ε g s x hl, hxy, widenMap_apply_of_ne i k ε g s y hl]
    have hcoef : widenCoeff i k ε s x = widenCoeff i k ε s y :=
      widenCoeff_congr ε s (hl i hij) (hl k hjk.symm)
    have hj : x j = y j := by
      have h := congrArg (fun q : E3 => q j) hxy
      simp only [widenMap_apply_self] at h
      rw [hcoef] at h
      exact (strictMono_add_mul_sub hmono (widenCoeff_nonneg i k ε s y)
        (widenCoeff_le_one i k ε s y)).injective h
    ext l
    by_cases hlj : l = j
    · rw [hlj, hj]
    · exact hl l hlj
  · intro s x
    set u : E3 := EuclideanSpace.single j (1 : ℝ) with hu
    set c : E3 → ℝ := fun q => widenCoeff i k ε s q * (g (q j) - q j) with hcdef
    have hcs : DifferentiableAt ℝ c x :=
      (hc.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ c).differentiable (by simp) x
    have hD : HasFDerivAt (widenMap i j k ε g s)
        (ContinuousLinearMap.id ℝ E3 + (fderiv ℝ c x).smulRight u) x :=
      (hasFDerivAt_id x).add (hcs.hasFDerivAt.smul_const u)
    have hgd : HasDerivAt g (deriv g (x j)) (x j) :=
      (hg.differentiable (by simp) (x j)).hasDerivAt
    -- the derivative of the coefficient along the line of direction `u`
    have hdu : fderiv ℝ c x u = widenCoeff i k ε s x * (deriv g (x j) - 1) := by
      have hl : HasDerivAt (fun τ : ℝ => x + τ • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
      have hc' : HasFDerivAt c (fderiv ℝ c x) (x + (0 : ℝ) • u) := by
        rw [zero_smul, add_zero]
        exact hcs.hasFDerivAt
      have h2 := hc'.comp_hasDerivAt (0 : ℝ) hl
      have hfun : (c ∘ fun τ : ℝ => x + τ • u) = fun τ : ℝ =>
          widenCoeff i k ε s x * (g (x j + τ) - (x j + τ)) := by
        funext τ
        have e : (x + τ • u) j = x j + τ := by simp [hu]
        simp only [Function.comp_apply, hcdef]
        rw [e, widenCoeff_congr ε s (hline x τ i hij) (hline x τ k hjk.symm)]
      rw [hfun] at h2
      have h3 : HasDerivAt (fun τ : ℝ => widenCoeff i k ε s x * (g (x j + τ) - (x j + τ)))
          (widenCoeff i k ε s x * (deriv g (x j) - 1)) 0 := by
        have h4 : HasDerivAt (fun τ : ℝ => x j + τ) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
        have h5 : HasDerivAt (fun τ : ℝ => g (x j + τ)) (deriv g (x j)) 0 := by
          have h6 : HasDerivAt g (deriv g (x j)) (x j + 0) := by
            rw [add_zero]
            exact hgd
          have h7 := h6.comp (0 : ℝ) h4
          rw [mul_one] at h7
          exact h7
        exact (h5.sub h4).const_mul _
      exact h2.unique h3
    rw [hD.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v + fderiv ℝ c x v • u = 0 := hv
    have hv2 : v = -(fderiv ℝ c x v) • u := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hv'
    have ha : fderiv ℝ c x v * (1 + widenCoeff i k ε s x * (deriv g (x j) - 1)) = 0 := by
      have h1 := congrArg (fderiv ℝ c x) hv2
      rw [map_smul, hdu, smul_eq_mul] at h1
      linarith
    have hd1 : 1 + widenCoeff i k ε s x * (deriv g (x j) - 1) ≠ 0 := by
      have h0 := widenCoeff_nonneg i k ε s x
      have h1 := widenCoeff_le_one i k ε s x
      have h2 := hg' (x j)
      rcases le_or_gt (widenCoeff i k ε s x) (1 / 2) with h | h
      · nlinarith
      · nlinarith
    rw [hv2, (mul_eq_zero.1 ha).resolve_right hd1, neg_zero, zero_smul]
  · intro s x hx
    have hx' : ∃ l, 13 / 4 < |x l| := by
      by_contra hcon
      exact hx fun l => not_lt.1 fun hl => hcon ⟨l, hl⟩
    obtain ⟨l, hl⟩ := hx'
    rcases fin_three_eq_or_eq_or_eq hij hik hjk l with rfl | rfl | rfl
    · exact widenMap_of_coeff_eq_zero g (widenCoeff_of_le_abs _ _ ε s hl.le)
    · exact widenMap_of_eq _ _ _ ε s (hgid _ (by linarith))
    · have habs : |ε * x l| = |x l| := by rw [abs_mul, hε, one_mul]
      rcases le_or_gt 0 (ε * x l) with h | h
      · rw [abs_of_nonneg h] at habs
        exact widenMap_of_coeff_eq_zero g (widenCoeff_of_two_le _ _ s (by linarith))
      · rw [abs_of_neg h] at habs
        have h1 : hill (7 / 8) ≤ 1 := Real.smoothTransition.le_one _
        exact widenMap_of_coeff_eq_zero g (widenCoeff_of_le _ _ s (by linarith))

/-- **Widening a thin flat strip of `ℝ³`.**  Let `i`, `j`, `k` be the three coordinates of
`ℝ³`, `ε = ±1` and `0 < κ ≤ 1 / 4`.  Some compactly supported isotopy `D` of `ℝ³` moves the
coordinate `q j` only, fixes the plane `q j = 0` and the surface `ε * q k = -hill (q j)`,
preserves the standard ball, and ends at a map which multiplies the coordinate `q j` by
`1 / (4 κ)` on the strip `|q i| ≤ 3`, `|q j| ≤ κ` of the surface `ε * q k = hill (q i)`: it
widens this strip to the half-width `1 / 4`. -/
theorem exists_isCompactIsotopy_widen {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {ε κ : ℝ} (hε : |ε| = 1) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) :
    ∃ D : ℝ → E3 → E3, IsCompactIsotopy D (centredCube (13 / 4)) ∧
      (∀ s q l, l ≠ j → D s q l = q l) ∧
      (∀ s q, q j = 0 → D s q = q) ∧
      (∀ s q, ε * q k = -hill (q j) → D s q = q) ∧
      (∀ s q, D s q ∈ standardBall ↔ q ∈ standardBall) ∧
      ∀ q, |q i| ≤ 3 → |q j| ≤ κ → ε * q k = hill (q i) → D 1 q j = q j / (4 * κ) := by
  obtain ⟨g, hg, hg', hgκ, hgid⟩ := exists_widenProfile hκ hκ'
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hg0 : g 0 = 0 := by
    have := hgκ 0 (by rw [abs_zero]; exact hκ.le)
    rwa [zero_div] at this
  refine ⟨widenMap i j k ε g, isCompactIsotopy_widenMap hij hik hjk hε hg hg' hgid,
    fun s q l hl => widenMap_apply_of_ne i k ε g s q hl, fun s q hq => ?_, fun s q hq => ?_,
    fun s q => ?_, fun q h1 h2 h3 => ?_⟩
  · exact widenMap_of_eq i j k ε s (by rw [hq, hg0])
  · rcases le_or_gt (7 / 8) |q j| with h | h
    · exact widenMap_of_eq i j k ε s (hgid _ h)
    · refine widenMap_of_coeff_eq_zero g (widenCoeff_of_le i k s ?_)
      rw [hq, neg_le_neg_iff]
      refine Real.smoothTransition.monotone ?_
      have : q j * q j ≤ 7 / 8 * (7 / 8) := by
        rw [← abs_mul_abs_self]
        nlinarith [abs_nonneg (q j)]
      linarith
  · have hm := strictMono_add_mul_sub hmono (widenCoeff_nonneg i k ε s q)
      (widenCoeff_le_one i k ε s q)
    have e3 : g 3 = 3 := hgid 3 (by rw [abs_of_pos] <;> norm_num)
    have e3' : g (-3) = -3 := hgid (-3) (by rw [abs_neg, abs_of_pos] <;> norm_num)
    have hj : |widenMap i j k ε g s q j| ≤ 3 ↔ |q j| ≤ 3 := by
      rw [widenMap_apply_self, abs_le, abs_le]
      have h1 := hm.le_iff_le (a := -3) (b := q j)
      have h2 := hm.le_iff_le (a := q j) (b := 3)
      simp only [e3, e3', sub_self, mul_zero, add_zero] at h1 h2
      rw [h1, h2]
    constructor
    · intro h l
      by_cases hl : l = j
      · rw [hl]
        exact hj.1 (h j)
      · rw [← widenMap_apply_of_ne i k ε g s q hl]
        exact h l
    · intro h l
      by_cases hl : l = j
      · rw [hl]
        exact hj.2 (h j)
      · rw [widenMap_apply_of_ne i k ε g s q hl]
        exact h l
  · rw [widenMap_apply_self, widenCoeff_one h1 (by rw [h3]; exact Real.smoothTransition.nonneg _)
      (by rw [h3]; exact Real.smoothTransition.le_one _), one_mul, add_sub_cancel, hgκ _ h2]

/-- **Widening the two thin strips of a crossing.**  For `0 < κ₁, κ₂ ≤ 1 / 4` some compactly
supported isotopy `C` of `ℝ³` fixes the two strands `x ↦ (x, 0, hill x)` and
`y ↦ (0, y, -hill y)` of the standard crossing, preserves the standard ball, and ends at a map
which widens the strip of half-width `κ₁` along the upper strand and the strip of half-width
`κ₂` along the lower strand to the half-width `1 / 4`, for `|x| ≤ 3` and `|y| ≤ 3`. -/
theorem exists_isCompactIsotopy_widen_crossing {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₁' : κ₁ ≤ 1 / 4)
    (hκ₂ : 0 < κ₂) (hκ₂' : κ₂ ≤ 1 / 4) :
    ∃ C : ℝ → E3 → E3, IsCompactIsotopy C (centredCube (13 / 4)) ∧
      (∀ u x, C u !₂[x, 0, hill x] = !₂[x, 0, hill x]) ∧
      (∀ u y, C u !₂[0, y, -hill y] = !₂[0, y, -hill y]) ∧
      (∀ u q, C u q ∈ standardBall ↔ q ∈ standardBall) ∧
      (∀ x y, |x| ≤ 3 → |y| ≤ κ₁ → C 1 !₂[x, y, hill x] = !₂[x, y / (4 * κ₁), hill x]) ∧
      ∀ x y, |x| ≤ κ₂ → |y| ≤ 3 → C 1 !₂[x, y, -hill y] = !₂[x / (4 * κ₂), y, -hill y] := by
  obtain ⟨D, hD, hDl, hD0, hDs, hDB, hD1⟩ :=
    exists_isCompactIsotopy_widen (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
      (ε := 1) abs_one hκ₁ hκ₁'
  obtain ⟨D', hD', hDl', hD0', hDs', hDB', hD1'⟩ :=
    exists_isCompactIsotopy_widen (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
      (ε := -1) (by rw [abs_neg, abs_one]) hκ₂ hκ₂'
  have hC := hD'.comp hD
  rw [union_self] at hC
  -- the first isotopy fixes the lower surface, the second one the upper surface
  have hlow : ∀ u (x y : ℝ), D u !₂[x, y, -hill y] = !₂[x, y, -hill y] := fun u x y =>
    hDs u _ (by simp)
  have hupp : ∀ u (x y : ℝ), D' u !₂[x, y, hill x] = !₂[x, y, hill x] := fun u x y =>
    hDs' u _ (by simp)
  refine ⟨_, hC, fun u x => ?_, fun u y => ?_, fun u q => (hDB' u _).trans (hDB u q),
    fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · change D' u (D u !₂[x, 0, hill x]) = _
    rw [hD0 u _ (by simp), hupp]
  · change D' u (D u !₂[0, y, -hill y]) = _
    rw [hlow, hD0' u _ (by simp)]
  · have e : D 1 !₂[x, y, hill x] = !₂[x, y / (4 * κ₁), hill x] := by
      ext l
      fin_cases l
      · simpa using hDl 1 !₂[x, y, hill x] 0 (by decide)
      · simpa using hD1 !₂[x, y, hill x] (by simpa using hx) (by simpa using hy) (by simp)
      · simpa using hDl 1 !₂[x, y, hill x] 2 (by decide)
    change D' 1 (D 1 !₂[x, y, hill x]) = _
    rw [e, hupp]
  · have e : D' 1 !₂[x, y, -hill y] = !₂[x / (4 * κ₂), y, -hill y] := by
      ext l
      fin_cases l
      · simpa using hD1' !₂[x, y, -hill y] (by simpa using hy) (by simpa using hx) (by simp)
      · simpa using hDl' 1 !₂[x, y, -hill y] 1 (by decide)
      · simpa using hDl' 1 !₂[x, y, -hill y] 2 (by decide)
    change D' 1 (D 1 !₂[x, y, -hill y]) = _
    rw [hlow, e]

end Skein.Fibred
