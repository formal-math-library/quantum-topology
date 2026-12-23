import Canon.Other.Proofs.Lemmas.Analysis.CoordinateShear
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingAxes
import Canon.Other.Proofs.Lemmas.Skein.Slide.SlideData

/-!
# The band at a crossing in coordinates

At height `z` the cube of the band over `p` with size `κ` is a rectangle about `p`, spanned by the
vectors `(1, k)` and `(k, -1)`, where `k` is the turn of the band, `1` at the top and `-1` at the
bottom. The upper line, pushed to its right, and the lower line, pushed to its left, are straight
in these coordinates, and a band moved diagonally by a little stays in a band slightly larger.

## Main results

* `Canon.BandAxes.crossingBand_eq_iff`: the coordinates.
* `Canon.BandAxes.exists_crossingBand_eq`: moved bands lie in larger ones.
-/

noncomputable section

open Set Function
open scoped Topology ContDiff

namespace Canon.BandAxes

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Skein.Slide

/-- The turn of the band at a crossing: `1` at its top and `-1` at its bottom. -/
def turn (x : ℝ) : ℝ := 1 - 2 * mix x

lemma turn_of_le {x : ℝ} (h : x ≤ -(1 / 2)) : turn x = 1 := by simp [turn, mix_of_le h]

lemma turn_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : turn x = -1 := by
  simp [turn, mix_of_ge h]
  norm_num

lemma abs_turn_le (x : ℝ) : |turn x| ≤ 1 := by
  have h0 : 0 ≤ mix x := Real.smoothTransition.nonneg _
  have h1 : mix x ≤ 1 := Real.smoothTransition.le_one _
  rw [turn, abs_le]
  constructor <;> linarith

lemma contDiff_turn : ContDiff ℝ ∞ turn := contDiff_const.sub (contDiff_const.mul contDiff_mix)

variable {p : ℝ × ℝ} {κ : ℝ}

/-- The band at a crossing in coordinates. -/
lemma crossingBand_apply (p : ℝ × ℝ) (κ : ℝ) (q : E3) :
    crossingBand p κ q = !₂[p.1 + κ * q 1 + turn (q 0) * (2 * κ / 5 * q 2),
      p.2 + turn (q 0) * (κ * q 1) - 2 * κ / 5 * q 2, -q 0] := by
  ext k
  fin_cases k <;>
    simp [crossingBand, crossing, chart, along, side, up, crossLeft, turn,
      crossProduct] <;> ring

/-- The points of the band by their coordinates in the rectangle at their height. -/
lemma crossingBand_eq_iff {q x : E3} :
    crossingBand p κ q = x ↔ q 0 = -x 2 ∧
      κ * q 1 = ((x 0 - p.1) + turn (-x 2) * (x 1 - p.2)) / (1 + turn (-x 2) ^ 2) ∧
      2 * κ / 5 * q 2 = (turn (-x 2) * (x 0 - p.1) - (x 1 - p.2)) / (1 + turn (-x 2) ^ 2) := by
  have hk : ∀ k : ℝ, (1 + k ^ 2) ≠ 0 := fun k => by positivity
  rw [crossingBand_apply]
  constructor
  · rintro rfl
    refine ⟨by simp, ?_, ?_⟩ <;> rw [eq_div_iff (hk _)] <;> simp <;> ring
  · rintro ⟨h0, h1, h2⟩
    rw [eq_div_iff (hk _)] at h1 h2
    have hx : x 2 = -q 0 := by linarith
    simp only [hx, neg_neg] at h1 h2
    ext k
    fin_cases k
    · show p.1 + κ * q 1 + turn (q 0) * (2 * κ / 5 * q 2) = x 0
      refine mul_right_cancel₀ (hk (turn (q 0))) ?_
      linear_combination h1 + turn (q 0) * h2
    · show p.2 + turn (q 0) * (κ * q 1) - 2 * κ / 5 * q 2 = x 1
      refine mul_right_cancel₀ (hk (turn (q 0))) ?_
      linear_combination turn (q 0) * h1 - h2
    · simp [hx]

/-- The band at a crossing depends smoothly on its place, size and argument. -/
lemma contDiff_crossingBand {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f g : P → ℝ} {h : P → ℝ} {γ : P → E3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun u => crossingBand (f u, g u) (h u) (γ u) := by
  have hq : ∀ k : Fin 3, ContDiff ℝ ∞ fun u => γ u k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hγ
  have hk := contDiff_turn.comp (hq 0)
  have ht := ((contDiff_const (c := (2 : ℝ))).mul hh).div_const 5 |>.mul (hq 2)
  simp only [crossingBand_apply]
  refine contDiff_piLp' _ fun k => ?_
  fin_cases k
  · exact (hf.add (hh.mul (hq 1))).add (hk.mul ht)
  · exact (hg.add (hk.mul (hh.mul (hq 1)))).sub ht
  · exact (hq 0).neg

/-- The scaling by `κ` in the last two coordinates. -/
private def flatScale (κ : ℝ) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 + (κ - 1) •
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single 1 (1 : ℝ)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 2 (1 : ℝ)))

private lemma crossingBand_eq_comp (p : ℝ × ℝ) (κ : ℝ) :
    crossingBand p κ = (crossing p).chart (1 / 2) ∘ flatScale (2 * κ) := by
  funext q
  show _ = (crossing p).chart (1 / 2) (flatScale (2 * κ) q)
  rw [crossingBand]
  congr 1
  ext k
  fin_cases k <;> simp [flatScale] <;> ring

/-- The band at a crossing is a chart. -/
theorem isBandChart_crossingBand (hκ : 0 < κ) : IsBandChart (crossingBand p κ) := by
  have h := (crossing p).isBandChart (κ := 1 / 2) (by norm_num) le_rfl
  have hi : Injective (flatScale (2 * κ)) := fun q q' e => by
    ext k
    have := congrArg (fun v : E3 => v k) e
    fin_cases k <;> simp [flatScale] at this ⊢
    exacts [this, mul_left_cancel₀ (by positivity : (2 * κ) ≠ 0) (by linarith),
      mul_left_cancel₀ (by positivity : (2 * κ) ≠ 0) (by linarith)]
  rw [crossingBand_eq_comp]
  refine ⟨h.smooth.comp (flatScale _).contDiff, h.injective.comp hi, fun q => ?_⟩
  rw [fderiv_comp q (h.smooth.differentiable (by simp) _) (flatScale _).differentiableAt,
    ContinuousLinearMap.fderiv]
  exact (h.deriv_injective _).comp hi

/-- The band at a crossing is positive. -/
theorem det_fderiv_crossingBand_pos (hκ : 0 < κ) (q : E3) :
    0 < (coordMatrix (fderiv ℝ (crossingBand p κ) q)).det := by
  rw [crossingBand_eq_comp, fderiv_comp q ((crossing p).contDiff_chart.differentiable (by simp) _)
    (flatScale _).differentiableAt, ContinuousLinearMap.fderiv, det_coordMatrix_comp]
  refine mul_pos ((crossing p).det_fderiv_chart_pos (by norm_num) le_rfl _) ?_
  rw [Matrix.det_fin_three]
  simp [coordMatrix, flatScale, hκ]

/-- The vertical vector of the band at a crossing. -/
theorem chartVertical_crossingBand (hκ : 0 < κ) (q : E3) :
    chartVertical (crossingBand p κ) q = (2 * κ / 5) • !₂[turn (q 0), -1, 0] := by
  have hd : HasDerivAt (fun t : ℝ => q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add q
  refine (((isBandChart_crossingBand hκ).smooth.differentiable (by simp)
    q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd (by simp)).unique ?_
  have he : (crossingBand p κ ∘ fun t : ℝ => q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      fun t => crossingBand p κ q + t • (2 * κ / 5) • (!₂[turn (q 0), -1, 0] : E3) := by
    funext t
    ext k
    fin_cases k <;> simp [crossingBand_apply] <;> ring
  rw [he]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    ((2 * κ / 5) • (!₂[turn (q 0), -1, 0] : E3))).const_add (crossingBand p κ q)

/-- The upper line and its pushes to the right in the band. -/
lemma crossingBand_upper (p : ℝ × ℝ) (κ : ℝ) {q : E3} (h : q 0 = -1) :
    crossingBand p κ q = !₂[p.1 + κ * q 1, p.2 + κ * q 1, 1] +
      (2 * κ / 5 * q 2) • !₂[1, -1, 0] := by
  rw [crossingBand_apply, h, turn_of_le (by norm_num)]
  ext k
  fin_cases k <;> simp <;> ring

/-- The lower line and its pushes to the left in the band. -/
lemma crossingBand_lower (p : ℝ × ℝ) (κ : ℝ) {q : E3} (h : q 0 = 1) :
    crossingBand p κ q = !₂[p.1 + κ * q 1, p.2 - κ * q 1, -1] +
      (2 * κ / 5 * q 2) • !₂[-1, -1, 0] := by
  rw [crossingBand_apply, h, turn_of_ge (by norm_num)]
  ext k
  fin_cases k <;> simp <;> ring

/-- A small band at a crossing lies near the vertical segment over its point. -/
lemma crossingBand_near (c : ℝ × ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {q : E3}
    (hq : q ∈ bandCube) :
    ‖(crossingBand c κ q 0, crossingBand c κ q 1) - c‖ ≤ 3 * κ ∧
      |crossingBand c κ q 2| ≤ 2 := by
  have hk := abs_turn_le (q 0)
  set k := turn (q 0)
  have h1 : |κ * q 1| ≤ κ * 2 := by
    rw [abs_mul, abs_of_nonneg hκ]; exact mul_le_mul_of_nonneg_left (hq 1) hκ
  have h2 : |2 * κ / 5 * q 2| ≤ 2 * κ / 5 * 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * κ / 5)]
    exact mul_le_mul_of_nonneg_left (hq 2) (by positivity)
  have a1 : |k * (κ * q 1)| ≤ κ * 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (κ * q 1)]
  have a2 : |k * (2 * κ / 5 * q 2)| ≤ 2 * κ / 5 * 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (2 * κ / 5 * q 2)]
  refine ⟨norm_prod_le_iff.2 ?_, by simpa [crossingBand_apply] using hq 0⟩
  rw [abs_le] at h1 h2 a1 a2
  simp [crossingBand_apply, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2, a1.1, a1.2, a2.1, a2.2]

/-- The cube of a band moved diagonally by `ε` lies in that of a band larger by `3 ε`. -/
theorem exists_crossingBand_eq (p : ℝ × ℝ) {κ κ' ε : ℝ} (hκ : 0 < κ) (hε : 0 ≤ ε)
    (h : κ + 3 * ε ≤ κ') {q : E3} (hq : q ∈ bandCube) :
    ∃ q' ∈ bandCube, q' 0 = q 0 ∧
      crossingBand p κ' q' = crossingBand (p.1 - ε, p.2 - ε) κ q := by
  have hκ' : 0 < κ' := by linarith
  set k := turn (q 0)
  have hk : |k| ≤ 1 := abs_turn_le _
  set a := (κ * q 1 - ε * ((1 + k) / (1 + k ^ 2))) / κ'
  set b := (2 * κ / 5 * q 2 + ε * ((1 - k) / (1 + k ^ 2))) / (2 * κ' / 5)
  have hb : ∀ {u : ℝ}, |u| ≤ 2 → |u / (1 + k ^ 2)| ≤ 2 := fun {u} hu => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + k ^ 2)]
    exact (div_le_self (abs_nonneg u) (by nlinarith [sq_nonneg k])).trans hu
  have hq' : ∀ i, -2 ≤ q i ∧ q i ≤ 2 := fun i => abs_le.1 (hq i)
  have h1 := abs_le.1 (hb (u := 1 + k) (by rw [abs_le]; constructor <;> linarith [abs_le.1 hk]))
  have h2 := abs_le.1 (hb (u := 1 - k) (by rw [abs_le]; constructor <;> linarith [abs_le.1 hk]))
  refine ⟨!₂[q 0, a, b], fun i => ?_, rfl, ?_⟩
  · fin_cases i
    · simpa using hq 0
    · show |a| ≤ 2
      rw [abs_div, abs_of_pos hκ', div_le_iff₀ hκ', abs_le]
      constructor <;> nlinarith [hq' 1]
    · show |b| ≤ 2
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * κ' / 5), div_le_iff₀ (by positivity),
        abs_le]
      constructor <;> nlinarith [hq' 2]
  · rw [crossingBand_apply, crossingBand_apply]
    have e1 : κ' * a = κ * q 1 - ε * ((1 + k) / (1 + k ^ 2)) := by
      simp only [a]
      field_simp
    have e2 : 2 * κ' / 5 * b = 2 * κ / 5 * q 2 + ε * ((1 - k) / (1 + k ^ 2)) := by
      simp only [b]
      field_simp
    have : (1 + k ^ 2) ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp [k, e1, e2]
      field_simp
      ring
    · simp [k, e1, e2]
      field_simp
      ring
    · simp

end Canon.BandAxes

end
