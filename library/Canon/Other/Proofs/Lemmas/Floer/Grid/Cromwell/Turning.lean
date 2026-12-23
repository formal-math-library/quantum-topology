import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Bending

/-!
# Turning the cylinder into the annulus

Round each circle the distance along the axis and the distance from it are turned into the row,
counted towards the centre, and the height, while the tilt of the angle is added.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.GridDiagram

variable {n : ℕ} (G : GridDiagram n) {κ : ℝ}

/-- The row coordinate at the stage `u` of the turn. -/
def turnRow (n : ℕ) (u y z : ℝ) : ℝ := (1 - u) * ((n : ℝ) - 1 - z) + u * y

/-- The height at the stage `u` of the turn. -/
def turnHeight (u y z : ℝ) : ℝ := (1 - u) * y + u * z

/-- The piece of a column at the stage `p.1` of the turn. -/
def turnedPiece (κ : ℝ) (i : Fin n) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  annularPoint n (G.annularX (p.1 * κ) i p.2)
    (turnRow n p.1 (G.annularY i p.2) (sin (2 * π * p.2)))
    (turnHeight p.1 (G.annularY i p.2) (sin (2 * π * p.2)))

theorem turnRow_lt {u y z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hy : y < n) (hz : z ∈ Icc (-1 : ℝ) 1) :
    turnRow n u y z < n + 1 := by
  simp only [turnRow]
  nlinarith [hu.1, hu.2, hz.1]

theorem annularPoint_add_int {n : ℕ} (hn : 0 < n) (x y z : ℝ) (k : ℤ) :
    annularPoint n (x + k * n) y z = annularPoint n x y z := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h : 2 * π * (x + k * n + 1 / 2) / n = 2 * π * (x + 1 / 2) / n + k * (2 * π) := by
    field_simp; ring
  simp only [annularPoint, h, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem contDiff_annularPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun p => annularPoint n (x p) (y p) (z p) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [annularPoint] <;> fun_prop

theorem hasDerivAt_annularPoint_eq_zero (hn : 0 < n) {x y z : ℝ → ℝ} {a b c f : ℝ}
    (hx : HasDerivAt x a f) (hy : HasDerivAt y b f) (hz : HasDerivAt z c f) (hyf : y f < n + 1)
    (h : HasDerivAt (fun t => annularPoint n (x t) (y t) (z t)) 0 f) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₀ := hasDerivAt_coord h 0
  have h₁ := hasDerivAt_coord h 1
  have h₂ := hasDerivAt_coord h 2
  simp only [annularPoint, Matrix.cons_val] at h₀ h₁ h₂
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨hb, ha⟩ := polar_velocity_eq_zero (hy.const_sub ((n : ℝ) + 1))
    (((hx.add_const (1 / 2)).const_mul (2 * π)).div_const (n : ℝ))
    (by linarith : (n : ℝ) + 1 - y f ≠ 0) h₀ h₁
  exact ⟨by simpa [pi_ne_zero, hn'] using ha, neg_eq_zero.1 hb, (h₂.unique hz).symm⟩

/-- A scaled small tilt keeps the angle increasing in a horizontal part. -/
theorem scaled_speed_pos (hk : IsSmallTilt κ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin n)
    {f : ℝ} (hf : f ∈ Ioo (1 / 2 : ℝ) 1) :
    0 < ((G.componentPerm i - i : Fin n) : ℕ) * deriv horizontalTime f +
      u * κ * (sin (2 * π * f) + cos (4 * π * f) / 2) := by
  have hd : (1 : ℝ) ≤ ((G.componentPerm i - i : Fin n) : ℕ) := by exact_mod_cast G.step_pos i
  have hq := deriv_horizontalTime_pos hf.1 hf.2
  have h := hk.speed_pos ⟨by linarith [hf.1], hf.2.le⟩
  rcases hu.1.eq_or_lt with rfl | hu₀
  · nlinarith
  · nlinarith [mul_pos hu₀ h, hu.2]

theorem annularX_scaled_strictMonoOn (hk : IsSmallTilt κ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (i : Fin n) : StrictMonoOn (G.annularX (u * κ) i) (Icc (1 / 2) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (G.annularX_contDiff i).continuous.continuousOn
    fun f hf => ?_
  rw [interior_Icc] at hf
  rw [(G.hasDerivAt_annularX _ i f).deriv]
  exact G.scaled_speed_pos hk hu i hf

theorem turnedPiece_injective (hk : IsSmallTilt κ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i j : Fin n}
    {f g : ℝ} (hf : f ∈ Ico (0 : ℝ) 1) (hg : g ∈ Ico (0 : ℝ) 1)
    (h : G.turnedPiece κ i (u, f) = G.turnedPiece κ j (u, g)) : i = j ∧ f = g := by
  have hc (k : Fin 3) := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) h
  obtain ⟨hrow, k, hx⟩ := annularPoint_shadow_eq G.pos
    (turnRow_lt hu (G.annularY_lt i f) ⟨neg_one_le_sin _, sin_le_one _⟩)
    (turnRow_lt hu (G.annularY_lt j g) ⟨neg_one_le_sin _, sin_le_one _⟩) (hc 0) (hc 1)
  have hh := hc 2
  simp only [turnedPiece, annularPoint, Matrix.cons_val, turnHeight] at hh
  simp only [turnRow] at hrow
  have hdet : 0 < (1 - u) ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hy : G.annularY i f = G.annularY j g :=
    mul_left_cancel₀ hdet.ne' (by linear_combination u * hrow + (1 - u) * hh)
  have hz : sin (2 * π * f) = sin (2 * π * g) :=
    mul_left_cancel₀ hdet.ne' (by linear_combination u * hh - (1 - u) * hrow)
  rcases le_or_gt f (1 / 2) with hf' | hf'
  · have hg' : g ≤ 1 / 2 :=
      (sin_nonneg_iff_of_mem hg).1 (hz ▸ (sin_nonneg_iff_of_mem hf).2 hf')
    rw [G.annularX_of_le_half i hf', G.annularX_of_le_half j hg'] at hx
    have bf := abs_lt.1 (abs_mul_annularTilt_lt (hk.mul_mem_Icc hu) f)
    have bg := abs_lt.1 (abs_mul_annularTilt_lt (hk.mul_mem_Icc hu) g)
    obtain ⟨rfl, -⟩ := column_eq_of_congr (abs_lt.2 ⟨by linarith, by linarith⟩) hx
    exact ⟨rfl, G.annularY_injOn i ⟨hf.1, hf'⟩ ⟨hg.1, hg'⟩ hy⟩
  · have hg' : 1 / 2 < g := by
      by_contra hc
      exact absurd ((sin_nonneg_iff_of_mem hf).1 (hz ▸ (sin_nonneg_iff_of_mem hg).2 (not_lt.1 hc)))
        hf'.not_ge
    rw [G.annularY_of_half_le i hf'.le, G.annularY_of_half_le j hg'.le, natCast_fin_inj,
      G.O.injective.eq_iff] at hy
    subst hy
    exact ⟨rfl, G.horizontal_eq_of_congr (hk.mul_mem_Icc hu)
      (G.annularX_scaled_strictMonoOn hk hu i) ⟨hf'.le, hf.2.le⟩ ⟨hg'.le, hg.2.le⟩ hx⟩

theorem turnedPiece_regular (hk : IsSmallTilt κ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin n)
    {f : ℝ} (hf : f ∈ Ico (0 : ℝ) 1) : deriv (fun t => G.turnedPiece κ i (u, t)) f ≠ 0 := by
  intro h
  have hY := G.hasDerivAt_annularY i f
  have hs := hasDerivAt_sin_two_pi_mul f
  have hrow := (((hs.const_sub ((n : ℝ) - 1)).const_mul (1 - u)).fun_add (hY.const_mul u))
  have hhgt := ((hY.const_mul (1 - u)).fun_add (hs.const_mul u))
  have hz : ContDiff ℝ ∞ fun t : ℝ => sin (2 * π * t) := by fun_prop
  have hd : DifferentiableAt ℝ (fun t => G.turnedPiece κ i (u, t)) f := by
    simp only [turnedPiece, turnRow, turnHeight]
    exact (contDiff_annularPoint (G.annularX_contDiff i)
      ((contDiff_const.mul (contDiff_const.sub hz)).add
        (contDiff_const.mul (G.annularY_contDiff i)))
      ((contDiff_const.mul (G.annularY_contDiff i)).add
        (contDiff_const.mul hz))).differentiable (by simp) f
  have h' := hd.hasDerivAt
  rw [h] at h'
  simp only [turnedPiece, turnRow, turnHeight] at h'
  have hlt := turnRow_lt hu (G.annularY_lt i f)
    (show sin (2 * π * f) ∈ Icc (-1 : ℝ) 1 from ⟨neg_one_le_sin _, sin_le_one _⟩)
  simp only [turnRow] at hlt
  obtain ⟨ha, hb, hc⟩ := hasDerivAt_annularPoint_eq_zero G.pos
    (G.hasDerivAt_annularX (u * κ) i f) hrow hhgt hlt h'
  have hdet : 0 < (1 - u) ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hy0 : deriv (G.annularY i) f = 0 :=
    (mul_eq_zero.1 (by linear_combination u * hb + (1 - u) * hc)).resolve_left hdet.ne'
  have hz0 : 2 * π * cos (2 * π * f) = 0 :=
    (mul_eq_zero.1 (by linear_combination u * hc - (1 - u) * hb)).resolve_left hdet.ne'
  rcases eq_or_eq_of_cos_two_pi_mul_eq_zero hf (by simpa [pi_ne_zero] using hz0) with rfl | rfl
  · exact G.deriv_annularY_quarter i hy0
  · exact (G.scaled_speed_pos hk hu i ⟨by norm_num, by norm_num⟩).ne' ha

theorem isUnitFamily_turnedPiece (hk : IsSmallTilt κ) : G.IsUnitFamily (G.turnedPiece κ)
    fun i p => annularPoint n ((G.componentPerm i : ℝ) + p.1 * κ * annularTilt p.2)
      (turnRow n p.1 (G.O i) (sin (2 * π * p.2)))
      (turnHeight p.1 (G.O i) (sin (2 * π * p.2))) where
  smooth i p _ := by
    have hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => G.annularY i p.2 :=
      (G.annularY_contDiff i).comp contDiff_snd
    have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => annularTilt p.2 :=
      annularTilt_contDiff.comp contDiff_snd
    have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => horizontalTime p.2 :=
      horizontalTime_contDiff.comp contDiff_snd
    refine (contDiff_annularPoint ?_ ?_ ?_).contDiffAt <;>
      simp only [annularX, turnRow, turnHeight] <;> fun_prop
  smooth_joint i p _ := by
    have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => annularTilt p.2 :=
      annularTilt_contDiff.comp contDiff_snd
    refine (contDiff_annularPoint (by fun_prop) ?_ ?_).contDiffAt <;>
      simp only [turnRow, turnHeight] <;> fun_prop
  after i u _ ε hε := by
    obtain ⟨-, k, hk'⟩ := (sub_val_eq_iff i (G.componentPerm i)).1 rfl
    have hk'' : (i : ℝ) + ((G.componentPerm i - i : Fin n) : ℕ) =
        G.componentPerm i + k * n := by exact_mod_cast hk'
    have hs : sin (2 * π * (1 + ε)) = sin (2 * π * ε) := by
      rw [show 2 * π * (1 + ε) = 2 * π * ε + 2 * π by ring, sin_add_two_pi]
    have hX : G.annularX (u * κ) i (1 + ε) =
        (G.componentPerm i : ℝ) + u * κ * annularTilt ε + k * n := by
      have hT : annularTilt (1 + ε) = annularTilt ε := by
        simpa [add_comm] using annularTilt_add_int ε 1
      rw [annularX, hT, horizontalTime_of_one_le (by linarith [hε.1] : 1 ≤ 1 + ε)]
      linarith
    simp only [turnedPiece, hX, hs,
      G.annularY_of_half_le i (by linarith [hε.1] : (1 / 2 : ℝ) ≤ 1 + ε),
      annularPoint_add_int G.pos]
  before i u _ ε hε := by
    simp only [turnedPiece, G.annularX_of_le_half _ (by linarith [hε.2] : ε ≤ 1 / 2),
      G.annularY_of_nonpos _ hε.2, X_componentPerm]
  injective u hu i j f hf g hg h := G.turnedPiece_injective hk hu hf hg h
  regular u hu i f hf := G.turnedPiece_regular hk hu i hf

/-- The end of the turn is the annular curve. -/
theorem unitCurve_turnedPiece (c : G.Component) (t : ℝ) :
    G.unitCurve (fun i f => G.turnedPiece κ i (1, f)) c t = G.annularCurve κ c t := by
  simp [unitCurve, turnedPiece, turnRow, turnHeight, annularCurve, annularStrand_eq]

end Canon.GridDiagram
