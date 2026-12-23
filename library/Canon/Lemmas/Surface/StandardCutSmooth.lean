/-
The cap of the standard surface is a smoothly parametrised disc.
-/
import Canon.Lemmas.Surface.StandardCut
import Canon.Lemmas.Surface.StandardSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The smooth cap of the standard surface

The parametrisation of the front cap of the standard surface, precomposed with a radial
diffeomorphism of the plane onto the disc of radius `3 / 2` that keeps the unit circle, is a
smooth parametrised plane of the surface whose open unit disc is the part cut off at
`x = level g`.

## Main results

* `Surface.StandardCut.exists_smoothCap`: the parametrisation.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardCut

open StandardModel

/-- The radial map of the plane onto the disc of radius `3 / 2` that keeps the unit circle. -/
def capShrink (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (3 / 2 / √(5 / 4 + ‖v‖ ^ 2)) • v

/-- The inverse of `capShrink` on the disc of radius `3 / 2`. -/
def capStretch (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (√(5 / 4) / √(9 / 4 - ‖u‖ ^ 2)) • u

/-- The norm of a shrunk vector. -/
theorem norm_capShrink_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖capShrink v‖ ^ 2 = 9 / 4 * ‖v‖ ^ 2 / (5 / 4 + ‖v‖ ^ 2) := by
  rw [capShrink, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by positivity)]
  ring

/-- The shrunk plane lies in the disc of radius `3 / 2`. -/
theorem norm_capShrink_lt (v : EuclideanSpace ℝ (Fin 2)) : ‖capShrink v‖ < 3 / 2 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [norm_capShrink_sq, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖v‖]

/-- The unit disc is kept. -/
theorem norm_capShrink_lt_one_iff (v : EuclideanSpace ℝ (Fin 2)) :
    ‖capShrink v‖ < 1 ↔ ‖v‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_capShrink_sq, div_lt_one (by positivity),
    ← sq_lt_one_iff₀ (norm_nonneg v)]
  constructor <;> intro h <;> linarith

/-- The unit circle is kept. -/
theorem norm_capShrink_eq_one_iff (v : EuclideanSpace ℝ (Fin 2)) :
    ‖capShrink v‖ = 1 ↔ ‖v‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_capShrink_sq,
    div_eq_one_iff_eq (by positivity),
    ← pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero]
  constructor <;> intro h <;> linarith

/-- Stretching undoes shrinking. -/
theorem capStretch_capShrink (v : EuclideanSpace ℝ (Fin 2)) : capStretch (capShrink v) = v := by
  have hd : (0 : ℝ) < 5 / 4 + ‖v‖ ^ 2 := by positivity
  have h : √(9 / 4 - ‖capShrink v‖ ^ 2) = 3 / 2 * √(5 / 4) / √(5 / 4 + ‖v‖ ^ 2) := by
    rw [Real.sqrt_eq_iff_eq_sq ?_ (by positivity), div_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt hd.le, norm_capShrink_sq]
    · field_simp
      ring
    · nlinarith [norm_capShrink_lt v, norm_nonneg (capShrink v)]
  rw [capStretch, h, capShrink, smul_smul]
  convert one_smul ℝ v using 2
  have h1 : (0 : ℝ) < √(5 / 4) := Real.sqrt_pos.2 (by norm_num)
  have h2 : (0 : ℝ) < √(5 / 4 + ‖v‖ ^ 2) := Real.sqrt_pos.2 hd
  generalize √(5 / 4) = a at h1 ⊢
  generalize √(5 / 4 + ‖v‖ ^ 2) = b at h2 ⊢
  field_simp

/-- Shrinking undoes stretching on the disc of radius `3 / 2`. -/
theorem capShrink_capStretch {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < 3 / 2) :
    capShrink (capStretch u) = u := by
  have hd : 0 < 9 / 4 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h : √(5 / 4 + ‖capStretch u‖ ^ 2) = 3 / 2 * √(5 / 4) / √(9 / 4 - ‖u‖ ^ 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt hd.le, capStretch, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hd.le]
    generalize ‖u‖ ^ 2 = s at hd ⊢
    generalize hT : 9 / 4 - s = T at hd ⊢
    obtain rfl : s = 9 / 4 - T := by linarith
    field_simp
    ring
  rw [capShrink, h, capStretch, smul_smul]
  convert one_smul ℝ u using 2
  have h1 : (0 : ℝ) < √(5 / 4) := Real.sqrt_pos.2 (by norm_num)
  have h2 : (0 : ℝ) < √(9 / 4 - ‖u‖ ^ 2) := Real.sqrt_pos.2 hd
  generalize √(5 / 4) = a at h1 ⊢
  generalize √(9 / 4 - ‖u‖ ^ 2) = b at h2 ⊢
  field_simp

/-- Shrinking is smooth. -/
theorem contDiff_capShrink : ContDiff ℝ ∞ capShrink := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => √(5 / 4 + ‖v‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v =>
      show (5 / 4 + ‖v‖ ^ 2 : ℝ) ≠ 0 by positivity
  exact ((contDiff_const (c := (3 / 2 : ℝ))).div h fun v => by positivity).smul contDiff_id

/-- Stretching is smooth on the disc of radius `3 / 2`. -/
theorem contDiffAt_capStretch {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < 3 / 2) :
    ContDiffAt ℝ ∞ capStretch u := by
  have hd : 0 < 9 / 4 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => √(9 / 4 - ‖v‖ ^ 2)) u :=
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hd.ne'
  exact ((contDiffAt_const (c := √(5 / 4 : ℝ))).div h
    (Real.sqrt_pos.2 hd).ne').smul contDiffAt_id

/-- The parametrisation of the cap is smooth on the disc of radius `3 / 2`. -/
theorem contDiffAt_capParam {g : ℕ} {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < 3 / 2) :
    ContDiffAt ℝ ∞ (capParam g) u := by
  have hx := lt_capParam_zero (g := g) hu
  simp only [capParam, point₃_zero] at hx
  have hD : 1 + capMass g u ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (capMass_nonneg g u)).ne'
  have hH := holes_pos hx.le (2 * param g * u 0 / (1 + capMass g u))
  have h0 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v 0) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v 1) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hm : ContDiffAt ℝ ∞ (capMass g) u := contDiffAt_const.mul ((h0.pow 2).add (h1.pow 2))
  have hX := (contDiffAt_const (c := (1 : ℝ)).sub hm).div (contDiffAt_const.add hm) hD
  have hY := ((contDiffAt_const (c := 2 * param g)).mul h0).div (contDiffAt_const.add hm) hD
  have hW := ((contDiffAt_const (c := 2 * param g)).mul h1).div (contDiffAt_const.add hm) hD
  have hHs : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) =>
      holes g ((1 - capMass g v) / (1 + capMass g v))
        (2 * param g * v 0 / (1 + capMass g v))) u := by
    unfold holes hole
    exact contDiffAt_prod fun i _ =>
      (((hX.sub contDiffAt_const).pow 2).add (hY.pow 2)).sub contDiffAt_const
  have hZ := hW.mul (hHs.sqrt hH.ne')
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  exacts [hX, hY, hZ]

/-- The chart of the cap is smooth right of the abscissa `1 - 9 t²`. -/
theorem contDiffAt_capChart {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : 1 - 9 * param g ^ 2 < q 0) : ContDiffAt ℝ ∞ (capChart g) q := by
  have hev : capChart g =ᶠ[nhds q] fun p => planePoint (p 1 / (param g * (1 + p 0)))
      (p 2 / √(holes g (p 0) (p 1)) / (param g * (1 + p 0))) := by
    filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous).mem_nhds
      hq] with p hp
    unfold capChart
    rw [max_eq_left (show 1 - 9 * param g ^ 2 ≤ p 0 from le_of_lt hp)]
  have hpos : 0 < 1 + q 0 := by
    have := nine_mul_param_sq_lt g
    linarith
  have hden : param g * (1 + q 0) ≠ 0 := (mul_pos (param_pos g) hpos).ne'
  have h : ∀ i, ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p i) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hd := (contDiffAt_const (c := param g)).mul ((contDiffAt_const (c := (1 : ℝ))).add (h 0))
  have hH : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => holes g (p 0) (p 1)) q := by
    unfold holes hole
    exact contDiffAt_prod fun i _ =>
      ((((h 0).sub contDiffAt_const).pow 2).add ((h 1).pow 2)).sub contDiffAt_const
  have hZ := ((h 2).div (hH.sqrt (holes_pos hq.le (q 1)).ne')
    (Real.sqrt_pos.2 (holes_pos hq.le (q 1))).ne').div hd hden
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  exacts [(h 1).div hd hden, hZ]

/-- **The smooth cap.**  A smooth parametrisation of an open part of the standard surface by the
whole plane carries the open unit disc onto the part `x > level g` and the unit circle onto the
section `x = level g`. -/
theorem exists_smoothCap (g : ℕ) :
    ∃ D : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (standard g) ∞,
      D.source = univ ∧
      D '' ball 0 1 = {q : standard g | level g < (q : EuclideanSpace ℝ (Fin 3)) 0} ∧
      D '' sphere 0 1 = {q : standard g | (q : EuclideanSpace ℝ (Fin 3)) 0 = level g} := by
  let f : EuclideanSpace ℝ (Fin 2) → standard g := fun v =>
    ⟨capParam g (capShrink v), (capParam_mem (norm_capShrink_lt v)).1⟩
  let T : Set (standard g) := {q | 1 - 9 * param g ^ 2 < (q : EuclideanSpace ℝ (Fin 3)) 0 ∧
    ‖capChart g q‖ < 3 / 2}
  have hfT : ∀ v, f v ∈ T := fun v => by
    refine ⟨lt_capParam_zero (norm_capShrink_lt v), ?_⟩
    show ‖capChart g (capParam g (capShrink v))‖ < 3 / 2
    rw [capChart_capParam (norm_capShrink_lt v)]
    exact norm_capShrink_lt v
  let D : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (standard g) ∞ :=
    { toFun := f
      invFun := fun q => capStretch (capChart g q)
      source := univ
      target := T
      map_source' := fun v _ => hfT v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => by
        show capStretch (capChart g (capParam g (capShrink v))) = v
        rw [capChart_capParam (norm_capShrink_lt v), capStretch_capShrink]
      right_inv' := fun q hq => Subtype.ext <| by
        show capParam g (capShrink (capStretch (capChart g q))) = q
        rw [capShrink_capStretch hq.2, capParam_capChart ⟨q.2, hq.1⟩]
      open_source := isOpen_univ
      open_target := (isOpen_lt continuous_const
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)).inter
        (isOpen_lt ((continuous_capChart g).comp continuous_subtype_val).norm continuous_const)
      contMDiffOn_toFun := (contMDiff_standard_of_comp_val g <| by
          rw [contMDiff_iff_contDiff, contDiff_iff_contDiffAt]
          exact fun v => (contDiffAt_capParam (norm_capShrink_lt v)).comp v
            contDiff_capShrink.contDiffAt).contMDiffOn
      contMDiffOn_invFun := fun q hq => ContMDiffAt.contMDiffWithinAt <| by
        have h := (contDiffAt_capStretch hq.2).comp _ (contDiffAt_capChart hq.1)
        exact h.contMDiffAt.comp q (contMDiff_standard_val g q) }
  have hinv : ∀ q : standard g, level g ≤ (q : EuclideanSpace ℝ (Fin 3)) 0 →
      ∃ v, f v = q := fun q hq => by
    obtain ⟨u, hu, he⟩ := (mem_image_capParam_closedBall_iff q.2).2 hq
    have hu' : ‖u‖ < 3 / 2 := by linarith [mem_closedBall_zero_iff.1 hu]
    exact ⟨capStretch u, Subtype.ext (by
      show capParam g (capShrink (capStretch u)) = q
      rw [capShrink_capStretch hu', he])⟩
  have hlt : ∀ v, level g < (f v : EuclideanSpace ℝ (Fin 3)) 0 ↔ ‖v‖ < 1 := fun v =>
    (level_lt_capParam_zero_iff g _).trans (norm_capShrink_lt_one_iff v)
  have heq : ∀ v, (f v : EuclideanSpace ℝ (Fin 3)) 0 = level g ↔ ‖v‖ = 1 := fun v => by
    have h1 := level_lt_capParam_zero_iff g (capShrink v)
    have h2 := level_le_capParam_zero_iff g (capShrink v)
    rw [← norm_capShrink_eq_one_iff]
    show capParam g (capShrink v) 0 = level g ↔ _
    constructor
    · intro h
      exact le_antisymm (h2.1 h.ge) (not_lt.1 fun h' => (h1.2 h').ne' h)
    · intro h
      exact le_antisymm (not_lt.1 fun h' => (h1.1 h').ne h) (h2.2 h.le)
  refine ⟨D, rfl, ?_, ?_⟩
  · refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact (hlt v).2 (mem_ball_zero_iff.1 hv)
    · obtain ⟨v, rfl⟩ := hinv q (le_of_lt hq)
      exact ⟨v, mem_ball_zero_iff.2 ((hlt v).1 hq), rfl⟩
  · refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact (heq v).2 (mem_sphere_zero_iff_norm.1 hv)
    · obtain ⟨v, rfl⟩ := hinv q (le_of_eq (Eq.symm hq))
      exact ⟨v, mem_sphere_zero_iff_norm.2 ((heq v).1 hq), rfl⟩

end Surface.StandardCut
