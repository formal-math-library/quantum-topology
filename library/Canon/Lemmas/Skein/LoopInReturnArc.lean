/-
A trivial loop drawn on the standard trivial arc of the thickened half-plane.
-/
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.VerticalTangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A trivial loop on the standard trivial arc

The ribbon of the standard trivial arc of the thickened half-plane (`Skein.returnTangle`) is a
rectangle, so it contains an annulus.  The map
`(u, v, w) ↦ (((1 - y²) / 4 · exp w, y), (1 - y) / 2 + v / 16)` with `y = arctan u / 16` carries
the plane `w = 0` into the surface of the ribbon, and the standard annulus onto an annulus inside
the ribbon, away from the boundary of the half-plane.

## Main definitions and statements

* `Skein.loopInReturnArc L`: this annulus as a stated tangle without ends.
* `Skein.loopInReturnArc_subset`: it lies on the standard trivial arc.
* `Skein.isPreconnected_returnTangle_bands`: the standard trivial arc is connected.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open HalfPlaneBand (halfPlaneBall)

/-- The change of coordinates of `ℝ³` whose composite with the coordinate ball `halfPlaneBall`
carries the plane `p 2 = 0` into the surface of the standard trivial arc. -/
def arcCoord (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.log ((1 - (Real.arctan (p 0) / 16) ^ 2) / 4) + p 2, Real.arctan (p 0) / 16,
    (1 - Real.arctan (p 0) / 16) / 2 + p 1 / 16]

/-- The function `arctan u / 16` has square less than `1`. -/
theorem sq_arctan_div_lt_one (u : ℝ) : (Real.arctan u / 16) ^ 2 < 1 := by
  have h1 := Real.arctan_lt_pi_div_two u
  have h2 := Real.neg_pi_div_two_lt_arctan u
  have h3 := Real.pi_le_four
  nlinarith

/-- The change of coordinates is smooth. -/
theorem contDiff_arcCoord : ContDiff ℝ ∞ arcCoord := by
  rw [contDiff_euclidean]
  intro i
  have ha : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.arctan (p 0) / 16 :=
    (Real.contDiff_arctan.comp (by fun_prop)).div_const 16
  fin_cases i
  · have hl : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
        Real.log ((1 - (Real.arctan (p 0) / 16) ^ 2) / 4) :=
      ((contDiff_const.sub (ha.pow 2)).div_const 4).log fun p => by
        have := sq_arctan_div_lt_one (p 0)
        linarith
    simpa [arcCoord] using hl.add (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3)))
  · simpa [arcCoord] using ha
  · simpa [arcCoord] using ((contDiff_const.sub ha).div_const 2).add
      ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))).div_const 16)

/-- A left inverse of `arcCoord`. -/
def arcCoordInv (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.tan (16 * q 1), 16 * (q 2 - (1 - q 1) / 2), q 0 - Real.log ((1 - q 1 ^ 2) / 4)]

/-- The map `arcCoordInv` is a left inverse of `arcCoord`. -/
theorem arcCoordInv_arcCoord (p : EuclideanSpace ℝ (Fin 3)) : arcCoordInv (arcCoord p) = p := by
  have h : 16 * (Real.arctan (p 0) / 16) = Real.arctan (p 0) := by ring
  ext i
  fin_cases i
  · simp [arcCoordInv, arcCoord, h, Real.tan_arctan]
  · simp [arcCoordInv, arcCoord]
    ring
  · simp [arcCoordInv, arcCoord]

/-- The differential of `arcCoord` is injective everywhere. -/
theorem injective_fderiv_arcCoord (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ arcCoord p) := by
  have h : 16 * (Real.arctan (p 0) / 16) = Real.arctan (p 0) := by ring
  have hd : DifferentiableAt ℝ arcCoordInv (arcCoord p) := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · have hc : Real.cos (16 * (arcCoord p) 1) ≠ 0 := by
        simp [arcCoord, h, (Real.cos_arctan_pos (p 0)).ne']
      change DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) => Real.tan (16 * q 1)) (arcCoord p)
      exact DifferentiableAt.fun_comp' (arcCoord p) (Real.differentiableAt_tan.2 hc) (by fun_prop)
    · change DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) => 16 * (q 2 - (1 - q 1) / 2)) (arcCoord p)
      fun_prop
    · have hc : (1 - (arcCoord p) 1 ^ 2) / 4 ≠ 0 := by
        have := sq_arctan_div_lt_one (p 0)
        simp [arcCoord]
        linarith
      change DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) => q 0 - Real.log ((1 - q 1 ^ 2) / 4)) (arcCoord p)
      fun_prop (disch := exact hc)
  have hc := fderiv_comp p hd (contDiff_arcCoord.differentiable (by simp) p)
  rw [show arcCoordInv ∘ arcCoord = id from funext arcCoordInv_arcCoord, fderiv_id] at hc
  intro v w hvw
  have hv := DFunLike.congr_fun hc v
  have hw := DFunLike.congr_fun hc w
  simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.comp_apply] at hv hw
  rw [hv, hw, hvw]

/-- The image of the standard annulus in the ribbon of the trivial arc is an embedded annulus of
the thickened half-plane. -/
theorem isBandFamily_loopInReturnArc :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun (_ : Fin 1) (p : ℝ × ℝ) => halfPlaneBall (arcCoord (tiltedBand 0 p))) := by
  have h1 : IsBandFamily (𝓡 3) (fun (_ : Fin 1) (p : ℝ × ℝ) => arcCoord (tiltedBand 0 p)) :=
    (isBandFamily_tiltedBand 0).comp_of_injOn (J := 𝓡 3) contDiff_arcCoord.contMDiff
      (Function.LeftInverse.injective arcCoordInv_arcCoord).injOn
      (fun x _ => by
        rw [mfderiv_eq_fderiv]
        exact injective_fderiv_arcCoord x)
      fun x _ => BoundarylessManifold.isInteriorPoint
  exact h1.comp_of_preserves HalfPlaneBand.isOrientedBall_halfPlaneBall.1
    HalfPlaneBand.injective_halfPlaneBall HalfPlaneBand.isOrientedBall_halfPlaneBall.2.1

variable (L : Type*)

/-- An annulus on the ribbon of the standard trivial arc, as a stated tangle without ends. -/
def loopInReturnArc :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  linkTangle _ L isBandFamily_loopInReturnArc

/-- The loop has no ends. -/
theorem loopInReturnArc_ends (l : L) : (loopInReturnArc L).1.2 l = ∅ := rfl

/-- The loop is not empty. -/
theorem loopInReturnArc_nonempty : (loopInReturnArc L).1.1.Nonempty :=
  ⟨_, 0, 0, 0, by simp, rfl⟩

/-- The loop is a compact set. -/
theorem isCompact_loopInReturnArc_bands : IsCompact (loopInReturnArc L).1.1 := by
  have h : (loopInReturnArc L).1.1 =
      (fun p : ℝ × ℝ => halfPlaneBall (arcCoord (tiltedBand 0 p))) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨(Int.fract s, t), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩
      obtain ⟨-, hper, -⟩ := isBandFamily_loopInReturnArc
      have h0 : Function.Periodic
          (fun s => halfPlaneBall (arcCoord (tiltedBand 0 (s, t)))) 1 := fun s => hper 0 s t
      have h1 := h0.int_mul ⌊s⌋ (Int.fract s)
      rw [mul_one, Int.fract_add_floor] at h1
      exact h1.symm
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨0, s, t, abs_le.2 ht, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image (isBandFamily_loopInReturnArc.1 0).continuous

/-- The loop lies on the standard trivial arc. -/
theorem loopInReturnArc_subset {L' : Type*} (μ ν : L') :
    (loopInReturnArc L).1.1 ⊆ (returnTangle μ ν).1.1 := by
  rintro x ⟨i, s, t, ht, rfl⟩
  have hr := one_le_tiltedBand_radius (a := 0) ht
  have hc := Real.abs_sin_le_one (2 * Real.pi * s)
  have h2 : |(3 / 2 + t / 2) * Real.sin (2 * Real.pi * s)| ≤ 2 := by
    rw [abs_mul]
    simp only [Real.cos_zero, mul_one] at hr
    rw [abs_le] at ht
    calc |3 / 2 + t / 2| * |Real.sin (2 * Real.pi * s)| ≤ 2 * 1 := by
          refine mul_le_mul ?_ hc (abs_nonneg _) (by norm_num)
          rw [abs_le]
          constructor <;> linarith
      _ = 2 := by norm_num
  rw [returnTangle_bands]
  set u := (3 / 2 + t / 2) * Real.cos (2 * Real.pi * s)
  set v := (3 / 2 + t / 2) * Real.sin (2 * Real.pi * s)
  have hy := sq_arctan_div_lt_one u
  have e : halfPlaneBall (arcCoord (tiltedBand 0 (s, t))) =
      (HalfPlaneBand.pt ((1 - (Real.arctan u / 16) ^ 2) / 4) (Real.arctan u / 16),
        (1 - Real.arctan u / 16) / 2 + v / 16) := by
    simp [HalfPlaneBand.halfPlaneBall, HalfPlaneBand.halfPlaneChart, arcCoord, tiltedBand, u, v,
      Real.exp_log (show 0 < (1 - (Real.arctan u / 16) ^ 2) / 4 by linarith)]
  rw [show (fun (_ : Fin 1) (p : ℝ × ℝ) => halfPlaneBall (arcCoord (tiltedBand 0 p))) i (s, t) =
    halfPlaneBall (arcCoord (tiltedBand 0 (s, t))) from rfl, e]
  constructor
  · rw [HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one, max_eq_left (by linarith)]
    ring
  · rw [HalfPlaneBand.pt_val_one]
    have h3 : |v / 16| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      linarith
    simpa using h3

/-- The standard trivial arc is a connected set. -/
theorem isPreconnected_returnTangle_bands {L' : Type*} (μ ν : L') :
    IsPreconnected (returnTangle μ ν).1.1 := by
  rw [returnTangle, arcTangle_bands]
  exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected.image _
    (isTangleParam_returnArc.1.2.1 0).continuousOn

end Skein
