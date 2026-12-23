/-
The value of the returning arc of the half-plane in reflected position.
-/
import Canon.Lemmas.Skein.BoundaryKink.Triple
import Canon.Lemmas.Skein.HalfPlaneReturnArc
import Canon.Lemmas.Skein.MirrorArc
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.QuantumTrace.Trace

/-!
# The value of the reflected trivial arc

The standard trivial arc of the thickened half-plane has its higher end first along the boundary
line; the defining relations of the stated skein module give its class, a multiple of the class
of the empty tangle.  Its mirror image `Skein.mirrorTangle μ ν`, whose higher end comes last, is
not covered by a defining relation.  Its class is computed here from the kink at the boundary:
the kink slides to an arc in reflected position, and the skein relation at its crossing writes
its class as `r²` times the class of its `A`-smoothing, a trivial arc and a trivial loop, plus
`r⁻²` times the class of its `B`-smoothing, a trivial arc.  So the class of the reflected arc is
`(r² * (-(r⁴ + r⁻⁴)) + r⁻²) = -r⁶` times that of the standard trivial arc with the same states:
`-r⁵` for the states `(+, -)`, `r` for the states `(-, +)`, and `0` for equal states.

## Main statements

* `Skein.isVerticalArc_returnTangle`, `Skein.isVerticalArc_mirrorTangle`: the standard trivial
  arc and its mirror image are vertical arcs.
* `Skein.class_arcTangle_ribbonBand_eq_returnTangle`,
  `Skein.class_arcTangle_ribbonBand_eq_mirrorTangle`: the isotopy class of the tangle of one
  ribbon over a simple arc of the half-plane whose first end is the higher one.
* `Skein.StatedSkein.mk_kinkTangle`: the class of the kink.
* `Skein.StatedSkein.mk_mirrorTangle`: the class of the reflected trivial arc.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein

open HalfPlaneBand HalfPlaneCrossing BoundaryKink

section VerticalArcs

variable {L : Type*}

/-- The standard trivial arc is a vertical arc from the point over `(0, -1)` at the height `1` to
the point over `(0, 1)` at the height `0`. -/
theorem isVerticalArc_returnTangle (μ ν : L) :
    (returnTangle μ ν).IsVerticalArc (pt 0 (-1), 1) (pt 0 1, 0) μ ν := by
  have h := isVerticalArc_arcTangle_verticalBand (by norm_num) isTangleParam_returnArc
    (fun t _ t' _ e => by
      have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
      simp only [arch_val_one] at this
      linarith) μ ν
  have h1 : ((pt 0 (-1) : EuclideanHalfSpace 2), (1 : ℝ)) =
      (arch (fun t : ℝ => 2 * t - 1) 0, 1 + (0 - 1) * 0) := by
    rw [MarkedHalfPlane.arch_eq_pt]
    norm_num
  have h2 : ((pt 0 1 : EuclideanHalfSpace 2), (0 : ℝ)) =
      (arch (fun t : ℝ => 2 * t - 1) 1, 1 + (0 - 1) * 1) := by
    rw [MarkedHalfPlane.arch_eq_pt]
    norm_num
  rw [h1, h2]
  exact h

/-- The mirror image of the standard trivial arc is a vertical arc from the point over `(0, 1)`
at the height `1` to the point over `(0, -1)` at the height `0`. -/
theorem isVerticalArc_mirrorTangle (μ ν : L) :
    (mirrorTangle μ ν).IsVerticalArc (pt 0 1, 1) (pt 0 (-1), 0) μ ν := by
  have h := isVerticalArc_arcTangle_verticalBand (by norm_num) isTangleParam_mirrorArc
    (fun t _ t' _ e => by
      have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
      simp only [arch_val_one] at this
      linarith) μ ν
  have h1 : ((pt 0 1 : EuclideanHalfSpace 2), (1 : ℝ)) =
      (arch (fun t : ℝ => 1 - 2 * t) 0, 1 + (0 - 1) * 0) := by
    rw [MarkedHalfPlane.arch_eq_pt]
    norm_num
  have h2 : ((pt 0 (-1) : EuclideanHalfSpace 2), (0 : ℝ)) =
      (arch (fun t : ℝ => 1 - 2 * t) 1, 1 + (0 - 1) * 1) := by
    rw [MarkedHalfPlane.arch_eq_pt]
    norm_num
  rw [h1, h2]
  exact h

end VerticalArcs

section Classes

variable {X Y H : ℝ → ℝ} {p q : ℝ}
  (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
    (fun _ : Fin 1 => ribbonBand X Y H p q))

include h in
/-- The tangle of one ribbon over a simple arc of the half-plane whose first end is the higher
one and comes first along the boundary line is isotopic to the standard trivial arc with the
same states. -/
theorem class_arcTangle_ribbonBand_eq_returnTangle (hinj : InjOn (curve X Y p q) (Icc 0 1))
    (hH : H q < H p) (hY : Y p < Y q) (μ ν : ℤˣ) :
    (Quot.mk _ (arcTangle h μ ν) :
        StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ) =
      Quot.mk _ (returnTangle μ ν) := by
  refine StatedTangle.class_eq_of_returnArc_halfPlane μ ν _ _ _ _ _ _
    (isVerticalArc_arcTangle_verticalBand (by norm_num) h hinj μ ν)
    (isVerticalArc_returnTangle μ ν) ?_ ?_ (Or.inl ⟨?_, ?_⟩)
  · change H (param p q 1) < H (param p q 0)
    rw [param_one, param_zero]
    exact hH
  · change (0 : ℝ) < 1
    norm_num
  · change (curve X Y p q 0).val 1 < (curve X Y p q 1).val 1
    rw [curve_val_one, curve_val_one, param_zero, param_one]
    exact hY
  · change (pt 0 (-1)).val 1 < (pt 0 1).val 1
    rw [pt_val_one, pt_val_one]
    norm_num

include h in
/-- The tangle of one ribbon over a simple arc of the half-plane whose first end is the higher
one and comes last along the boundary line is isotopic to the mirror image of the standard
trivial arc with the same states. -/
theorem class_arcTangle_ribbonBand_eq_mirrorTangle (hinj : InjOn (curve X Y p q) (Icc 0 1))
    (hH : H q < H p) (hY : Y q < Y p) (μ ν : ℤˣ) :
    (Quot.mk _ (arcTangle h μ ν) :
        StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ) =
      Quot.mk _ (mirrorTangle μ ν) := by
  refine StatedTangle.class_eq_of_returnArc_halfPlane μ ν _ _ _ _ _ _
    (isVerticalArc_arcTangle_verticalBand (by norm_num) h hinj μ ν)
    (isVerticalArc_mirrorTangle μ ν) ?_ ?_ (Or.inr ⟨?_, ?_⟩)
  · change H (param p q 1) < H (param p q 0)
    rw [param_one, param_zero]
    exact hH
  · change (0 : ℝ) < 1
    norm_num
  · change (curve X Y p q 1).val 1 < (curve X Y p q 0).val 1
    rw [curve_val_one, curve_val_one, param_zero, param_one]
    exact hY
  · change (pt 0 (-1)).val 1 < (pt 0 1).val 1
    rw [pt_val_one, pt_val_one]
    norm_num

end Classes

namespace BoundaryKink

/-- The second coordinate of the point with cylinder coordinates `(a, b)` is positive for
`0 < b < 32`. -/
theorem cylY_pos (a : ℝ) {b : ℝ} (h0 : 0 < b) (h1 : b < 32) : 0 < cylY a b := by
  have hπ := pi_pos
  have hκ : 0 < π / 32 := by positivity
  have h2 : π / 32 * b < π / 32 * 32 := mul_lt_mul_of_pos_left h1 hκ
  exact mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))

/-- The arc of the `A`-smoothing of the kink is isotopic to the standard trivial arc. -/
theorem class_outTangle (μ ν : ℤˣ) :
    (Quot.mk _ (outTangle μ ν) :
        StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ) =
      Quot.mk _ (returnTangle μ ν) := by
  have hs1 : smoothAbs (-8) = 8 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have hs2 : smoothAbs 7 = 7 := smoothAbs_of_ge (by norm_num)
  refine class_arcTangle_ribbonBand_eq_returnTangle isTangleParam_outBand injOn_outCurve ?_ ?_ μ ν
  · rw [outH, outH, hs1, hs2]
    norm_num
  · have h1 := cylY_pos (-8) (b := 8) (by norm_num) (by norm_num)
    have h2 := cylY_pos (-7) (b := 7) (by norm_num) (by norm_num)
    have e : outY (-8) = -cylY (-8) 8 := by rw [outY, hs1, cylY_neg]
    rw [e, outY, hs2]
    linarith

/-- The arc of the `B`-smoothing of the kink is isotopic to the standard trivial arc. -/
theorem class_turnTangle (μ ν : ℤˣ) :
    (Quot.mk _ (turnTangle μ ν) :
        StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ) =
      Quot.mk _ (returnTangle μ ν) := by
  have hz1 : zag (-8) = -8 := zag_of_abs_le (abs_le.2 ⟨by norm_num, by norm_num⟩)
  have hz2 : zag 71 = -7 := by
    rw [zag_of_abs_sub_le (abs_le.2 ⟨by norm_num, by norm_num⟩)]
    norm_num
  have hb1 : turnB (-8) = -8 := by
    rw [turnB_eq_of_le (by norm_num), smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have hb2 : turnB 71 = 7 - 64 := by
    rw [turnB_eq_of_ge (by norm_num), smoothAbs_of_ge (by norm_num)]
    norm_num
  refine class_arcTangle_ribbonBand_eq_returnTangle isTangleParam_turnBand injOn_turnCurve ?_ ?_
    μ ν
  · rw [turnH, turnH, hz1, hz2]
    norm_num
  · have h1 := cylY_pos (-8) (b := 8) (by norm_num) (by norm_num)
    have h2 := cylY_pos (-7) (b := 7) (by norm_num) (by norm_num)
    have e : turnY (-8) = -cylY (-8) 8 := by rw [turnY, hz1, hb1, cylY_neg]
    rw [e, turnY, hz2, hb2, cylY_sub]
    linarith

/-- The last piece of the kink is isotopic to the mirror image of the standard trivial arc. -/
theorem class_kinkTangle_one (μ ν : ℤˣ) :
    (Quot.mk _ (kinkTangle (τ := 1) ⟨zero_le_one, le_rfl⟩ μ ν) :
        StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ) =
      Quot.mk _ (mirrorTangle μ ν) := by
  have hP : slideP 1 = 1 / 2 := by norm_num [slideP]
  have hQ : slideQ 1 = 63 := by norm_num [slideQ]
  have hz1 : zag (1 / 2) = 1 / 2 := zag_of_abs_le (abs_le.2 ⟨by norm_num, by norm_num⟩)
  have hz2 : zag 63 = 1 := by
    rw [zag_of_abs_sub_le (abs_le.2 ⟨by norm_num, by norm_num⟩)]
    norm_num
  refine class_arcTangle_ribbonBand_eq_mirrorTangle (isTangleParam_kinkBand ⟨zero_le_one, le_rfl⟩)
    injOn_kinkCurve_one ?_ ?_ μ ν
  · have h1 := hill_nonneg (1 / 2)
    have h2 : hill (63 - 64) = 0 := hill_of_one_le (by norm_num)
    rw [hP, hQ, kinkH_of_le (w := 1 / 2) (by norm_num), kinkH_of_ge (w := 63) (by norm_num),
      hz1, hz2, h2]
    linarith
  · have h1 := cylY_pos 1 (b := 1) (by norm_num) (by norm_num)
    have h2 := cylY_pos (1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    have e : kinkY 63 = -cylY 1 1 := by
      rw [kinkY, hz2, ← cylY_sub, ← cylY_neg]
      norm_num
    rw [hP, hQ, e, kinkY, hz1]
    linarith

end BoundaryKink

namespace StatedSkein

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The class of the kink at the boundary.**  The class of the kink is `-r⁶` times the class
of the standard trivial arc with the same states: the skein relation at its crossing, the value
`-(r⁴ + r⁻⁴)` of the trivial loop of the `A`-smoothing, and the two arcs of the smoothings,
which are trivial arcs, give `r² * (-(r⁴ + r⁻⁴)) + r⁻² = -r⁶`. -/
theorem mk_kinkTangle (μ ν : ℤˣ) :
    mk halfPlaneOrientation R r (kinkTangle (τ := 0) ⟨le_rfl, zero_le_one⟩ μ ν) =
      -(((r ^ 6 : Rˣ) : R) • mk halfPlaneOrientation R r (returnTangle μ ν)) := by
  have hO : mk halfPlaneOrientation R r (outTangle μ ν) =
      mk halfPlaneOrientation R r (returnTangle μ ν) := by
    unfold mk
    rw [class_outTangle]
  have hB : mk halfPlaneOrientation R r (turnTangle μ ν) =
      mk halfPlaneOrientation R r (returnTangle μ ν) := by
    unfold mk
    rw [class_turnTangle]
  have hA : mk halfPlaneOrientation R r (smoothingA μ ν) =
      mk halfPlaneOrientation R r (outTangle μ ν) * mk halfPlaneOrientation R r (loopTangle ℤˣ) := by
    rw [mk_mul_mk]
    exact (mk_eq_of_isotopic (isotopic_stack_smoothingA μ ν)).symm
  have hL : mk halfPlaneOrientation R r (loopTangle ℤˣ) =
      -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • (1 : StatedSkein halfPlaneOrientation R r)) :=
    mk_loopTangle R r
  have h1 : ((r ^ 2 : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (r ^ 2)
  have h6 : ((r ^ 6 : Rˣ) : R) = ((r ^ 2 : Rˣ) : R) ^ 3 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul]
  rw [mk_skein (isSkeinTriple_kinkTangle μ ν), hA, hO, hB, hL, mul_neg, mul_smul_comm, mul_one,
    smul_neg, smul_smul, ← neg_smul, ← add_smul, ← neg_smul, h6]
  congr 1
  linear_combination (-(((r ^ 2)⁻¹ : Rˣ) : R)) * h1

/-- **The value of the reflected trivial arc.**  The class of the mirror image of the standard
trivial arc of the half-plane, whose higher end, with the state `μ`, comes last along the
boundary line, is `-r⁵` times the class of the empty tangle for the states `(+, -)`, `r` times
it for the states `(-, +)`, and zero for equal states: the scalar of the Elementary Cases at the
unit `r⁻¹`. -/
theorem mk_mirrorTangle (μ ν : ℤˣ) :
    mk halfPlaneOrientation R r (mirrorTangle μ ν) =
      IsQuantumTrace.returnValue r⁻¹ μ ν •
        mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
  have h1 : mk halfPlaneOrientation R r (mirrorTangle μ ν) =
      mk halfPlaneOrientation R r (kinkTangle (τ := 0) ⟨le_rfl, zero_le_one⟩ μ ν) := by
    rw [mk_eq_of_isotopic (isotopic_kinkTangle μ ν)]
    unfold mk
    rw [class_kinkTangle_one]
  rw [h1, mk_kinkTangle]
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
  · rw [mk_returnTangle_eq_zero]
    simp [IsQuantumTrace.returnValue]
  · have e : IsQuantumTrace.returnValue (R := R) r⁻¹ 1 (-1) = -((r ^ 5 : Rˣ) : R) := by
      simp [IsQuantumTrace.returnValue]
    have h5 : r ^ 6 * r⁻¹ = r ^ 5 := by group
    rw [mk_returnTangle_pos_neg, smul_smul, ← neg_smul, e, ← Units.val_mul, h5]
  · have e : IsQuantumTrace.returnValue (R := R) r⁻¹ (-1) 1 = (r : R) := by
      simp [IsQuantumTrace.returnValue]
    have h5 : r ^ 6 * (r ^ 5)⁻¹ = r := by group
    rw [mk_returnTangle_neg_pos, smul_neg, neg_neg, smul_smul, e, ← Units.val_mul, h5]
  · rw [mk_returnTangle_eq_zero]
    simp [IsQuantumTrace.returnValue]

end StatedSkein

end Skein
