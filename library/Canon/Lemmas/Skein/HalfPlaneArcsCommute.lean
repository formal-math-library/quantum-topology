/-
Two arcs of the half-plane that end at one marked point: in the skein algebra of the marked
surface the classes of their lifts commute up to the factor `q`.
-/
import Canon.Lemmas.Skein.HalfPlaneGraphArcs
import Canon.Lemmas.Skein.HalfPlaneMirrorCrossing
import Canon.Lemmas.Skein.MullerAlgebra

/-!
# Two arcs ending at one marked point commute up to `q`

Let the near arc and the far arc be the two arcs of the closed half-plane of
`Skein.HalfPlaneCrossing.nearArc` and `Skein.HalfPlaneCrossing.farArc`: the first joins the
boundary points `(0, -8)` and `(0, 9)`, the second joins `(0, -10)` and `(0, 9)` and passes
outside the first, and they meet only in their common end point `(0, 9)`.

Stacking the near arc above the far arc gives the `0`-smoothing of the crossing of
`Skein.HalfPlaneCrossing.crossingTangle`.  Stacking the far arc above the near arc gives, after
an isotopy of each arc by itself, the mirrored crossing
`Skein.HalfPlaneCrossing.mirrorTangle`, whose skein relation has the `0`-smoothing and a tangle
with a trivial arc on the right-hand side.  Hence the two products of the classes of the arcs
differ by the factor `q`.

## Main statements

* `Skein.HalfPlaneCrossing.mk_nearArc_mul_mk_farArc`: the product of the class of the near arc
  and the class of the far arc is `q` times their product in the other order.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.HalfPlaneCrossing

open HalfPlaneBand

variable {Z : Set (EuclideanHalfSpace 2)} {L : Type*}

/-! ### The two products -/

section Commute

variable (hZ : pt 0 (-8) ∈ Z ∧ pt 0 9 ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)

include hZ in
/-- The lower ribbon of the mirrored crossing is a boundary tangle by itself. -/
theorem isTangleParam_mirrorLow :
    IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand (fun w => Real.exp w) (fun w => w) (fun w => -hill w - w)
        (-8) 9) := by
  refine isTangleParam_graphRibbon Real.contDiff_exp (fun _ => Real.exp_pos _)
    (contDiff_hill.neg.sub contDiff_id) (by norm_num) ?_ ⟨hZ.1, hZ.2.1⟩
  rw [hill_of_one_le (x := -8) (by norm_num), hill_of_one_le (x := 9) (by norm_num)]
  norm_num

include hZ in
/-- The upper ribbon of the mirrored crossing is a boundary tangle by itself. -/
theorem isTangleParam_mirrorHigh :
    IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand (fun w => Real.exp (-w)) (fun w => w) (fun w => hill w + w)
        (-10) 9) := by
  refine isTangleParam_graphRibbon (Real.contDiff_exp.comp contDiff_neg)
    (fun _ => Real.exp_pos _) (contDiff_hill.add contDiff_id) (by norm_num) ?_
    ⟨hZ.2.2.1, hZ.2.2.2⟩
  rw [hill_of_one_le (x := -10) (by norm_num), hill_of_one_le (x := 9) (by norm_num)]
  norm_num

/-- The upper ribbon of the mirrored crossing stacked above its lower ribbon is isotopic to the
mirrored crossing. -/
theorem stack_mirror_isotopic
    (hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable) :
    ((arcTangle (isTangleParam_mirrorHigh hZ) () ()).stack
      (arcTangle (isTangleParam_mirrorLow hZ) () ())).IsotopicB
      (mirrorTangle le_rfl half_lt_abs_nine_sub_ten hZ () () () ()) := by
  have hhigh : (arcTangle (isTangleParam_mirrorHigh hZ) () ()).1.1 = mirrorHigh := by
    rw [arcTangle_bands, mirrorHigh,
      image_ribbonBand (fun w => (Real.exp_pos _).le) (by norm_num)]
  have hlow : (arcTangle (isTangleParam_mirrorLow hZ) () ()).1.1 = mirrorLow 9 := by
    rw [arcTangle_bands, mirrorLow,
      image_ribbonBand (fun w => (Real.exp_pos _).le) (by norm_num)]
  refine StatedTangle.stack_isotopic_union ?_ ?_ ?_
  · intro p hp q hq hpq
    rw [hhigh] at hp
    rw [hlow] at hq
    obtain ⟨w, hw, h0, h1, h2⟩ := mem_mirrorHigh.1 hp
    obtain ⟨w', hw', h0', h1', h2'⟩ := mem_mirrorLow.1 hq
    have hww : w = w' := by rw [← h1, ← h1', hpq]
    subst hww
    have e0 : Real.exp (-w) * cut (-10) 9 w = Real.exp w * cut (-8) 9 w := by
      rw [← h0, ← h0', hpq]
    have h4 := abs_le.1 h2
    have h4' := abs_le.1 h2'
    rcases lt_trichotomy w 0 with hlt | rfl | hgt
    · exfalso
      rw [cut_eq_one (p := -10) (by linarith [hw'.1]) (by linarith), mul_one] at e0
      have h5 : Real.exp w * cut (-8) 9 w ≤ Real.exp w :=
        mul_le_of_le_one_right (Real.exp_pos _).le (cut_le_one _ _ _)
      have h6 : Real.exp w < 1 := Real.exp_lt_one_iff.2 hlt
      have h7 : 1 < Real.exp (-w) := Real.one_lt_exp_iff.2 (by linarith)
      linarith
    · rw [hill_zero] at h4 h4'
      linarith
    · rcases le_or_gt w 8 with h8 | h8
      · exfalso
        rw [cut_eq_one (p := -8) (by linarith) (by linarith), mul_one] at e0
        have h5 : Real.exp (-w) * cut (-10) 9 w ≤ Real.exp (-w) :=
          mul_le_of_le_one_right (Real.exp_pos _).le (cut_le_one _ _ _)
        have h6 : Real.exp (-w) < 1 := Real.exp_lt_one_iff.2 (by linarith)
        have h7 : 1 < Real.exp w := Real.one_lt_exp_iff.2 hgt
        linarith
      · rw [hill_of_ge (by linarith)] at h4 h4'
        linarith
  · intro p hp q hq hpb hqb hcomp
    rw [hhigh] at hp
    rw [hlow] at hq
    obtain ⟨w, hw, h0, h1, h2⟩ := mem_mirrorHigh.1 hp
    obtain ⟨w', hw', h0', h1', h2'⟩ := mem_mirrorLow.1 hq
    obtain ⟨hwe, hp1⟩ := eq_pt_of_mem_boundary (X := fun w => Real.exp (-w)) (Y := fun w => w)
      (fun _ => Real.exp_pos _) hw h0 h1 hpb
    obtain ⟨hwe', hq1⟩ := eq_pt_of_mem_boundary (X := fun w => Real.exp w) (Y := fun w => w)
      (fun _ => Real.exp_pos _) hw' h0' h1' hqb
    rw [hp1, hq1] at hcomp
    have hZ' : pt 0 w' ∈ Z := by
      rcases hwe' with rfl | rfl
      · exact hZ.1
      · exact hZ.2.1
    have hww : w = w' := eq_of_connectedComponentIn_pt_eq hZc hZ' hcomp
    subst hww
    have h9 : w = 9 := by
      rcases hwe with h | h
      · rcases hwe' with h' | h'
        · rw [h] at h'
          norm_num at h'
        · exact h'
      · exact h
    subst h9
    have h4 := abs_le.1 h2
    have h4' := abs_le.1 h2'
    rw [hill_of_one_le (x := 9) (by norm_num)] at h4 h4'
    linarith
  · have hU := pairTangle_eq_union (Z := Z)
      (X := ![fun w => Real.exp w, fun w => Real.exp (-w)])
      (Y := ![fun w => w, fun w => w]) (H := ![fun w => -hill w - w, fun w => hill w + w])
      (p := ![-8, -10]) (q := ![9, 9])
      ![fun b => bif b then () else (), fun b => bif b then () else ()]
      (isTangleParam_mirror le_rfl half_lt_abs_nine_sub_ten hZ) (isTangleParam_mirrorLow hZ)
      (isTangleParam_mirrorHigh hZ)
    exact hU.trans (Prod.ext (union_comm _ _) (funext fun l => union_comm _ _))

variable (hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable)

include hZc in
/-- The near arc has the isotopy class of the lower ribbon of the mirrored crossing: the graph
is moved, and then the heights are changed. -/
theorem class_nearArc_eq :
    (Quot.mk _ (nearArc hZ) : StatedTangle.Class (𝓡∂ 2) Z Unit) =
      Quot.mk _ (arcTangle (isTangleParam_mirrorLow hZ) () ()) := by
  have h1 := isotopic_arcTangle_graphRibbon (Z := Z) (X₀ := fun w => Real.exp (-smoothAbs w))
    (X₁ := fun w => Real.exp w) (H := fun w => smoothAbs w) (p := -8) (q := 9)
    (Real.contDiff_exp.comp contDiff_smoothAbs.neg) (fun _ => Real.exp_pos _)
    Real.contDiff_exp (fun _ => Real.exp_pos _) contDiff_smoothAbs (by norm_num)
    half_lt_abs_near ⟨hZ.1, hZ.2.1⟩ () ()
  exact (Quot.sound h1).trans (class_arcTangle_graphRibbon_eq hZc (by norm_num) _ _ () ())

include hZc in
/-- The far arc has the isotopy class of the upper ribbon of the mirrored crossing. -/
theorem class_farArc_eq :
    (Quot.mk _ (farArc hZ) : StatedTangle.Class (𝓡∂ 2) Z Unit) =
      Quot.mk _ (arcTangle (isTangleParam_mirrorHigh hZ) () ()) := by
  have h1 := isotopic_arcTangle_graphRibbon (Z := Z) (X₀ := fun w => Real.exp (smoothAbs w))
    (X₁ := fun w => Real.exp (-w)) (H := fun w => -smoothAbs w) (p := -10) (q := 9)
    (Real.contDiff_exp.comp contDiff_smoothAbs) (fun _ => Real.exp_pos _)
    (Real.contDiff_exp.comp contDiff_neg) (fun _ => Real.exp_pos _) contDiff_smoothAbs.neg
    (by norm_num) half_lt_abs_far ⟨hZ.2.2.1, hZ.2.2.2⟩ () ()
  exact (Quot.sound h1).trans (class_arcTangle_graphRibbon_eq hZc (by norm_num) _ _ () ())

include hZc in
/-- **Two arcs that end at one marked point commute up to `q`.**  In the skein algebra of the
half-plane with marked points `Z` on its boundary line, among them `(0, -10)`, `(0, -8)` and
`(0, 9)`, the class of the near arc, from `(0, -8)` to `(0, 9)`, times the class of the far arc,
from `(0, -10)` to `(0, 9)`, is `q` times their product in the other order. -/
theorem mk_nearArc_mul_mk_farArc (R : Type*) [CommRing R] (q : Rˣ) :
    MullerSkein.mk halfPlaneOrientation Z R q (nearArc hZ) *
        MullerSkein.mk halfPlaneOrientation Z R q (farArc hZ) =
      (q : R) • (MullerSkein.mk halfPlaneOrientation Z R q (farArc hZ) *
        MullerSkein.mk halfPlaneOrientation Z R q (nearArc hZ)) := by
  have hA : MullerSkein.mk halfPlaneOrientation Z R q (nearArc hZ) *
      MullerSkein.mk halfPlaneOrientation Z R q (farArc hZ) =
      MullerSkein.mk halfPlaneOrientation Z R q
        (zeroTangle le_rfl half_lt_abs_nine_sub_ten hZ () () () ()) := by
    rw [MullerSkein.mk_mul_mk]
    exact MullerSkein.mk_eq_of_isotopic _ _ _ _ (stack_nearArc_farArc_isotopic hZ)
  have hn : MullerSkein.mk halfPlaneOrientation Z R q (nearArc hZ) =
      MullerSkein.mk halfPlaneOrientation Z R q (arcTangle (isTangleParam_mirrorLow hZ) () ()) := by
    unfold MullerSkein.mk
    rw [class_nearArc_eq hZ hZc]
  have hf : MullerSkein.mk halfPlaneOrientation Z R q (farArc hZ) =
      MullerSkein.mk halfPlaneOrientation Z R q
        (arcTangle (isTangleParam_mirrorHigh hZ) () ()) := by
    unfold MullerSkein.mk
    rw [class_farArc_eq hZ hZc]
  have hB : MullerSkein.mk halfPlaneOrientation Z R q (farArc hZ) *
      MullerSkein.mk halfPlaneOrientation Z R q (nearArc hZ) =
      MullerSkein.mk halfPlaneOrientation Z R q
        (mirrorTangle le_rfl half_lt_abs_nine_sub_ten hZ () () () ()) := by
    rw [hf, hn, MullerSkein.mk_mul_mk]
    exact MullerSkein.mk_eq_of_isotopic _ _ _ _ (stack_mirror_isotopic hZ hZc)
  have hC := MullerSkein.mk_skein halfPlaneOrientation Z R q
    (isSkeinTriple_mirrorTangle le_rfl half_lt_abs_nine_sub_ten hZ () () () ())
  have hD : MullerSkein.mk halfPlaneOrientation Z R q
      (inftyTangle le_rfl half_lt_abs_nine_sub_ten hZ () () () ()) = 0 :=
    MullerSkein.mk_contractibleArc _ _ R q (exists_inftyTangle_disc hZ () () () ())
  rw [hB, hC, hD, smul_zero, zero_add, ← hA, smul_smul, Units.mul_inv, one_smul]

end Commute

end Skein.HalfPlaneCrossing
