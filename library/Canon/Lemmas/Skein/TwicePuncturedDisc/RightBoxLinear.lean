/-
Links over the box about the right hole pass through the shrinkings for the curves `Φ₁`, `Φ₃`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.BoxSqueeze
import Canon.Lemmas.Skein.TwicePuncturedDisc.CollarStack
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiOneShrink
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiThreeShrink

/-!
# Links next to the right hole and the curves `Φ₁`, `Φ₃`

The pushed-in curve `Φ₁` runs over a small ellipse about `(-7 / 2, 0)`, between the left hole
and the outer wall, and the pushed-in curve `Φ₃` over a thin upright ellipse about the origin,
between the two holes.  Neither comes near the right hole: the shrinkings that make room for the
two curves do not move the points of the plane in the box `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]`
about the right hole, and both ellipses stay to the left of the line `x = 5 / 8`.  So a framed
link over that box that is stacked above another framed link can be taken out of the shrunk copy
of the stack and put above everything, with the same class in the skein module.

The collar along which the link is raised comes from the squeeze of the plane into a slightly
larger box about the right hole; this squeeze is the one for the left hole, moved by the
translation by `(4, 0)`.

## Main definitions and results

* `Skein.TwicePuncturedDisc.rightBoxSqueeze`: the squeeze of the plane into the box
  `(5 / 8, 27 / 8) × (-11 / 8, 11 / 8)`, which fixes `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]`, is
  smooth and injective, has positive Jacobian determinant and maps the interior of the
  twice-punctured disc into itself.
* `Skein.TwicePuncturedDisc.rightBoxCollar`: the self-map of the thickened disc that it gives,
  which is smooth, injective and orientation-preserving.
* `Skein.TwicePuncturedDisc.mk_stack_phiThree_right_eq`,
  `Skein.TwicePuncturedDisc.mk_stack_phiOne_right_eq`: a framed link over the box about the right
  hole passes the curves `Φ₃` and `Φ₁`.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The squeeze of the plane into a box about the right hole -/

/-- The squeeze of the plane into the box `(5 / 8, 27 / 8) × (-11 / 8, 11 / 8)` about the right
hole: the squeeze into the box about the left hole, carried over by the translation by `(4, 0)`.
It fixes the points of `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]`. -/
def rightBoxSqueeze (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  boxSqueeze (p - !₂[4, 0]) + !₂[4, 0]

/-- The first coordinate of a point squeezed into the box about the right hole. -/
theorem rightBoxSqueeze_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    rightBoxSqueeze p 0 = boxProfile (-13 / 4) (-3 / 4) (p 0 - 4) + 4 := rfl

/-- The second coordinate of a point squeezed into the box about the right hole. -/
theorem rightBoxSqueeze_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    rightBoxSqueeze p 1 = boxProfile (-5 / 4) (5 / 4) (p 1) := by
  change boxProfile (-5 / 4) (5 / 4) (p 1 - 0) + 0 = _
  rw [sub_zero, add_zero]

/-- The squeeze into the box about the right hole fixes the points of the box
`[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]`. -/
theorem rightBoxSqueeze_of_mem {p : EuclideanSpace ℝ (Fin 2)}
    (h0 : p 0 ∈ Icc (3 / 4 : ℝ) (13 / 4)) (h1 : p 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) :
    rightBoxSqueeze p = p := by
  have e0 : (p - !₂[4, 0] : EuclideanSpace ℝ (Fin 2)) 0 = p 0 - 4 := rfl
  have e1 : (p - !₂[4, 0] : EuclideanSpace ℝ (Fin 2)) 1 = p 1 - 0 := rfl
  unfold rightBoxSqueeze
  rw [boxSqueeze_of_mem (by rw [e0]; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩)
    (by rw [e1, sub_zero]; exact h1), sub_add_cancel]

/-- The squeeze into the box about the right hole is smooth. -/
theorem contDiff_rightBoxSqueeze : ContDiff ℝ ∞ rightBoxSqueeze :=
  (contDiff_boxSqueeze.comp (contDiff_id.sub contDiff_const)).add contDiff_const

/-- The squeeze into the box about the right hole is injective. -/
theorem injective_rightBoxSqueeze : Injective rightBoxSqueeze := fun _ _ h =>
  sub_left_injective (injective_boxSqueeze (add_left_injective _ h))

/-- The squeeze into the box about the right hole has positive Jacobian determinant. -/
theorem det_fderiv_rightBoxSqueeze_pos (p : EuclideanSpace ℝ (Fin 2)) :
    0 < (fderiv ℝ rightBoxSqueeze p).det := by
  have e : fderiv ℝ rightBoxSqueeze p = fderiv ℝ boxSqueeze (p - !₂[4, 0]) :=
    (fderiv_add_const (f := fun x : EuclideanSpace ℝ (Fin 2) => boxSqueeze (x - !₂[4, 0]))
      (!₂[4, 0] : EuclideanSpace ℝ (Fin 2))).trans (fderiv_comp_sub _)
  rw [e]
  exact det_fderiv_boxSqueeze_pos _

/-- The squeeze into the box about the right hole maps the interior of the twice-punctured disc
into itself: a point outside the fixed box stays outside it, hence away from the right hole. -/
theorem rightBoxSqueeze_mem_interior {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Opens.interior twicePuncturedDisc) :
    rightBoxSqueeze p ∈ Opens.interior twicePuncturedDisc := by
  have a1 := lt_boxProfile (lo := -13 / 4) (hi := -3 / 4) (by norm_num) (p 0 - 4)
  have a2 := boxProfile_lt (-13 / 4) (-3 / 4) (p 0 - 4)
  have b1 := lt_boxProfile (lo := -5 / 4) (hi := 5 / 4) (by norm_num) (p 1)
  have b2 := boxProfile_lt (-5 / 4) (5 / 4) (p 1)
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  rw [← euclidean_two_eta (rightBoxSqueeze p), rightBoxSqueeze_apply_zero,
    rightBoxSqueeze_apply_one]
  refine mk_mem_interior_twicePuncturedDisc (by nlinarith) (by nlinarith) ?_
  rcases lt_or_ge (p 0 - 4) (-13 / 4) with h | h
  · have := boxProfile_lt_of_lt (lo := -13 / 4) (hi := -3 / 4) (by norm_num) h
    nlinarith
  rcases lt_or_ge (-3 / 4) (p 0 - 4) with h' | h'
  · have := lt_boxProfile_of_lt (lo := -13 / 4) (hi := -3 / 4) (by norm_num) h'
    nlinarith
  rw [boxProfile_of_mem ⟨h, h'⟩]
  rcases lt_or_ge (p 1) (-5 / 4) with k | k
  · have := boxProfile_lt_of_lt (lo := -5 / 4) (hi := 5 / 4) (by norm_num) k
    nlinarith
  rcases lt_or_ge (5 / 4) (p 1) with k' | k'
  · have := lt_boxProfile_of_lt (lo := -5 / 4) (hi := 5 / 4) (by norm_num) k'
    nlinarith
  rw [boxProfile_of_mem ⟨k, k'⟩, sub_add_cancel]
  exact h2

/-! ### The self-map of the thickened disc -/

/-- The self-map of the thickened twice-punctured disc that squeezes the plane into the box
about the right hole and keeps the heights. -/
def rightBoxCollar :
    Opens.interior twicePuncturedDisc × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ofPlaneMap rightBoxSqueeze id

/-- The point of the plane under the image of a point by `rightBoxCollar`. -/
theorem coe_rightBoxCollar_fst (q : Opens.interior twicePuncturedDisc × ℝ) :
    ((rightBoxCollar q).1 : EuclideanSpace ℝ (Fin 2)) = rightBoxSqueeze q.1 :=
  coe_ofPlaneMap_fst (fun _ hp => rightBoxSqueeze_mem_interior hp) _ q

/-- The points under the image of `rightBoxCollar` lie to the right of the line `x = 5 / 8`. -/
theorem lt_coe_rightBoxCollar_fst (q : Opens.interior twicePuncturedDisc × ℝ) :
    5 / 8 < ((rightBoxCollar q).1 : EuclideanSpace ℝ (Fin 2)) 0 := by
  rw [coe_rightBoxCollar_fst, rightBoxSqueeze_apply_zero]
  linarith [lt_boxProfile (lo := -13 / 4) (hi := -3 / 4) (by norm_num)
    ((q.1 : EuclideanSpace ℝ (Fin 2)) 0 - 4)]

/-- The map `rightBoxCollar` fixes the points over the box
`[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]`. -/
theorem rightBoxCollar_of_mem {q : Opens.interior twicePuncturedDisc × ℝ}
    (h0 : (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (3 / 4 : ℝ) (13 / 4))
    (h1 : (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) :
    rightBoxCollar q = q :=
  Prod.ext (Subtype.ext ((coe_rightBoxCollar_fst q).trans (rightBoxSqueeze_of_mem h0 h1))) rfl

/-- The map `rightBoxCollar` is smooth. -/
theorem contMDiff_rightBoxCollar :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ rightBoxCollar :=
  contMDiff_ofPlaneMap contDiff_rightBoxSqueeze (fun _ hp => rightBoxSqueeze_mem_interior hp)
    contDiff_id

/-- The map `rightBoxCollar` is injective. -/
theorem injective_rightBoxCollar : Injective rightBoxCollar :=
  injective_ofPlaneMap (fun _ hp => rightBoxSqueeze_mem_interior hp)
    injective_rightBoxSqueeze.injOn injective_id

/-- The map `rightBoxCollar` preserves the orientation of the thickened disc. -/
theorem preserves_rightBoxCollar :
    (thickenedOrientation orientation).Preserves (thickenedOrientation orientation)
      rightBoxCollar :=
  preserves_ofPlaneMap contDiff_rightBoxSqueeze (fun _ hp => rightBoxSqueeze_mem_interior hp)
    (fun p _ => det_fderiv_rightBoxSqueeze_pos p) contDiff_id Height.deriv_id_pos

/-! ### Links over the box about the right hole -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **A link over the box about the right hole passes the curve `Φ₃`.**  Let `L₀` be a framed link
over the box `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]`, let `K₁` be the union of the shrunk copy of
the stack of `L₀` on `L` with the pushed-in curve `Φ₃`, and let `K₂` be the union of the shrunk
copy of the stack of the empty link on `L` with the curve.  Then the stack of the empty link on
`K₁` and the stack of `L₀` on `K₂` have the same class. -/
theorem mk_stack_phiThree_right_eq
    {L₀ L K₁ K₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (3 / 4 : ℝ) (13 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4))
    (hK₁ : (K₁ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiThreeShrink '' (L₀.stack L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiThreeBand)
    (hK₂ : (K₂ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiThreeShrink '' ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack L :
            Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiThreeBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A
        ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack K₁) =
      SkeinModule.mk (thickenedOrientation orientation) R A (L₀.stack K₂) := by
  refine mk_stack_eq_of_collar R A contMDiff_rightBoxCollar injective_rightBoxCollar
    preserves_rightBoxCollar (fun _ => rfl) phiThreeShrink_snd ?_ (fun q hq z => ?_) hK₁ hK₂
  · -- the collar lies to the right of `x = 5 / 8`, the ellipse to the left of `x = 1 / 4`
    rintro p _ ⟨-, t, s, -, rfl⟩
    intro h
    have h2 := lt_coe_rightBoxCollar_fst p
    rw [h, coe_phiThreeBand_fst] at h2
    have e0 : (!₂[1 / 4 * cos (2 * π * t), 63 / 16 * sin (2 * π * t)] :
        EuclideanSpace ℝ (Fin 2)) 0 = 1 / 4 * cos (2 * π * t) := rfl
    rw [e0] at h2
    linarith [cos_le_one (2 * π * t)]
  · -- over the box the shrinking keeps the point of the plane: it is outside the strip
    obtain ⟨h0, h1⟩ := hL₀ q hq
    refine ⟨rightBoxCollar_of_mem h0 h1, Subtype.ext ?_⟩
    have hout : 3 / 4 ≤ |coordSwap (q.1 : EuclideanSpace ℝ (Fin 2)) 1| := by
      change 3 / 4 ≤ |(q.1 : EuclideanSpace ℝ (Fin 2)) 0|
      rw [abs_of_nonneg (by linarith [h0.1])]
      exact h0.1
    rw [coe_phiThreeShrink_fst]
    change coordSwap (stripPush phiThreeProfile (1, coordSwap (q.1 : EuclideanSpace ℝ (Fin 2))))
      = (q.1 : EuclideanSpace ℝ (Fin 2))
    rw [stripPush_of_le_abs phiThreeProfile 1 hout, coordSwap_coordSwap]

/-- **A link over the box about the right hole passes the curve `Φ₁`.**  Let `L₀` be a framed link
over the box `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]`, let `K₁` be the union of the shrunk copy of
the stack of `L₀` on `L` with the pushed-in curve `Φ₁`, and let `K₂` be the union of the shrunk
copy of the stack of the empty link on `L` with the curve.  Then the stack of the empty link on
`K₁` and the stack of `L₀` on `K₂` have the same class. -/
theorem mk_stack_phiOne_right_eq
    {L₀ L K₁ K₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (3 / 4 : ℝ) (13 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4))
    (hK₁ : (K₁ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiOneShrink '' (L₀.stack L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiOneBand)
    (hK₂ : (K₂ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiOneShrink '' ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack L :
            Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiOneBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A
        ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack K₁) =
      SkeinModule.mk (thickenedOrientation orientation) R A (L₀.stack K₂) := by
  refine mk_stack_eq_of_collar R A contMDiff_rightBoxCollar injective_rightBoxCollar
    preserves_rightBoxCollar (fun _ => rfl) phiOneShrink_snd ?_ (fun q hq z => ?_) hK₁ hK₂
  · -- the collar lies to the right of `x = 5 / 8`, the ellipse to the left of `x = -49 / 16`
    rintro p _ ⟨-, t, s, -, rfl⟩
    intro h
    have h2 := lt_coe_rightBoxCollar_fst p
    rw [h, coe_phiOneBand_fst] at h2
    have e0 : (!₂[-7 / 2 + 7 / 16 * cos (2 * π * t), 1 / 8 * sin (2 * π * t)] :
        EuclideanSpace ℝ (Fin 2)) 0 = -7 / 2 + 7 / 16 * cos (2 * π * t) := rfl
    rw [e0] at h2
    linarith [cos_le_one (2 * π * t)]
  · -- over the box the shrinking keeps the point of the plane: the profile fixes `x ≥ -3 / 2`
    obtain ⟨h0, h1⟩ := hL₀ q hq
    refine ⟨rightBoxCollar_of_mem h0 h1, Subtype.ext ?_⟩
    rw [coe_phiOneShrink_fst]
    refine stripPush_of_eq 1 ?_
    change phiOneProfile ((q.1 : EuclideanSpace ℝ (Fin 2)) 0) = (q.1 : EuclideanSpace ℝ (Fin 2)) 0
    rw [phiOneProfile_of_ge (by linarith [h0.1]), pushLeft_of_ge (by linarith [h0.1])]

end Skein.TwicePuncturedDisc
