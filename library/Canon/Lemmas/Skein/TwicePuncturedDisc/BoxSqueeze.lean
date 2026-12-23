/-
The squeeze of the plane into a box about the left hole of the twice-punctured disc.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourPush
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneShrink

/-!
# The squeeze of the plane into a box about the left hole

A link of the thickened twice-punctured disc that lies over the box
`[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]` about the left hole can be moved up and down without
meeting anything that lies over the complement of a slightly larger box.  To say this with the
isotopies along a collar, the whole thickened disc is mapped into the part over the larger box:
the map `Skein.TwicePuncturedDisc.boxSqueeze` of the plane squeezes each coordinate into an
interval, fixing the points of the smaller box, and `Skein.TwicePuncturedDisc.boxCollar` is the
self-map of the thickened disc that it gives.

## Main definitions and results

* `Skein.TwicePuncturedDisc.squeezeAbove a`: the squeeze of the line that fixes the points
  `x ≤ a` and sends the other points into `(a, a + 1 / 8)`.
* `Skein.TwicePuncturedDisc.boxProfile lo hi`: the squeeze of the line into
  `(lo - 1 / 8, hi + 1 / 8)` that fixes `[lo, hi]`.
* `Skein.TwicePuncturedDisc.boxSqueeze`: the squeeze of the plane, which is smooth and injective,
  has positive Jacobian determinant, maps the interior of the twice-punctured disc into itself
  and has its image inside the circle of radius `39 / 16` about `(-3 / 2, 0)`.
* `Skein.TwicePuncturedDisc.boxCollar`: the self-map of the thickened disc, which is smooth,
  injective and orientation-preserving.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### Squeezes of the line -/

/-- The squeeze of the line from above at `a`: a smooth increasing map of the line which fixes
the points `x ≤ a` and sends the points `x > a` into `(a, a + 1 / 8)`. -/
def squeezeAbove (a x : ℝ) : ℝ := a + Collar.squeeze (8 * (x - a)) / 8

/-- The squeeze from above at `a` fixes the points `x ≤ a`. -/
theorem squeezeAbove_of_le {a x : ℝ} (h : x ≤ a) : squeezeAbove a x = x := by
  unfold squeezeAbove
  rw [Collar.squeeze_of_nonpos (by linarith)]
  ring

/-- The values of the squeeze from above at `a` are less than `a + 1 / 8`. -/
theorem squeezeAbove_lt (a x : ℝ) : squeezeAbove a x < a + 1 / 8 := by
  have h := Collar.squeeze_lt_one (8 * (x - a))
  unfold squeezeAbove
  linarith

/-- The squeeze from above at `a` keeps the points above `a` above `a`. -/
theorem lt_squeezeAbove {a x : ℝ} (h : a < x) : a < squeezeAbove a x := by
  have h2 : 0 < Collar.squeeze (8 * (x - a)) := squeeze_pos (by linarith)
  unfold squeezeAbove
  linarith

/-- The squeeze from above is smooth. -/
theorem contDiff_squeezeAbove (a : ℝ) : ContDiff ℝ ∞ (squeezeAbove a) :=
  contDiff_const.add ((Collar.contDiff_squeeze.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 8)

/-- The squeeze from above has positive derivative. -/
theorem deriv_squeezeAbove_pos (a x : ℝ) : 0 < deriv (squeezeAbove a) x := by
  have hsd : HasDerivAt Collar.squeeze (deriv Collar.squeeze (8 * (x - a))) (8 * (x - a)) :=
    (Collar.contDiff_squeeze.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => 8 * (x - a)) 8 x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul 8
  have hs : HasDerivAt (fun x : ℝ => Collar.squeeze (8 * (x - a)))
      (deriv Collar.squeeze (8 * (x - a)) * 8) x :=
    HasDerivAt.comp (h₂ := Collar.squeeze) (h := fun x : ℝ => 8 * (x - a)) x hsd h2
  have hT : HasDerivAt (squeezeAbove a) (deriv Collar.squeeze (8 * (x - a)) * 8 / 8) x :=
    (hs.div_const 8).const_add a
  rw [hT.deriv]
  have p3 := Collar.deriv_squeeze_pos (8 * (x - a))
  linarith

/-- The squeeze of the line into the interval `(lo - 1 / 8, hi + 1 / 8)`: a smooth increasing
map of the line which fixes the points of `[lo, hi]`, sends the points below `lo` into
`(lo - 1 / 8, lo)` and the points above `hi` into `(hi, hi + 1 / 8)`. -/
def boxProfile (lo hi x : ℝ) : ℝ := squeezeAbove hi (-squeezeAbove (-lo) (-x))

/-- The squeeze into `(lo - 1 / 8, hi + 1 / 8)` fixes the points of `[lo, hi]`. -/
theorem boxProfile_of_mem {lo hi x : ℝ} (h : x ∈ Icc lo hi) : boxProfile lo hi x = x := by
  have e : squeezeAbove (-lo) (-x) = -x := squeezeAbove_of_le (by linarith [h.1])
  unfold boxProfile
  rw [e, neg_neg, squeezeAbove_of_le h.2]

/-- The values of the squeeze into `(lo - 1 / 8, hi + 1 / 8)` are less than `hi + 1 / 8`. -/
theorem boxProfile_lt (lo hi x : ℝ) : boxProfile lo hi x < hi + 1 / 8 :=
  squeezeAbove_lt _ _

/-- The values of the squeeze into `(lo - 1 / 8, hi + 1 / 8)` are greater than `lo - 1 / 8`. -/
theorem lt_boxProfile {lo hi : ℝ} (hlo : lo ≤ hi) (x : ℝ) : lo - 1 / 8 < boxProfile lo hi x := by
  unfold boxProfile
  have h1 := squeezeAbove_lt (-lo) (-x)
  rcases le_or_gt (-squeezeAbove (-lo) (-x)) hi with h | h
  · rw [squeezeAbove_of_le h]
    linarith
  · have := lt_squeezeAbove h
    linarith

/-- The squeeze into `(lo - 1 / 8, hi + 1 / 8)` keeps the points below `lo` below `lo`. -/
theorem boxProfile_lt_of_lt {lo hi x : ℝ} (hlo : lo ≤ hi) (h : x < lo) :
    boxProfile lo hi x < lo := by
  unfold boxProfile
  have h1 := lt_squeezeAbove (a := -lo) (x := -x) (by linarith)
  rw [squeezeAbove_of_le (by linarith)]
  linarith

/-- The squeeze into `(lo - 1 / 8, hi + 1 / 8)` keeps the points above `hi` above `hi`. -/
theorem lt_boxProfile_of_lt {lo hi x : ℝ} (hlo : lo ≤ hi) (h : hi < x) :
    hi < boxProfile lo hi x := by
  have e : squeezeAbove (-lo) (-x) = -x := squeezeAbove_of_le (by linarith)
  unfold boxProfile
  rw [e, neg_neg]
  exact lt_squeezeAbove h

/-- The squeeze into `(lo - 1 / 8, hi + 1 / 8)` is smooth. -/
theorem contDiff_boxProfile (lo hi : ℝ) : ContDiff ℝ ∞ (boxProfile lo hi) :=
  (contDiff_squeezeAbove hi).comp (((contDiff_squeezeAbove (-lo)).comp contDiff_neg).neg)

/-- The squeeze into `(lo - 1 / 8, hi + 1 / 8)` has positive derivative. -/
theorem deriv_boxProfile_pos (lo hi x : ℝ) : 0 < deriv (boxProfile lo hi) x := by
  have hd : Differentiable ℝ fun x : ℝ => -squeezeAbove (-lo) (-x) :=
    (((contDiff_squeezeAbove (-lo)).comp contDiff_neg).neg).differentiable (by simp)
  refine Collar.deriv_comp_pos ((contDiff_squeezeAbove hi).differentiable (by simp)) hd
    (deriv_squeezeAbove_pos hi) (fun t => ?_) x
  have h : HasDerivAt (squeezeAbove (-lo)) (deriv (squeezeAbove (-lo)) (-t)) (-t) :=
    ((contDiff_squeezeAbove (-lo)).differentiable (by simp) _).hasDerivAt
  have h' : HasDerivAt (fun x : ℝ => -squeezeAbove (-lo) (-x))
      (-(deriv (squeezeAbove (-lo)) (-t) * -1)) t := (h.comp t (hasDerivAt_neg t)).neg
  rw [h'.deriv]
  have := deriv_squeezeAbove_pos (-lo) (-t)
  linarith

/-- The squeeze into `(lo - 1 / 8, hi + 1 / 8)` is strictly increasing. -/
theorem strictMono_boxProfile (lo hi : ℝ) : StrictMono (boxProfile lo hi) :=
  strictMono_of_deriv_pos (deriv_boxProfile_pos lo hi)

/-! ### The squeeze of the plane -/

/-- The squeeze of the plane into the box `(-27 / 8, -5 / 8) × (-11 / 8, 11 / 8)` about the left
hole: the point `(x, y)` goes to `(f x, g y)`, where `f` squeezes the line into
`(-27 / 8, -5 / 8)` and fixes `[-13 / 4, -3 / 4]`, and `g` squeezes the line into
`(-11 / 8, 11 / 8)` and fixes `[-5 / 4, 5 / 4]`. -/
def boxSqueeze (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[boxProfile (-13 / 4) (-3 / 4) (p 0), boxProfile (-5 / 4) (5 / 4) (p 1)]

/-- The first coordinate of a squeezed point. -/
theorem boxSqueeze_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    boxSqueeze p 0 = boxProfile (-13 / 4) (-3 / 4) (p 0) := rfl

/-- The second coordinate of a squeezed point. -/
theorem boxSqueeze_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    boxSqueeze p 1 = boxProfile (-5 / 4) (5 / 4) (p 1) := rfl

/-- The squeeze of the plane fixes the points of the box
`[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]`. -/
theorem boxSqueeze_of_mem {p : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 ∈ Icc (-13 / 4 : ℝ) (-3 / 4))
    (h1 : p 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) : boxSqueeze p = p := by
  unfold boxSqueeze
  rw [boxProfile_of_mem h0, boxProfile_of_mem h1]
  exact euclidean_two_eta p

/-- The squeeze of the plane is smooth. -/
theorem contDiff_boxSqueeze : ContDiff ℝ ∞ boxSqueeze := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_boxProfile _ _).comp
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  · exact (contDiff_boxProfile _ _).comp
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

/-- The squeeze of the plane is injective. -/
theorem injective_boxSqueeze : Injective boxSqueeze := by
  intro p q h
  have e0 : boxSqueeze p 0 = boxSqueeze q 0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 : boxSqueeze p 1 = boxSqueeze q 1 := congrFun (congrArg WithLp.ofLp h) 1
  rw [← euclidean_two_eta p, ← euclidean_two_eta q,
    (strictMono_boxProfile _ _).injective e0, (strictMono_boxProfile _ _).injective e1]

/-- The image of the squeeze of the plane lies inside the circle of radius `39 / 16` about
`(-3 / 2, 0)`. -/
theorem boxSqueeze_sq_lt (p : EuclideanSpace ℝ (Fin 2)) :
    (boxSqueeze p 0 + 3 / 2) ^ 2 + boxSqueeze p 1 ^ 2 < (39 / 16) ^ 2 := by
  have a1 := lt_boxProfile (lo := -13 / 4) (hi := -3 / 4) (by norm_num) (p 0)
  have a2 := boxProfile_lt (-13 / 4) (-3 / 4) (p 0)
  have b1 := lt_boxProfile (lo := -5 / 4) (hi := 5 / 4) (by norm_num) (p 1)
  have b2 := boxProfile_lt (-5 / 4) (5 / 4) (p 1)
  rw [boxSqueeze_apply_zero, boxSqueeze_apply_one]
  nlinarith

/-- The squeeze of the plane maps the interior of the twice-punctured disc into itself: a point
outside the fixed box stays outside it, hence away from the left hole. -/
theorem boxSqueeze_mem_interior {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Opens.interior twicePuncturedDisc) :
    boxSqueeze p ∈ Opens.interior twicePuncturedDisc := by
  have a1 := lt_boxProfile (lo := -13 / 4) (hi := -3 / 4) (by norm_num) (p 0)
  have a2 := boxProfile_lt (-13 / 4) (-3 / 4) (p 0)
  have b1 := lt_boxProfile (lo := -5 / 4) (hi := 5 / 4) (by norm_num) (p 1)
  have b2 := boxProfile_lt (-5 / 4) (5 / 4) (p 1)
  rw [← euclidean_two_eta p] at hp
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hp
  unfold boxSqueeze
  refine mk_mem_interior_twicePuncturedDisc (by nlinarith) ?_ (by nlinarith)
  rcases lt_or_ge (p 0) (-13 / 4) with h | h
  · have := boxProfile_lt_of_lt (lo := -13 / 4) (hi := -3 / 4) (by norm_num) h
    nlinarith
  rcases lt_or_ge (-3 / 4) (p 0) with h' | h'
  · have := lt_boxProfile_of_lt (lo := -13 / 4) (hi := -3 / 4) (by norm_num) h'
    nlinarith
  rw [boxProfile_of_mem ⟨h, h'⟩]
  rcases lt_or_ge (p 1) (-5 / 4) with k | k
  · have := boxProfile_lt_of_lt (lo := -5 / 4) (hi := 5 / 4) (by norm_num) k
    nlinarith
  rcases lt_or_ge (5 / 4) (p 1) with k' | k'
  · have := lt_boxProfile_of_lt (lo := -5 / 4) (hi := 5 / 4) (by norm_num) k'
    nlinarith
  rw [boxProfile_of_mem ⟨k, k'⟩]
  exact h1

/-- The derivative of the squeeze of the plane. -/
theorem hasFDerivAt_boxSqueeze (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt boxSqueeze
      (Matrix.toLpLin 2 2 (!![deriv (boxProfile (-13 / 4) (-3 / 4)) (p 0), 0;
        0, deriv (boxProfile (-5 / 4) (5 / 4)) (p 1)] :
          Matrix (Fin 2) (Fin 2) ℝ)).toContinuousLinearMap p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => boxProfile (-13 / 4) (-3 / 4) (x 0))
      (deriv (boxProfile (-13 / 4) (-3 / 4)) (p 0) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := boxProfile (-13 / 4) (-3 / 4)) p
      ((contDiff_boxProfile _ _).differentiable (by simp) _).hasDerivAt h0
  have hg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => boxProfile (-5 / 4) (5 / 4) (x 1))
      (deriv (boxProfile (-5 / 4) (5 / 4)) (p 1) •
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := boxProfile (-5 / 4) (5 / 4)) p
      ((contDiff_boxProfile _ _).differentiable (by simp) _).hasDerivAt h1
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) =>
      boxProfile (-13 / 4) (-3 / 4) (x 0)) _ p
    refine hf.congr_fderiv ?_
    ext v
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  · change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) =>
      boxProfile (-5 / 4) (5 / 4) (x 1)) _ p
    refine hg.congr_fderiv ?_
    ext v
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- The squeeze of the plane has positive Jacobian determinant. -/
theorem det_fderiv_boxSqueeze_pos (p : EuclideanSpace ℝ (Fin 2)) :
    0 < (fderiv ℝ boxSqueeze p).det := by
  rw [(hasFDerivAt_boxSqueeze p).fderiv, ContinuousLinearMap.det]
  have e : ((Matrix.toLpLin 2 2 (!![deriv (boxProfile (-13 / 4) (-3 / 4)) (p 0), 0;
      0, deriv (boxProfile (-5 / 4) (5 / 4)) (p 1)] :
        Matrix (Fin 2) (Fin 2) ℝ)).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Matrix.toLpLin 2 2 (!![deriv (boxProfile (-13 / 4) (-3 / 4)) (p 0), 0;
        0, deriv (boxProfile (-5 / 4) (5 / 4)) (p 1)] : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  rw [e, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  simp only [Matrix.det_fin_two_of, mul_zero, sub_zero]
  exact mul_pos (deriv_boxProfile_pos _ _ _) (deriv_boxProfile_pos _ _ _)

/-! ### The self-map of the thickened disc -/

/-- The self-map of the thickened twice-punctured disc that squeezes the plane into the box
about the left hole and keeps the heights. -/
def boxCollar : Opens.interior twicePuncturedDisc × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ofPlaneMap boxSqueeze id

/-- The point of the plane under the image of a point by `boxCollar`. -/
theorem coe_boxCollar_fst (q : Opens.interior twicePuncturedDisc × ℝ) :
    ((boxCollar q).1 : EuclideanSpace ℝ (Fin 2)) = boxSqueeze q.1 :=
  coe_ofPlaneMap_fst (fun _ hp => boxSqueeze_mem_interior hp) _ q

/-- The map `boxCollar` keeps the heights. -/
theorem boxCollar_snd (q : Opens.interior twicePuncturedDisc × ℝ) : (boxCollar q).2 = q.2 :=
  rfl

/-- The map `boxCollar` fixes the points over the box `[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]`. -/
theorem boxCollar_of_mem {q : Opens.interior twicePuncturedDisc × ℝ}
    (h0 : (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (-13 / 4 : ℝ) (-3 / 4))
    (h1 : (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) : boxCollar q = q :=
  Prod.ext (Subtype.ext ((coe_boxCollar_fst q).trans (boxSqueeze_of_mem h0 h1))) rfl

/-- The map `boxCollar` is smooth. -/
theorem contMDiff_boxCollar :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ boxCollar :=
  contMDiff_ofPlaneMap contDiff_boxSqueeze (fun _ hp => boxSqueeze_mem_interior hp) contDiff_id

/-- The map `boxCollar` is injective. -/
theorem injective_boxCollar : Injective boxCollar :=
  injective_ofPlaneMap (fun _ hp => boxSqueeze_mem_interior hp) injective_boxSqueeze.injOn
    injective_id

/-- The map `boxCollar` preserves the orientation of the thickened disc. -/
theorem preserves_boxCollar :
    (thickenedOrientation orientation).Preserves (thickenedOrientation orientation) boxCollar :=
  preserves_ofPlaneMap contDiff_boxSqueeze (fun _ hp => boxSqueeze_mem_interior hp)
    (fun p _ => det_fderiv_boxSqueeze_pos p) contDiff_id Height.deriv_id_pos

end Skein.TwicePuncturedDisc
