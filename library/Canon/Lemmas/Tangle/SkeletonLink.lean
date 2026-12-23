/-
Tangles in a box with a skeleton (`Tangle`, `FramedTangle`) and parametrised tangles in a box
(`TangleB`, `FramedTangleB`): passage in both directions.
-/
import Canon.Lemmas.Tangle.EndWord
import Canon.Tangle.EndWord
import Canon.Tangle.Framed
import Canon.Topology.Knot.Tangle.Basic

/-!
# Tangles with a skeleton and parametrised tangles in a box

A `Tangle X` lists its end points from left to right and runs its circles by angle, in Euclidean
coordinates; a `TangleB a c` leaves the end points unlisted and runs its circles with period `1`.
The two carry the same data. For framed tangles the standard vectors at the end points are
opposite, so the framing changes its sign.

## Main definitions

* `Tangle.toTangleB`, `FramedTangle.toFramedTangleB`: forget the list of end points.
* `TangleB.skeleton`, `TangleB.toSkeletonTangle`, `FramedTangleB.toSkeletonTangle`: list the end
  points of each face by increasing `x`.

## Main statements

* `TangleB.toTangleB_toSkeletonTangle_arc`, `TangleB.toTangleB_toSkeletonTangle_circle`,
  `FramedTangleB.toFramedTangleB_toSkeletonTangle_arcFrame`,
  `FramedTangleB.toFramedTangleB_toSkeletonTangle_circleFrame`: listing the end points and
  forgetting the list gives back the tangle one started from.
-/

open Set Function
open scoped ContDiff

/-- The coordinates of a point of Euclidean space as a triple. -/
noncomputable def TangleB.tripleOfEuclid : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p 0, p 1, p 2)
      invFun := fun q => !₂[q.1, q.2.1, q.2.2]
      map_add' := fun p q => by simp
      map_smul' := fun r p => by simp
      left_inv := fun p => by
        ext k
        fin_cases k <;> simp
      right_inv := fun q => by simp }

/-- The triple of a point consists of its three coordinates. -/
theorem TangleB.tripleOfEuclid_apply (p : EuclideanSpace ℝ (Fin 3)) :
    TangleB.tripleOfEuclid p = (p 0, p 1, p 2) := rfl

/-- The triple of the point with coordinates `x`, `y`, `z` is `(x, y, z)`. -/
theorem TangleB.tripleOfEuclid_vec (x y z : ℝ) :
    TangleB.tripleOfEuclid !₂[x, y, z] = (x, y, z) := by
  simp [TangleB.tripleOfEuclid_apply]

/-- The velocity of a curve read in triples is the triple of its velocity. -/
theorem TangleB.deriv_tripleOfEuclid_comp {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun s => TangleB.tripleOfEuclid (f s)) t = TangleB.tripleOfEuclid (deriv f t) :=
  (TangleB.tripleOfEuclid.hasFDerivAt.comp_hasDerivAt t
    ((hf.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv

/-- The velocity of a curve of triples read in Euclidean space. -/
theorem TangleB.deriv_tripleOfEuclid_symm_comp {f : ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) :
    deriv (fun s => TangleB.tripleOfEuclid.symm (f s)) t =
      TangleB.tripleOfEuclid.symm (deriv f t) :=
  (TangleB.tripleOfEuclid.symm.hasFDerivAt.comp_hasDerivAt t
    ((hf.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv

namespace Tangle

variable {X : TangleSkeleton}

/-- The velocity of a circle run with period `1`. -/
theorem deriv_circ_two_pi_mul (T : Tangle X) (j : Fin X.circles) (t : ℝ) :
    deriv (fun s : ℝ => TangleB.tripleOfEuclid (T.circ j (Circle.exp (2 * Real.pi * s)))) t =
      (2 * Real.pi) • TangleB.tripleOfEuclid
        (deriv (fun s : ℝ => T.circ j (Circle.exp s)) (2 * Real.pi * t)) := by
  have hd : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hc := ((T.circ_contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
    (x := 2 * Real.pi * t)
  have h := TangleB.tripleOfEuclid.hasFDerivAt.comp_hasDerivAt t (hc.scomp t hd)
  refine h.deriv.trans ?_
  simp

/-- The parametrised tangle in a box with the components of a tangle with a skeleton: the list
of end points is forgotten and the circles are run with period `1`. -/
noncomputable def toTangleB (T : Tangle X) : TangleB X.arcs X.circles where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc i t := TangleB.tripleOfEuclid (T.arc i t)
  circle j t := TangleB.tripleOfEuclid (T.circ j (Circle.exp (2 * Real.pi * t)))
  arc_contDiff i := TangleB.tripleOfEuclid.contDiff.comp (T.arc_contDiff i)
  circle_contDiff j := TangleB.tripleOfEuclid.contDiff.comp
    ((T.circ_contDiff j).comp (contDiff_const.mul contDiff_id))
  circle_periodic j t := by
    show TangleB.tripleOfEuclid (T.circ j (Circle.exp (2 * Real.pi * (t + 1)))) = _
    rw [mul_add, mul_one, Circle.periodic_exp]
  arc_deriv_ne_zero i t ht h := by
    rw [TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff i)] at h
    exact T.arc_deriv_ne_zero i t ht (by simpa using h)
  circle_deriv_ne_zero j t h := by
    rw [deriv_circ_two_pi_mul, smul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (by positivity)
    · exact T.circ_deriv_ne_zero j _ (by simpa using h)
  arc_injective i i' t ht t' ht' h := by
    have e := @T.injective (Sum.inr (i, ⟨t, ht⟩)) (Sum.inr (i', ⟨t', ht'⟩))
      (TangleB.tripleOfEuclid.injective h)
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj e)
    exact ⟨h1, congrArg Subtype.val h2⟩
  circle_injective j j' t ht t' ht' h := by
    have e := @T.injective (Sum.inl (j, Circle.exp (2 * Real.pi * t)))
      (Sum.inl (j', Circle.exp (2 * Real.pi * t'))) (TangleB.tripleOfEuclid.injective h)
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl.inj e)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have hm' : t = t' + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have hlt : (m : ℝ) < 1 ∧ (-1 : ℝ) < m :=
      ⟨by linarith [ht.2, ht'.1], by linarith [ht.1, ht'.2]⟩
    have hm0 : m = 0 := by
      have h₁ : m < 1 := by exact_mod_cast hlt.1
      have h₂ : -1 < m := by exact_mod_cast hlt.2
      omega
    exact ⟨h1, by simpa [hm0] using hm'⟩
  arc_ne_circle i j t ht t' h := by
    have e := @T.injective (Sum.inr (i, ⟨t, ht⟩)) (Sum.inl (j, Circle.exp (2 * Real.pi * t')))
      (TangleB.tripleOfEuclid.injective h)
    exact Sum.inr_ne_inl e
  arc_mem_openBox i t ht := by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := T.arc_mem i t ht
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  circle_mem_openBox j t := by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := T.circ_mem j (Circle.exp (2 * Real.pi * t))
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  arc_zero_mem i := by
    have h := T.arc_end i false
    simp only [Bool.false_eq_true, if_false] at h
    rcases hs : X.ends (i, false) with k | k <;> rw [hs] at h <;>
      simp [TangleB.endLines, TangleB.tripleOfEuclid_apply, h, (T.topX_mem _).1, (T.topX_mem _).2,
        (T.bottomX_mem _).1, (T.bottomX_mem _).2]
  arc_one_mem i := by
    have h := T.arc_end i true
    simp only [if_true] at h
    rcases hs : X.ends (i, true) with k | k <;> rw [hs] at h <;>
      simp [TangleB.endLines, TangleB.tripleOfEuclid_apply, h, (T.topX_mem _).1, (T.topX_mem _).2,
        (T.bottomX_mem _).1, (T.bottomX_mem _).2]

end Tangle

/-- The framed tangle in a box with the components of a framed tangle with a skeleton and with
the negative of its framing. -/
noncomputable def FramedTangle.toFramedTangleB {X : TangleSkeleton} (L : FramedTangle X) :
    FramedTangleB X.arcs X.circles :=
  { L.toTangle.toTangleB with
    arcFrame := fun i t => -TangleB.tripleOfEuclid (L.arcFrame i t)
    circleFrame := fun j t =>
      -TangleB.tripleOfEuclid (L.circFrame j (Circle.exp (2 * Real.pi * t)))
    arcFrame_not_tangent := fun i t ht r h => by
      rw [show L.toTangle.toTangleB.arc i = fun s => TangleB.tripleOfEuclid (L.arc i s) from rfl,
        TangleB.deriv_tripleOfEuclid_comp (L.arc_contDiff i), ← map_neg, ← map_smul] at h
      refine L.arcFrame_ne i t ht (-r) ?_
      rw [neg_smul, ← TangleB.tripleOfEuclid.injective h, neg_neg]
    arcFrame_zero := fun i => by
      have h := L.arcFrame_end i false
      simp only [Bool.false_eq_true, if_false] at h
      simp [h, TangleB.tripleOfEuclid_apply]
    arcFrame_one := fun i => by
      have h := L.arcFrame_end i true
      simp only [if_true] at h
      simp [h, TangleB.tripleOfEuclid_apply]
    arcFrame_contDiff := fun i => (TangleB.tripleOfEuclid.contDiff.comp (L.arcFrame_contDiff i)).neg
    circleFrame_not_tangent := fun j t r h => by
      rw [show L.toTangle.toTangleB.circle j =
          fun s => TangleB.tripleOfEuclid (L.circ j (Circle.exp (2 * Real.pi * s))) from rfl,
        Tangle.deriv_circ_two_pi_mul, smul_smul, ← map_neg, ← map_smul] at h
      refine L.circFrame_ne j (2 * Real.pi * t) (-(r * (2 * Real.pi))) ?_
      rw [neg_smul, ← TangleB.tripleOfEuclid.injective h, neg_neg]
    circleFrame_periodic := fun j t => by
      show -TangleB.tripleOfEuclid (L.circFrame j (Circle.exp (2 * Real.pi * (t + 1)))) = _
      rw [mul_add, mul_one, Circle.periodic_exp]
    circleFrame_contDiff := fun j => (TangleB.tripleOfEuclid.contDiff.comp
      ((L.circFrame_contDiff j).comp (contDiff_const.mul contDiff_id))).neg }

namespace TangleB

variable {a c : ℕ}

/-- A periodic function read through the argument of a point of the circle. -/
theorem periodic_apply_arg_exp {α : Type*} {f : ℝ → α} (hf : Periodic f 1) (t : ℝ) :
    f (Complex.arg (Circle.exp t : ℂ) / (2 * Real.pi)) = f (t / (2 * Real.pi)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  have e : Complex.arg (Circle.exp t : ℂ) / (2 * Real.pi) = t / (2 * Real.pi) + m * 1 := by
    rw [hm]
    field_simp
  rw [e]
  exact hf.int_mul m _

/-- An end point that is not on the top face is on the bottom face. -/
theorem endPoint_eq_of_not_isTopEnd (T : TangleB a c) {e : Fin a × Bool} (h : ¬ T.IsTopEnd e) :
    T.endPoint e = ((T.endPoint e).1, 0, 0) := by
  obtain ⟨-, -, hy, hz⟩ := T.endPoint_mem_endLines e
  exact Prod.ext rfl (Prod.ext hy (hz.resolve_right h))

/-- An end point on the top face has the height of the box. -/
theorem endPoint_eq_of_isTopEnd (T : TangleB a c) {e : Fin a × Bool} (h : T.IsTopEnd e) :
    T.endPoint e = ((T.endPoint e).1, 0, T.height) :=
  Prod.ext rfl (Prod.ext (T.endPoint_mem_endLines e).2.2.1 h)

/-- Two end points on one face with one `x`-coordinate are the same end point. -/
theorem eq_of_endPoint_fst_eq (T : TangleB a c) {e e' : Fin a × Bool}
    (hf : T.IsTopEnd e ↔ T.IsTopEnd e') (hx : (T.endPoint e).1 = (T.endPoint e').1) : e = e' := by
  have hp : T.endPoint e = T.endPoint e' := by
    by_cases h : T.IsTopEnd e
    · rw [T.endPoint_eq_of_isTopEnd h, T.endPoint_eq_of_isTopEnd (hf.1 h), hx]
    · rw [T.endPoint_eq_of_not_isTopEnd h, T.endPoint_eq_of_not_isTopEnd (mt hf.2 h), hx]
  obtain ⟨i, b⟩ := e
  obtain ⟨i', b'⟩ := e'
  obtain ⟨rfl, hb⟩ := T.arc_injective i i' _ (by cases b <;> simp) _ (by cases b' <;> simp) hp
  cases b <;> cases b' <;> simp_all

open Classical in
/-- The `x`-coordinates of the end points on one face. -/
noncomputable def faceXs (T : TangleB a c) (top : Bool) : Finset ℝ :=
  (Finset.univ.filter fun e : Fin a × Bool => T.IsTopEnd e ↔ top = true).image
    fun e => (T.endPoint e).1

/-- The end points on one face, in bijection with their `x`-coordinates. -/
noncomputable def faceXsEquiv (T : TangleB a c) (top : Bool) :
    {e : Fin a × Bool // T.IsTopEnd e ↔ top = true} ≃ T.faceXs top :=
  Equiv.ofBijective (fun e => ⟨(T.endPoint e.1).1, by
      simp only [faceXs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨e.1, e.2, rfl⟩⟩)
    ⟨fun e e' h => Subtype.ext (T.eq_of_endPoint_fst_eq (e.2.trans e'.2.symm)
        (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨x, hx⟩ := x
        simp only [faceXs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨e, he, rfl⟩ := hx
        exact ⟨⟨e, he⟩, rfl⟩⟩

open Classical in
/-- The end points, numbered from left to right on each face. -/
noncomputable def faceEndsEquiv (T : TangleB a c) :
    Fin a × Bool ≃ Fin (T.faceXs true).card ⊕ Fin (T.faceXs false).card :=
  (Equiv.sumCompl fun e : Fin a × Bool => T.IsTopEnd e).symm.trans
    (Equiv.sumCongr
      (((Equiv.subtypeEquivRight fun e => by simp).trans (T.faceXsEquiv true)).trans
        ((T.faceXs true).orderIsoOfFin rfl).symm.toEquiv)
      (((Equiv.subtypeEquivRight fun e => by simp).trans (T.faceXsEquiv false)).trans
        ((T.faceXs false).orderIsoOfFin rfl).symm.toEquiv))

/-- The skeleton of a parametrised tangle: the end points of each face are numbered from left to
right. -/
noncomputable def skeleton (T : TangleB a c) : TangleSkeleton where
  circles := c
  arcs := a
  top := (T.faceXs true).card
  bottom := (T.faceXs false).card
  ends := T.faceEndsEquiv

/-- The coordinates of the end points on one face lie strictly within the width of the box. -/
theorem mem_Ioo_of_mem_faceXs (T : TangleB a c) {top : Bool} {x : ℝ} (hx : x ∈ T.faceXs top) :
    x ∈ Ioo 0 T.width := by
  simp only [faceXs, Finset.mem_image] at hx
  obtain ⟨e, -, rfl⟩ := hx
  exact ⟨(T.endPoint_mem_endLines e).1, (T.endPoint_mem_endLines e).2.1⟩

/-- The skeleton sends an end of an arc to the number of its end point from the left. -/
theorem endPoint_eq_skeleton_end (T : TangleB a c) (e : Fin a × Bool) :
    T.endPoint e = tripleOfEuclid (Sum.elim
      (fun k => !₂[(T.faceXs true).orderEmbOfFin rfl k, 0, T.height])
      (fun k => !₂[(T.faceXs false).orderEmbOfFin rfl k, 0, 0]) (T.faceEndsEquiv e)) := by
  classical
  by_cases h : T.IsTopEnd e
  · simp only [faceEndsEquiv, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos h,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, tripleOfEuclid_vec,
      RelIso.coe_fn_toEquiv, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    exact T.endPoint_eq_of_isTopEnd h
  · simp only [faceEndsEquiv, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h,
      Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, tripleOfEuclid_vec,
      RelIso.coe_fn_toEquiv, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    exact T.endPoint_eq_of_not_isTopEnd h

/-- A parametrised tangle as a tangle with a skeleton: Euclidean coordinates, circles run by
angle, end points numbered from left to right. -/
noncomputable def toSkeletonTangle (T : TangleB a c) : Tangle T.skeleton where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  circ j z := tripleOfEuclid.symm (T.circle j (Complex.arg (z : ℂ) / (2 * Real.pi)))
  arc i t := tripleOfEuclid.symm (T.arc i t)
  circ_contDiff j := by
    rw [funext fun t => congrArg tripleOfEuclid.symm
      (periodic_apply_arg_exp (T.circle_periodic j) t)]
    exact tripleOfEuclid.symm.contDiff.comp
      ((T.circle_contDiff j).comp (contDiff_id.div_const _))
  arc_contDiff i := tripleOfEuclid.symm.contDiff.comp (T.arc_contDiff i)
  circ_deriv_ne_zero j t h := by
    rw [funext fun t => congrArg tripleOfEuclid.symm
        (periodic_apply_arg_exp (T.circle_periodic j) t),
      deriv_tripleOfEuclid_symm_comp (f := fun t => T.circle j (t / (2 * Real.pi)))
        ((T.circle_contDiff j).comp (contDiff_id.div_const _)),
      ContinuousLinearEquiv.map_eq_zero_iff] at h
    have hd : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
      simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
    have hc := ((T.circle_contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
      (x := t / (2 * Real.pi))
    have e : deriv (fun s : ℝ => T.circle j (s / (2 * Real.pi))) t = _ := (hc.scomp t hd).deriv
    rcases smul_eq_zero.1 (e.symm.trans h) with h | h
    · exact absurd h (by positivity)
    · exact T.circle_deriv_ne_zero j _ h
  arc_deriv_ne_zero i t ht h := by
    rw [deriv_tripleOfEuclid_symm_comp (T.arc_contDiff i),
      ContinuousLinearEquiv.map_eq_zero_iff] at h
    exact T.arc_deriv_ne_zero i t ht h
  injective := by
    rintro (⟨j, z⟩ | ⟨i, t⟩) (⟨j', z'⟩ | ⟨i', t'⟩) h <;>
      replace h := tripleOfEuclid.symm.injective h
    · have hf : ∀ (j : Fin c) (u : ℝ), T.circle j (Int.fract u) = T.circle j u := fun j u => by
        have := ((T.circle_periodic j).int_mul ⌊u⌋).sub_eq u
        rwa [mul_one] at this
      dsimp only at h
      rw [← hf j, ← hf j'] at h
      obtain ⟨rfl, hu⟩ := T.circle_injective j j' _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 hu
      have e : Circle.exp (Complex.arg (z : ℂ)) = Circle.exp (Complex.arg (z' : ℂ)) := by
        refine Circle.exp_eq_exp.2 ⟨k, ?_⟩
        field_simp at hk
        linarith
      rw [Circle.exp_arg, Circle.exp_arg] at e
      rw [e]
    · exact absurd h.symm (T.arc_ne_circle i' j t'.1 t'.2 _)
    · exact absurd h (T.arc_ne_circle i j' t.1 t.2 _)
    · obtain ⟨rfl, ht⟩ := T.arc_injective i i' t.1 t.2 t'.1 t'.2 h
      rw [Subtype.ext ht]
  topX := (T.faceXs true).orderEmbOfFin rfl
  bottomX := (T.faceXs false).orderEmbOfFin rfl
  topX_strictMono := ((T.faceXs true).orderEmbOfFin rfl).strictMono
  bottomX_strictMono := ((T.faceXs false).orderEmbOfFin rfl).strictMono
  topX_mem k := T.mem_Ioo_of_mem_faceXs (Finset.orderEmbOfFin_mem _ _ k)
  bottomX_mem k := T.mem_Ioo_of_mem_faceXs (Finset.orderEmbOfFin_mem _ _ k)
  arc_end i b := by
    apply tripleOfEuclid.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact T.endPoint_eq_skeleton_end (i, b)
  circ_mem j z := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      T.circle_mem_openBox j (Complex.arg (z : ℂ) / (2 * Real.pi))
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
  arc_mem i t ht := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T.arc_mem_openBox i t ht
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩

/-- Listing the end points and forgetting the list gives back the tangle: the arcs. -/
theorem toTangleB_toSkeletonTangle_arc (T : TangleB a c) (i : Fin a) (t : ℝ) :
    T.toSkeletonTangle.toTangleB.arc i t = T.arc i t :=
  tripleOfEuclid.apply_symm_apply _

/-- Listing the end points and forgetting the list gives back the tangle: the circles. -/
theorem toTangleB_toSkeletonTangle_circle (T : TangleB a c) (j : Fin c) (t : ℝ) :
    T.toSkeletonTangle.toTangleB.circle j t = T.circle j t := by
  refine (tripleOfEuclid.apply_symm_apply _).trans ?_
  rw [periodic_apply_arg_exp (T.circle_periodic j)]
  congr 1
  field_simp

end TangleB

namespace FramedTangleB

open TangleB (tripleOfEuclid)

variable {a c : ℕ}

/-- A framed tangle in a box as a framed tangle with a skeleton, with the negative of its
framing. -/
noncomputable def toSkeletonTangle (T : FramedTangleB a c) : FramedTangle T.toTangleB.skeleton :=
  { T.toTangleB.toSkeletonTangle with
    arcFrame := fun i t => -tripleOfEuclid.symm (T.arcFrame i t)
    circFrame := fun j z =>
      -tripleOfEuclid.symm (T.circleFrame j (Complex.arg (z : ℂ) / (2 * Real.pi)))
    arcFrame_contDiff := fun i => (tripleOfEuclid.symm.contDiff.comp (T.arcFrame_contDiff i)).neg
    circFrame_contDiff := fun j => by
      rw [funext fun t => congrArg (fun v => -tripleOfEuclid.symm v)
        (TangleB.periodic_apply_arg_exp (T.circleFrame_periodic j) t)]
      exact (tripleOfEuclid.symm.contDiff.comp
        ((T.circleFrame_contDiff j).comp (contDiff_id.div_const _))).neg
    arcFrame_ne := fun i t ht r h => by
      rw [show T.toTangleB.toSkeletonTangle.arc i = fun s => tripleOfEuclid.symm (T.arc i s)
          from rfl, TangleB.deriv_tripleOfEuclid_symm_comp (T.arc_contDiff i), ← map_neg,
        ← map_smul] at h
      refine T.arcFrame_not_tangent i t ht (-r) ?_
      rw [neg_smul, ← tripleOfEuclid.symm.injective h, neg_neg]
    circFrame_ne := fun j t r h => by
      rw [show (fun s : ℝ => T.toTangleB.toSkeletonTangle.circ j (Circle.exp s)) =
          fun s => tripleOfEuclid.symm (T.circle j (s / (2 * Real.pi))) from
        funext fun s => congrArg tripleOfEuclid.symm
          (TangleB.periodic_apply_arg_exp (T.circle_periodic j) s),
        TangleB.deriv_tripleOfEuclid_symm_comp (f := fun s => T.circle j (s / (2 * Real.pi)))
          ((T.circle_contDiff j).comp (contDiff_id.div_const _)),
        TangleB.periodic_apply_arg_exp (T.circleFrame_periodic j), ← map_neg, ← map_smul] at h
      have hd : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
        simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
      have hc := ((T.circle_contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
        (x := t / (2 * Real.pi))
      refine T.circleFrame_not_tangent j (t / (2 * Real.pi)) (-(r * (1 / (2 * Real.pi)))) ?_
      rw [neg_smul, ← smul_smul, ← (hc.scomp t hd).deriv]
      exact (neg_eq_iff_eq_neg.1 (tripleOfEuclid.symm.injective h))
    arcFrame_end := fun i b => by
      have h : T.arcFrame i (if b then 1 else 0) = (0, -1, 0) := by
        cases b <;> simp [T.arcFrame_zero i, T.arcFrame_one i]
      apply tripleOfEuclid.injective
      simp [h, TangleB.tripleOfEuclid_vec] }

/-- Listing the end points and forgetting the list gives back the framing of the arcs. -/
theorem toFramedTangleB_toSkeletonTangle_arcFrame (T : FramedTangleB a c) (i : Fin a) (t : ℝ) :
    T.toSkeletonTangle.toFramedTangleB.arcFrame i t = T.arcFrame i t := by
  show -tripleOfEuclid (-tripleOfEuclid.symm (T.arcFrame i t)) = _
  rw [map_neg, neg_neg, ContinuousLinearEquiv.apply_symm_apply]

/-- Listing the end points and forgetting the list gives back the framing of the circles. -/
theorem toFramedTangleB_toSkeletonTangle_circleFrame (T : FramedTangleB a c) (j : Fin c)
    (t : ℝ) : T.toSkeletonTangle.toFramedTangleB.circleFrame j t = T.circleFrame j t := by
  show -tripleOfEuclid (-tripleOfEuclid.symm (T.circleFrame j
    (Complex.arg (Circle.exp (2 * Real.pi * t) : ℂ) / (2 * Real.pi)))) = _
  rw [map_neg, neg_neg, ContinuousLinearEquiv.apply_symm_apply,
    TangleB.periodic_apply_arg_exp (T.circleFrame_periodic j)]
  congr 1
  field_simp

end FramedTangleB
