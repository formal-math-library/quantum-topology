/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.Knot.Tangle.Basic
import Canon.Lemmas.Geometry.RoundCircle
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.StandardCap.Ambient
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.UnitUnlink

/-!
# The link of the circles of a tangle

The circles of a tangle `T : Tangle X` form a link in `ℝ³` with `X.circles` components,
`Tangle.circleLink T`.  Rescaling the box of a tangle and moving the tangle through a smooth
family of tangles both change this link by an isotopy, so that its isotopy class tells tangles
apart: the file ends with two tangles made of two circles each, in the same box and with no end
points, whose circle links are the Hopf link and the trivial link.

## Main definitions

* `Tangle.circleLink`: the link of the circles of a tangle.
* `TangleSkeleton.ofCircles`: the skeleton of `n` circles, without arcs and end points.
* `Tangle.ofLink`: the tangle without arcs whose circles are the components of a link that lies
  in the open box.
* `Tangle.hopfPair`, `Tangle.unlinkPair`: two linked circles and two unlinked circles in the box
  of width `4` and height `2`.

## Main statements

* `Tangle.isotopic_circleLink_of_rescale`: a tangle and its image under a map
  `(x, y, z) ↦ (f x, y, g z)` with `f` and `g` smooth of positive derivative have isotopic
  circle links.
* `Tangle.isotopic_circleLink_of_family`: the circle links of the tangles of a smooth family
  are isotopic.
* `Tangle.not_isotopic_circleLink_hopfPair_unlinkPair`: the circle links of `Tangle.hopfPair`
  and `Tangle.unlinkPair` are not isotopic.
-/

open Set Function
open scoped ContDiff Manifold

/-- The skeleton of `n` circles: there are no arcs and no end points. -/
def TangleSkeleton.ofCircles (n : ℕ) : TangleSkeleton where
  circles := n
  arcs := 0
  top := 0
  bottom := 0
  ends := Equiv.equivOfIsEmpty _ _

namespace Knot.Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The image of a link of a normed space under the homothety `p ↦ c • p + v`, `c ≠ 0`. -/
noncomputable def homothety (L : Link 𝓘(ℝ, F) F n) (c : ℝ) (hc : c ≠ 0) (v : F) :
    Link 𝓘(ℝ, F) F n :=
  ofContDiff (fun i t => c • L i t + v)
    (fun i => ((L.contDiff i).const_smul c).add contDiff_const)
    (fun i t => by simp only [L.periodic i t])
    (fun i t => by
      have h : HasDerivAt (fun t => c • L i t + v) (c • deriv (L i) t) t :=
        (((L.contDiff i).differentiable (by simp) t).hasDerivAt.const_smul c).add_const v
      rw [h.deriv]
      exact smul_ne_zero hc (L.deriv_ne_zero i t))
    (fun _ _ _ _ h => L.injective (smul_right_injective F hc (add_right_cancel h)))

/-- The component `i` of `L.homothety c hc v` is the curve `t ↦ c • L i t + v`. -/
@[simp] theorem homothety_apply (L : Link 𝓘(ℝ, F) F n) (c : ℝ) (hc : c ≠ 0) (v : F)
    (i : Fin n) (t : ℝ) : L.homothety c hc v i t = c • L i t + v := rfl

/-- The image of a link under a homothety of positive ratio is isotopic to the link. -/
theorem homothety_isotopic (L : Link 𝓘(ℝ, F) F n) {c : ℝ} (hc : 0 < c) (v : F) :
    (L.homothety c hc.ne' v).IsotopicB L := by
  obtain ⟨L', hL', h⟩ := L.exists_isotopic_smul hc
  have e : L.homothety c hc.ne' v = L'.translate v := ext fun i t => by simp [h]
  rw [e]
  exact (L'.translate_isotopic v).trans hL'.symm

end Knot.Link

namespace Tangle

variable {X : TangleSkeleton}

/-- The link of the circles of a tangle: its `i`-th component is the `i`-th circle, run through
by `t ↦ Circle.exp t`. -/
noncomputable def circleLink (T : Tangle X) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.circles :=
  Knot.Link.ofContDiff (fun i t => T.circ i (Circle.exp t)) T.circ_contDiff
    (fun i t => by simp only [Circle.exp_add_two_pi]) T.circ_deriv_ne_zero
    (fun i j s t h => by
      have e := T.injective (a₁ := Sum.inl (i, Circle.exp s)) (a₂ := Sum.inl (j, Circle.exp t)) h
      obtain ⟨rfl, e'⟩ := Prod.mk.inj (Sum.inl.inj e)
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e'
      exact ⟨rfl, k, by rw [hk]; ring⟩)

/-- The point of the `i`-th component of `T.circleLink` with the parameter `t` is the value of the
`i`-th circle of `T` at `Circle.exp t`. -/
@[simp] theorem circleLink_apply (T : Tangle X) (i : Fin X.circles) (t : ℝ) :
    T.circleLink i t = T.circ i (Circle.exp t) := rfl

/-- The circle links of the tangles of a smooth family are isotopic. -/
theorem isotopic_circleLink_of_family (H : ℝ → Tangle X)
    (hH : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) :
    (H 0).circleLink.IsotopicB (H 1).circleLink :=
  ⟨fun u => (H u).circleLink, fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hH i), rfl, rfl⟩

/-- A combination `(1 - u) a + u b` of two positive numbers with `u` in `[0, 1]` is positive. -/
theorem combination_pos {u a b : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - u) * a + u * b := by
  rcases hu.1.eq_or_lt with rfl | h
  · simpa using ha
  · have := mul_nonneg (sub_nonneg.2 hu.2) ha.le
    have := mul_pos h hb
    linarith

/-- A tangle and its image under a rescaling `(x, y, z) ↦ (f x, y, g z)` of the box, with `f`
and `g` smooth of positive derivative, have isotopic circle links: the maps
`(x, y, z) ↦ ((1 - u) x + u f x, y, (1 - u) z + u g z)` carry one onto the other. -/
theorem isotopic_circleLink_of_rescale {T S : Tangle X} {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) (hg : ContDiff ℝ ∞ g) (hg' : ∀ z, 0 < deriv g z)
    (hS : ∀ p, S.toFun p = !₂[f (T.toFun p 0), T.toFun p 1, g (T.toFun p 2)]) :
    T.circleLink.IsotopicB S.circleLink := by
  have hfm : StrictMono f := strictMono_of_deriv_pos hf'
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hcd : ∀ i, Differentiable ℝ fun t => T.circ i (Circle.exp t) := fun i =>
    (T.circ_contDiff i).differentiable (by simp)
  -- the derivative of a coordinate of a circle
  have hcoord : ∀ (i : Fin X.circles) (k : Fin 3) (t : ℝ),
      HasDerivAt (fun s => T.circ i (Circle.exp s) k)
        (deriv (fun s => T.circ i (Circle.exp s)) t k) t := fun i k t =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.comp_hasDerivAt t
      (hcd i t).hasDerivAt
  refine Knot.Link.isotopic_of_curveFamily _ _
    (fun u i t => !₂[(1 - u) * T.circ i (Circle.exp t) 0 + u * f (T.circ i (Circle.exp t) 0),
      T.circ i (Circle.exp t) 1,
      (1 - u) * T.circ i (Circle.exp t) 2 + u * g (T.circ i (Circle.exp t) 2)])
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.circ i (Circle.exp p.2) :=
      (T.circ_contDiff i).comp contDiff_snd
    have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => T.circ i (Circle.exp p.2) k :=
      fun k => contDiff_euclidean.1 hc k
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    · exact ((contDiff_const.sub contDiff_fst).mul (hk 0)).add
        (contDiff_fst.mul (hf.comp (hk 0)))
    · exact hk 1
    · exact ((contDiff_const.sub contDiff_fst).mul (hk 2)).add
        (contDiff_fst.mul (hg.comp (hk 2)))
  · intro u _ i t
    simp only [Circle.exp_add_two_pi]
  · intro u hu i t h0
    set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => T.circ i (Circle.exp s) with hc
    have e0 : HasDerivAt (fun s => (1 - u) * c s 0 + u * f (c s 0))
        (((1 - u) * 1 + u * deriv f (c t 0)) * deriv c t 0) t := by
      have := ((hcoord i 0 t).const_mul (1 - u)).add
        (((hfd (c t 0)).hasDerivAt.comp t (hcoord i 0 t)).const_mul u)
      refine this.congr_deriv ?_
      ring
    have e2 : HasDerivAt (fun s => (1 - u) * c s 2 + u * g (c s 2))
        (((1 - u) * 1 + u * deriv g (c t 2)) * deriv c t 2) t := by
      have := ((hcoord i 2 t).const_mul (1 - u)).add
        (((hgd (c t 2)).hasDerivAt.comp t (hcoord i 2 t)).const_mul u)
      refine this.congr_deriv ?_
      ring
    have hv : (!₂[((1 - u) * 1 + u * deriv f (c t 0)) * deriv c t 0, deriv c t 1,
        ((1 - u) * 1 + u * deriv g (c t 2)) * deriv c t 2] : EuclideanSpace ℝ (Fin 3)) = 0 :=
      (EuclideanSurface.hasDerivAt_vec3 e0 (hcoord i 1 t) e2).deriv.symm.trans h0
    have hv' : ∀ k : Fin 3, (!₂[((1 - u) * 1 + u * deriv f (c t 0)) * deriv c t 0, deriv c t 1,
        ((1 - u) * 1 + u * deriv g (c t 2)) * deriv c t 2] : EuclideanSpace ℝ (Fin 3)) k = 0 :=
      fun k => by rw [hv]; rfl
    have h0' : deriv c t 0 = 0 :=
      (mul_eq_zero.1 (by simpa using hv' 0)).resolve_left
        (combination_pos hu one_pos (hf' _)).ne'
    have h1 : deriv c t 1 = 0 := by simpa using hv' 1
    have h2 : deriv c t 2 = 0 :=
      (mul_eq_zero.1 (by simpa using hv' 2)).resolve_left
        (combination_pos hu one_pos (hg' _)).ne'
    refine T.circ_deriv_ne_zero i t ?_
    ext k
    fin_cases k
    · exact h0'
    · exact h1
    · exact h2
  · intro u hu i j s t h
    have inj : ∀ {φ : ℝ → ℝ}, StrictMono φ → ∀ a b : ℝ,
        (1 - u) * a + u * φ a = (1 - u) * b + u * φ b → a = b := by
      intro φ hφ a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := combination_pos hu (sub_pos.2 hlt) (sub_pos.2 (hφ hlt))
        linarith
      · have := combination_pos hu (sub_pos.2 hlt) (sub_pos.2 (hφ hlt))
        linarith
    have hx := inj hfm _ _ (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h)
    have hy : T.circ i (Circle.exp s) 1 = T.circ j (Circle.exp t) 1 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have hz := inj hgm _ _ (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h)
    refine T.circleLink.injective (i := i) (j := j) (s := s) (t := t) ?_
    ext k
    fin_cases k
    · exact hx
    · exact hy
    · exact hz
  · intro i t
    ext k
    fin_cases k <;> simp
  · intro i t
    have := hS (Sum.inl (i, Circle.exp t))
    simp only [toFun, Sum.elim_inl] at this
    rw [circleLink_apply, this]
    ext k
    fin_cases k <;> simp

/-- A link read through the argument of the points of the circle is the link itself. -/
theorem _root_.Knot.Link.apply_arg_exp {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) : L i (Complex.arg (Circle.exp t : ℂ)) = L i t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  rw [hm]
  exact (L.periodic i).int_mul m t

/-- The tangle without arcs whose circles are the components of a link that lies in the open
box of width `w` and height `h`. -/
noncomputable def ofLink {n : ℕ} (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, L i t ∈ tangleBoxInterior w h) :
    Tangle (TangleSkeleton.ofCircles n) where
  width := w
  height := h
  width_pos := hw
  height_pos := hh
  circ i z := L i (Complex.arg (z : ℂ))
  arc j := j.elim0
  circ_contDiff i := by
    rw [funext (L.apply_arg_exp i)]
    exact L.contDiff i
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero i t := by
    rw [funext (L.apply_arg_exp i)]
    exact L.deriv_ne_zero i t
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (⟨i, z⟩ | ⟨j, _⟩) (⟨i', z'⟩ | ⟨j', _⟩) h
    · obtain ⟨rfl, k, hk⟩ := L.injective h
      have e : Circle.exp (Complex.arg (z : ℂ)) = Circle.exp (Complex.arg (z' : ℂ)) :=
        Circle.exp_eq_exp.2 ⟨k, by linarith⟩
      rw [Circle.exp_arg, Circle.exp_arg] at e
      rw [e]
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono a := a.elim0
  bottomX_strictMono a := a.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem i z := hL i _
  arc_mem j := j.elim0

/-- The circle link of the tangle of a link is the link. -/
theorem circleLink_ofLink {n : ℕ} (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, L i t ∈ tangleBoxInterior w h) :
    (ofLink w h hw hh L hL).circleLink = L :=
  Knot.Link.ext fun i t => L.apply_arg_exp i t

/-- The Hopf link, made half as large and moved by `(1, 0, 1)`, lies in the open box of width
`4` and height `2`. -/
theorem homothety_hopfLink_mem (i : Fin 2) (t : ℝ) :
    Knot.hopfLink.homothety (1 / 2) (by norm_num) !₂[1, 0, 1] i t ∈ tangleBoxInterior 4 2 := by
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have h3 := Real.neg_one_le_sin t
  have h4 := Real.sin_le_one t
  fin_cases i <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Knot.hopfLink, Knot.hopfCurve] <;> linarith

/-- The trivial link of two unit circles, made half as large and moved by `(1, 0, 1)`, lies in
the open box of width `4` and height `2`. -/
theorem homothety_unlink_mem (i : Fin 2) (t : ℝ) :
    (Knot.unlink 2).homothety (1 / 2) (by norm_num) !₂[1, 0, 1] i t ∈ tangleBoxInterior 4 2 := by
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have h3 := Real.neg_one_le_sin t
  have h4 := Real.sin_le_one t
  fin_cases i <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Knot.unlink, Knot.unlinkCurve] <;> linarith

/-- Two linked circles in the box of width `4` and height `2`: the Hopf link made half as
large, the circle with centre `(1, 0, 1)` and radius `1 / 2` in the plane `z = 1` and the
circle with centre `(3 / 2, 0, 1)` and radius `1 / 2` in the plane `y = 0`. -/
noncomputable def hopfPair : Tangle (TangleSkeleton.ofCircles 2) :=
  ofLink 4 2 (by norm_num) (by norm_num) _ homothety_hopfLink_mem

/-- Two unlinked circles in the box of width `4` and height `2`: the circles with centres
`(1, 0, 1)` and `(5 / 2, 0, 1)` and radius `1 / 2` in the plane `z = 1`. -/
noncomputable def unlinkPair : Tangle (TangleSkeleton.ofCircles 2) :=
  ofLink 4 2 (by norm_num) (by norm_num) _ homothety_unlink_mem

/-- The circle links of the two linked circles and of the two unlinked circles are not
isotopic: one is a Hopf link and the other a trivial link. -/
theorem not_isotopic_circleLink_hopfPair_unlinkPair :
    ¬ hopfPair.circleLink.IsotopicB unlinkPair.circleLink := by
  rw [hopfPair, unlinkPair, circleLink_ofLink, circleLink_ofLink]
  intro h
  exact Knot.not_isotopic_hopfLink_unlink
    (((Knot.hopfLink.homothety_isotopic (by norm_num) _).symm.trans h).trans
      ((Knot.unlink 2).homothety_isotopic (by norm_num) _))

end Tangle
