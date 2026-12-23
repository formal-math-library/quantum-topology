/-
Closed components without crossings of a tangle may be reversed: the reversed tangle is fixed-end
isotopic to the tangle.
-/
import Canon.Tangle.Diagram
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Closed components without crossings may be reversed

A closed component of a tangle that passes through no crossing of the plane diagram projects to
a simple closed curve which the rest of the diagram does not meet.  Such a component can be moved
along the `y`-axis in front of the whole tangle; there it is an unknot with an embedded
projection, which is isotopic to its reverse; and it can be moved back.  So the tangle with this
component run backwards is fixed-end isotopic to the tangle.  This is the analogue for tangles of
`Diagram.PlaneDiagram.IsDiagramOf.reorient_isotopic_of_loops` for links, and it uses the same
fact about knots, carried into the box of the tangle by a diffeomorphism of `ℝ³` onto a slab.

No dart of a code of the plane diagram sits on such a component, so the tangle with these
components reversed has the same codes (a test of `TangleB.PD.Presents`): this is why the direction
bits of the loops of a code are not compared with the tangle.

## Main results

* `TangleB.fixedEndIsotopic_replaceCircle`: a smooth family of closed curves, each of which can
  take the place of a closed component of a tangle, gives a fixed-end isotopy.
* `TangleB.fixedEndIsotopic_reverse_loops`: a tangle with closed components without crossings
  reversed is fixed-end isotopic to the tangle.
-/

open Set
open scoped ContDiff Manifold

namespace TangleB

variable {a c : ℕ}

/-! ### A knot with an embedded projection -/

/-- A knot in `ℝ³` whose vertical projection is an embedded curve is isotopic to its reverse: it
has a diagram without crossings, so it is an unknot, and an unknot is isotopic to its reverse. -/
theorem isotopic_reverse_of_vertProj_injective
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (himm : ∀ i t, Diagram.vertProj (deriv (K i) t) ≠ 0)
    (hinj : ∀ i j s t, Diagram.vertProj (K i s) = Diagram.vertProj (K j t) →
      Diagram.SameParam i j s t) :
    K.IsotopicB K.reverse := by
  have hD := Diagram.PlaneDiagram.isDiagramOf_ofLinkInjective K himm hinj
  have hu : K.IsotopicB Knot.unknot :=
    hD.isotopic_unknot_of_crossingNumber_le_two
      (by rw [Diagram.PlaneDiagram.crossingNumber_ofLinkInjective]; norm_num)
  exact hu.trans (Knot.unknot_isotopic_reverse.trans hu.reverse.symm)

/-! ### An increasing diffeomorphism of the line onto an open interval -/

/-- The map `u ↦ w / (1 + exp (-u))`, an increasing diffeomorphism of the line onto the interval
`(0, w)`. -/
noncomputable def squeeze (w u : ℝ) : ℝ :=
  w / (1 + Real.exp (-u))

/-- The values of the squeezing map are positive. -/
theorem squeeze_pos {w : ℝ} (hw : 0 < w) (u : ℝ) : 0 < squeeze w u :=
  div_pos hw (by positivity)

/-- The values of the squeezing map are less than `w`. -/
theorem squeeze_lt {w : ℝ} (hw : 0 < w) (u : ℝ) : squeeze w u < w := by
  unfold squeeze
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-u)]

/-- The squeezing map sends `0` to the midpoint of the interval. -/
theorem squeeze_zero (w : ℝ) : squeeze w 0 = w / 2 := by
  unfold squeeze
  rw [neg_zero, Real.exp_zero]
  norm_num

/-- The squeezing map is injective. -/
theorem squeeze_injective {w : ℝ} (hw : 0 < w) : Function.Injective (squeeze w) := by
  intro u v h
  unfold squeeze at h
  have h1 : (1 + Real.exp (-u)) = 1 + Real.exp (-v) := by
    have hu : (0 : ℝ) < 1 + Real.exp (-u) := by positivity
    have hv : (0 : ℝ) < 1 + Real.exp (-v) := by positivity
    field_simp at h
    nlinarith [h]
  have h2 : Real.exp (-u) = Real.exp (-v) := by linarith
  have h3 := Real.exp_injective h2
  linarith

/-- The squeezing map is smooth. -/
theorem contDiff_squeeze (w : ℝ) : ContDiff ℝ ∞ (squeeze w) := by
  unfold squeeze
  exact contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg))
    fun u => by positivity

/-- The derivative of the squeezing map. -/
theorem hasDerivAt_squeeze (w u : ℝ) :
    HasDerivAt (squeeze w) (w * Real.exp (-u) / (1 + Real.exp (-u)) ^ 2) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + Real.exp (-u)) (-Real.exp (-u)) u := by
    have := ((hasDerivAt_neg u).exp).const_add 1
    simpa using this
  have h2 := (hasDerivAt_const u w).div h1 (by positivity : (1 + Real.exp (-u)) ≠ 0)
  have e : w * Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 =
      (0 * (1 + Real.exp (-u)) - w * -Real.exp (-u)) / (1 + Real.exp (-u)) ^ 2 := by ring
  rw [e]
  exact h2

/-- The derivative of the squeezing map vanishes nowhere. -/
theorem deriv_squeeze_ne_zero {w : ℝ} (hw : 0 < w) (u : ℝ) :
    w * Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 ≠ 0 := by
  have : 0 < w * Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 := by positivity
  exact this.ne'

/-- The inverse of the squeezing map at a point of `(0, w)`. -/
theorem squeeze_neg_log {w x : ℝ} (hx : 0 < x) (hxw : x < w) :
    squeeze w (-Real.log (w / x - 1)) = x := by
  have h1 : 0 < w / x - 1 := by
    rw [sub_pos, one_lt_div hx]
    exact hxw
  have hw : 0 < w := hx.trans hxw
  unfold squeeze
  rw [neg_neg, Real.exp_log h1, add_sub_cancel, div_div_eq_mul_div, mul_div_assoc,
    mul_div_cancel₀ x hw.ne']

/-! ### Replacing a closed component -/

/-- The closed curve `δ` can take the place of the `j`-th closed component of the tangle `T`: it
is smooth, of period `1` and regular, it is injective on a period, it lies in the open box, and it
meets neither the arcs nor the other closed components of `T`. -/
def CanReplace (T : TangleB a c) (j : Fin c) (δ : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContDiff ℝ ∞ δ ∧ Function.Periodic δ 1 ∧ (∀ t, deriv δ t ≠ 0) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, δ t = δ t' → t = t') ∧
    (∀ t, δ t ∈ openBox T.width T.height) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', T.arc i t ≠ δ t') ∧
    ∀ j', j' ≠ j → ∀ t t', T.circle j' t ≠ δ t'

/-- The tangle `T` with its `j`-th closed component replaced by the closed curve `δ`. -/
def replaceCircle (T : TangleB a c) (j : Fin c) (δ : ℝ → ℝ × ℝ × ℝ)
    (h : T.CanReplace j δ) : TangleB a c where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc := T.arc
  circle := Function.update T.circle j δ
  arc_contDiff := T.arc_contDiff
  circle_contDiff := fun j' => by
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self]
      exact h.1
    · rw [Function.update_of_ne hj]
      exact T.circle_contDiff j'
  circle_periodic := fun j' => by
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self]
      exact h.2.1
    · rw [Function.update_of_ne hj]
      exact T.circle_periodic j'
  arc_deriv_ne_zero := T.arc_deriv_ne_zero
  circle_deriv_ne_zero := fun j' => by
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self]
      exact h.2.2.1
    · rw [Function.update_of_ne hj]
      exact T.circle_deriv_ne_zero j'
  arc_injective := T.arc_injective
  circle_injective := fun j₁ j₂ t ht t' ht' he => by
    by_cases h1 : j₁ = j <;> by_cases h2 : j₂ = j
    · subst h1 h2
      rw [Function.update_self] at he
      exact ⟨rfl, h.2.2.2.1 t ht t' ht' he⟩
    · subst h1
      rw [Function.update_self, Function.update_of_ne h2] at he
      exact absurd he.symm (h.2.2.2.2.2.2 j₂ h2 t' t)
    · subst h2
      rw [Function.update_of_ne h1, Function.update_self] at he
      exact absurd he (h.2.2.2.2.2.2 j₁ h1 t t')
    · rw [Function.update_of_ne h1, Function.update_of_ne h2] at he
      exact T.circle_injective j₁ j₂ t ht t' ht' he
  arc_ne_circle := fun i j' t ht t' => by
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self]
      exact h.2.2.2.2.2.1 i t ht t'
    · rw [Function.update_of_ne hj]
      exact T.arc_ne_circle i j' t ht t'
  arc_mem_openBox := T.arc_mem_openBox
  circle_mem_openBox := fun j' => by
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self]
      exact h.2.2.2.2.1
    · rw [Function.update_of_ne hj]
      exact T.circle_mem_openBox j'
  arc_zero_mem := T.arc_zero_mem
  arc_one_mem := T.arc_one_mem

/-- The replaced component. -/
theorem replaceCircle_circle_self (T : TangleB a c) (j : Fin c) (δ : ℝ → ℝ × ℝ × ℝ)
    (h : T.CanReplace j δ) : (T.replaceCircle j δ h).circle j = δ := by
  show Function.update T.circle j δ j = δ
  exact Function.update_self j δ T.circle

/-- The other closed components are unchanged. -/
theorem replaceCircle_circle_of_ne (T : TangleB a c) (j : Fin c) (δ : ℝ → ℝ × ℝ × ℝ)
    (h : T.CanReplace j δ) {j' : Fin c} (hj : j' ≠ j) :
    (T.replaceCircle j δ h).circle j' = T.circle j' := by
  show Function.update T.circle j δ j' = T.circle j'
  exact Function.update_of_ne hj δ T.circle

/-- A tangle in the box of `T` with the arcs of `T`, the closed components of `T` other than the
`j`-th, and `δ` as `j`-th closed component, is `T` with its `j`-th closed component replaced by
`δ`. -/
theorem eq_replaceCircle {T S : TangleB a c} {j : Fin c} {δ : ℝ → ℝ × ℝ × ℝ}
    (h : T.CanReplace j δ) (hw : S.width = T.width) (hh : S.height = T.height)
    (harc : ∀ i t, S.arc i t = T.arc i t) (hj : ∀ t, S.circle j t = δ t)
    (hne : ∀ j', j' ≠ j → ∀ t, S.circle j' t = T.circle j' t) :
    S = T.replaceCircle j δ h := by
  refine ext_of hw hh harc fun j' t => ?_
  by_cases hj' : j' = j
  · subst hj'
    rw [replaceCircle_circle_self]
    exact hj t
  · rw [replaceCircle_circle_of_ne T j δ h hj']
    exact hne j' hj' t

/-- A smooth one-parameter family of closed curves, each of which can take the place of the
`j`-th closed component of `T`, gives a fixed-end isotopy between the tangles obtained from the
curves of parameters `0` and `1`. -/
theorem fixedEndIsotopic_replaceCircle (T : TangleB a c) (j : Fin c)
    (δ : ℝ → ℝ → ℝ × ℝ × ℝ)
    (hδ : ContDiff ℝ ∞ fun p : ℝ × ℝ => δ p.1 p.2) (h : ∀ s, T.CanReplace j (δ s)) :
    (T.replaceCircle j (δ 0) (h 0)).FixedEndIsotopic (T.replaceCircle j (δ 1) (h 1)) := by
  refine ⟨fun s => T.replaceCircle j (δ s) (h s), ⟨fun _ => rfl, fun _ => rfl, fun i => ?_,
    fun j' => ?_⟩, fun s i => ⟨rfl, rfl⟩, IsReparam.refl _, IsReparam.refl _⟩
  · exact (T.arc_contDiff i).comp contDiff_snd
  · by_cases hj : j' = j
    · subst hj
      have e : (fun p : ℝ × ℝ => (T.replaceCircle j' (δ p.1) (h p.1)).circle j' p.2) =
          fun p => δ p.1 p.2 := by
        funext p
        rw [replaceCircle_circle_self]
      rw [e]
      exact hδ
    · have e : (fun p : ℝ × ℝ => (T.replaceCircle j (δ p.1) (h p.1)).circle j' p.2) =
          fun p => T.circle j' p.2 := by
        funext p
        rw [replaceCircle_circle_of_ne _ _ _ _ hj]
      rw [e]
      exact (T.circle_contDiff j').comp contDiff_snd

/-! ### Closed components without crossings -/

/-- A point of a tangle over a point of the projection of a closed component, where this
projection is not a crossing, is that point of the component. -/
theorem eq_of_proj_eq_of_notMem_crossings (T : TangleB a c) {j : Fin c} {t : ℝ}
    (hj : proj (T.circle j t) ∉ T.crossings) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier)
    (h : proj p = proj (T.circle j t)) : p = T.circle j t := by
  by_contra hne
  exact hj ⟨p, hp, T.circle j t, Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩), hne, h, rfl⟩

/-- The depths of the points of a tangle lie strictly between `-1` and `1`. -/
theorem depth_mem_of_mem_carrier (T : TangleB a c) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    -1 < p.2.1 ∧ p.2.1 < 1 := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, (T.arc_zero_mem i).2.2.1]
      norm_num
    · rcases eq_or_lt_of_le ht.2 with h1 | h1
      · rw [h1, (T.arc_one_mem i).2.2.1]
        norm_num
      · have := T.arc_mem_openBox i t ⟨h0, h1⟩
        exact ⟨this.2.2.1, this.2.2.2.1⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    have := T.circle_mem_openBox j t
    exact ⟨this.2.2.1, this.2.2.2.1⟩

/-- A tangle with a closed component keeps a positive distance from the front wall `y = -1` of
its box. -/
theorem exists_depth_margin (T : TangleB a c) (j : Fin c) :
    ∃ η : ℝ, 0 < η ∧ η < 2 ∧ ∀ p ∈ T.carrier, -1 + η ≤ p.2.1 := by
  have hcomp : IsCompact T.carrier := by
    refine IsCompact.union (isCompact_iUnion fun i => ?_) (isCompact_iUnion fun j => ?_)
    · exact isCompact_Icc.image (T.arc_contDiff i).continuous
    · exact (T.circle_periodic j).compact_of_continuous one_ne_zero
        (T.circle_contDiff j).continuous
  have hne : T.carrier.Nonempty := ⟨T.circle j 0, Or.inr (mem_iUnion.2 ⟨j, 0, rfl⟩)⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1) T.carrier :=
    (continuous_fst.comp continuous_snd).continuousOn
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have h0 := T.depth_mem_of_mem_carrier hp₀
  refine ⟨p₀.2.1 + 1, by linarith [h0.1], by linarith [h0.2], fun p hp => ?_⟩
  have := isMinOn_iff.1 hmin p hp
  linarith

/-- The `j`-th closed component of a tangle, run backwards when `b` is true. -/
def loopCurve (T : TangleB a c) (j : Fin c) (b : Bool) (t : ℝ) : ℝ × ℝ × ℝ :=
  T.circle j (negParam b t)

/-- A curve with its depth replaced by the function `g`. -/
def relevel (γ : ℝ → ℝ × ℝ × ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((γ t).1, g t, (γ t).2.2)

/-- A closed component run forwards or backwards is a smooth curve. -/
theorem loopCurve_contDiff (T : TangleB a c) (j : Fin c) (b : Bool) :
    ContDiff ℝ ∞ (T.loopCurve j b) :=
  (T.circle_contDiff j).comp (negParam_contDiff b)

/-- A closed component run forwards or backwards has period `1`. -/
theorem loopCurve_periodic (T : TangleB a c) (j : Fin c) (b : Bool) :
    Function.Periodic (T.loopCurve j b) 1 := by
  intro t
  cases b
  · exact T.circle_periodic j t
  · show T.circle j (-(t + 1)) = T.circle j (-t)
    rw [neg_add, ← sub_eq_add_neg, (T.circle_periodic j).sub_eq]

/-- The velocity of a closed component run forwards or backwards. -/
theorem deriv_loopCurve (T : TangleB a c) (j : Fin c) (b : Bool) (t : ℝ) :
    deriv (T.loopCurve j b) t =
      (if b then (-1 : ℝ) else 1) • deriv (T.circle j) (negParam b t) := by
  cases b
  · have e : T.loopCurve j false = T.circle j := rfl
    rw [e]
    simp [negParam]
  · show deriv (fun t => T.circle j (-t)) t = _
    rw [deriv_comp_neg]
    simp [negParam]

/-- A closed component run forwards or backwards takes the same value at two parameters of one
period only if they are equal. -/
theorem loopCurve_injOn (T : TangleB a c) (j : Fin c) (b : Bool) {t t' : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (h : T.loopCurve j b t = T.loopCurve j b t') : t = t' := by
  obtain ⟨-, n, hn⟩ := T.circle_eq_imp h
  have hn' : (n : ℝ) = t - t' ∨ (n : ℝ) = t' - t := by
    cases b
    · left
      simpa [negParam] using hn.symm
    · right
      have : -t - -t' = (n : ℝ) := by simpa [negParam] using hn
      linarith
  have h1 : (n : ℝ) < 1 := by
    rcases hn' with e | e <;> rw [e] <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  have h2 : (-1 : ℝ) < n := by
    rcases hn' with e | e <;> rw [e] <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  have h3 : n < 1 := by exact_mod_cast h1
  have h4 : -1 < n := by exact_mod_cast h2
  have h5 : n = 0 := by omega
  rw [h5, Int.cast_zero] at hn'
  rcases hn' with e | e <;> linarith

/-- A closed component without crossings and with regular projection, run forwards or backwards
and with its depth replaced by any smooth function of period `1` with values in `(-1, 1)`, can
take the place of the component: the new curve lies over the projection of the old one, which the
rest of the tangle does not meet. -/
theorem canReplace_relevel (T : TangleB a c) (j : Fin c)
    (hreg : ∀ t, proj (deriv (T.circle j) t) ≠ 0)
    (hj : ∀ t, proj (T.circle j t) ∉ T.crossings)
    (b : Bool) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hper : Function.Periodic g 1)
    (hg1 : ∀ t, -1 < g t) (hg2 : ∀ t, g t < 1) :
    T.CanReplace j (relevel (T.loopCurve j b) g) := by
  have hmem : ∀ t, T.loopCurve j b t ∈ T.carrier := fun t =>
    Or.inr (mem_iUnion.2 ⟨j, negParam b t, rfl⟩)
  have hγ := T.loopCurve_contDiff j b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_fst.comp hγ).prodMk (hg.prodMk (contDiff_snd.comp (contDiff_snd.comp hγ)))
  · intro t
    show ((T.loopCurve j b (t + 1)).1, g (t + 1), (T.loopCurve j b (t + 1)).2.2) = _
    rw [T.loopCurve_periodic j b t, hper t]
    rfl
  · intro t h0
    have hd : HasDerivAt (T.loopCurve j b) (deriv (T.loopCurve j b) t) t :=
      (hγ.differentiable (by simp)).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun s => (T.loopCurve j b s).1) (deriv (T.loopCurve j b) t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    have h2 : HasDerivAt (fun s => (T.loopCurve j b s).2) (deriv (T.loopCurve j b) t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    have h22 : HasDerivAt (fun s => (T.loopCurve j b s).2.2) (deriv (T.loopCurve j b) t).2.2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
    have hgd : HasDerivAt g (deriv g t) t :=
      (hg.differentiable (by simp)).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (relevel (T.loopCurve j b) g)
        ((deriv (T.loopCurve j b) t).1, deriv g t, (deriv (T.loopCurve j b) t).2.2) t :=
      h1.prodMk (hgd.prodMk h22)
    rw [h3.deriv] at h0
    have e1 : (deriv (T.loopCurve j b) t).1 = 0 := congrArg Prod.fst h0
    have e2 : (deriv (T.loopCurve j b) t).2.2 = 0 :=
      congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h0
    rw [T.deriv_loopCurve j b t] at e1 e2
    apply hreg (negParam b t)
    have hne : (if b then (-1 : ℝ) else 1) ≠ 0 := by cases b <;> norm_num
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left hne) ((mul_eq_zero.1 e2).resolve_left hne)
  · intro t ht t' ht' h
    have hp : proj (T.loopCurve j b t) = proj (T.loopCurve j b t') := by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
      exact Prod.ext h1 h2
    exact T.loopCurve_injOn j b ht ht'
      (T.eq_of_proj_eq_of_notMem_crossings (hj _) (hmem t) hp)
  · intro t
    have := T.circle_mem_openBox j (negParam b t)
    exact ⟨this.1, this.2.1, hg1 t, hg2 t, this.2.2.2.2.1, this.2.2.2.2.2⟩
  · intro i t ht t' h
    have hp : proj (T.arc i t) = proj (T.loopCurve j b t') := by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
      exact Prod.ext h1 h2
    exact T.arc_ne_circle i j t ht _ (T.eq_of_proj_eq_of_notMem_crossings (hj _)
      (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)) hp)
  · intro j' hj' t t' h
    have hp : proj (T.circle j' t) = proj (T.loopCurve j b t') := by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
      exact Prod.ext h1 h2
    exact hj' (T.circle_eq_imp (T.eq_of_proj_eq_of_notMem_crossings (hj _)
      (Or.inr (mem_iUnion.2 ⟨j', t, rfl⟩)) hp)).1

/-- A convex combination of two numbers below `1` is below `1`. -/
theorem convex_lt_one {u p q : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hp : p < 1) (hq : q < 1) :
    (1 - u) * p + u * q < 1 := by
  rcases eq_or_lt_of_le hu1 with rfl | h
  · linarith
  · nlinarith [mul_nonneg hu0 (sub_nonneg.2 hq.le), mul_pos (sub_pos.2 h) (sub_pos.2 hp)]

/-- A convex combination of two numbers above `-1` is above `-1`. -/
theorem neg_one_lt_convex {u p q : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hp : -1 < p)
    (hq : -1 < q) :
    -1 < (1 - u) * p + u * q := by
  have := convex_lt_one hu0 hu1 (neg_lt.1 hp) (neg_lt.1 hq)
  linarith

/-- **Flattening a closed component without crossings.**  A tangle, with a closed component
without crossings and with regular projection run forwards or backwards, is fixed-end isotopic
to the tangle in which this component, run the same way, is moved along the `y`-axis into the
plane `y = y₀`: the depths are changed linearly, and the curve stays over its own projection,
which the rest of the tangle does not meet. -/
theorem fixedEndIsotopic_flatten (T : TangleB a c) (j : Fin c)
    (hreg : ∀ t, proj (deriv (T.circle j) t) ≠ 0)
    (hj : ∀ t, proj (T.circle j t) ∉ T.crossings)
    (b : Bool) (y : ℝ) (hy1 : -1 < y) (hy2 : y < 1) :
    (T.reverse (fun _ => false) (fun j' => decide (j' = j) && b)).FixedEndIsotopic
      (T.replaceCircle j (relevel (T.loopCurve j b) fun _ => y)
        (T.canReplace_relevel j hreg hj b _ contDiff_const (fun _ => rfl) (fun _ => hy1)
          (fun _ => hy2))) := by
  have hγ := T.loopCurve_contDiff j b
  have hχ0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have hχ1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have hdepth : ∀ t, -1 < (T.loopCurve j b t).2.1 ∧ (T.loopCurve j b t).2.1 < 1 := fun t =>
    ⟨(T.circle_mem_openBox j _).2.2.1, (T.circle_mem_openBox j _).2.2.2.1⟩
  let g : ℝ → ℝ → ℝ := fun s t =>
    (1 - Real.smoothTransition s) * (T.loopCurve j b t).2.1 + Real.smoothTransition s * y
  have hg : ∀ s, ContDiff ℝ ∞ (g s) := fun s =>
    (contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp hγ))).add contDiff_const
  have hgper : ∀ s, Function.Periodic (g s) 1 := fun s t => by
    show (1 - Real.smoothTransition s) * (T.loopCurve j b (t + 1)).2.1 + _ = _
    rw [T.loopCurve_periodic j b t]
  have hcan : ∀ s, T.CanReplace j (relevel (T.loopCurve j b) (g s)) := fun s =>
    T.canReplace_relevel j hreg hj b (g s) (hg s) (hgper s)
      (fun t => neg_one_lt_convex (hχ0 s) (hχ1 s) (hdepth t).1 hy1)
      (fun t => convex_lt_one (hχ0 s) (hχ1 s) (hdepth t).2 hy2)
  have hδ : ContDiff ℝ ∞ fun p : ℝ × ℝ => relevel (T.loopCurve j b) (g p.1) p.2 := by
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.loopCurve j b p.2 := hγ.comp contDiff_snd
    have hχ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (contDiff_fst.comp h2).prodMk
      ((((contDiff_const.sub hχ).mul (contDiff_fst.comp (contDiff_snd.comp h2))).add
        (hχ.mul contDiff_const)).prodMk (contDiff_snd.comp (contDiff_snd.comp h2)))
  have key := T.fixedEndIsotopic_replaceCircle j (fun s => relevel (T.loopCurve j b) (g s)) hδ hcan
  have e0 : T.reverse (fun _ => false) (fun j' => decide (j' = j) && b) =
      T.replaceCircle j (relevel (T.loopCurve j b) (g 0)) (hcan 0) := by
    refine eq_replaceCircle (hcan 0) rfl rfl (fun i t => rfl) (fun t => ?_) (fun j' hj' t => ?_)
    · show T.circle j (negParam (decide (j = j) && b) t) =
        ((T.loopCurve j b t).1, (1 - Real.smoothTransition 0) * (T.loopCurve j b t).2.1 +
          Real.smoothTransition 0 * y, (T.loopCurve j b t).2.2)
      rw [Real.smoothTransition.zero]
      simp [loopCurve]
    · show T.circle j' (negParam (decide (j' = j) && b) t) = T.circle j' t
      simp [hj', negParam]
  have e1 : T.replaceCircle j (relevel (T.loopCurve j b) fun _ => y)
      (T.canReplace_relevel j hreg hj b _ contDiff_const (fun _ => rfl) (fun _ => hy1)
        (fun _ => hy2)) = T.replaceCircle j (relevel (T.loopCurve j b) (g 1)) (hcan 1) := by
    refine eq_replaceCircle (hcan 1) rfl rfl (fun i t => rfl) (fun t => ?_) (fun j' hj' t => ?_)
    · rw [replaceCircle_circle_self]
      show ((T.loopCurve j b t).1, y, (T.loopCurve j b t).2.2) =
        ((T.loopCurve j b t).1, (1 - Real.smoothTransition 1) * (T.loopCurve j b t).2.1 +
          Real.smoothTransition 1 * y, (T.loopCurve j b t).2.2)
      rw [Real.smoothTransition.one]
      simp
    · rw [replaceCircle_circle_of_ne _ _ _ _ hj']
  rw [e0, e1]
  exact key

/-! ### The slab in front of a tangle -/

/-- The map of `ℝ³`, with the vertical direction of knot diagrams as third coordinate, onto the
slab `(0, w) × (-1, -1 + η) × (0, h)` of the box of a tangle: the plane of a knot diagram goes to
the `(x, z)`-plane and the vertical direction to the depth. -/
noncomputable def slabMap (w h η : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (squeeze w (u 0), -1 + squeeze η (u 2), squeeze h (u 1))

/-- The map onto the slab is injective. -/
theorem slabMap_injective {w h η : ℝ} (hw : 0 < w) (hh : 0 < h) (hη : 0 < η) :
    Function.Injective (slabMap w h η) := by
  intro u v huv
  have h0 : u 0 = v 0 := squeeze_injective hw (congrArg Prod.fst huv)
  have h1 : u 1 = v 1 := squeeze_injective hh (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) huv)
  have h2 : u 2 = v 2 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) huv
    exact squeeze_injective hη (add_left_cancel this)
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- A smooth map followed by the map onto the slab is smooth. -/
theorem contDiff_slabMap_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w h η : ℝ)
    {f : E → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => slabMap w h η (f x) := by
  have hc := contDiff_euclidean.1 hf
  exact ((contDiff_squeeze w).comp (hc 0)).prodMk
    ((contDiff_const.add ((contDiff_squeeze η).comp (hc 2))).prodMk
      ((contDiff_squeeze h).comp (hc 1)))

/-- A regular curve stays regular under the map onto the slab. -/
theorem deriv_slabMap_comp_ne_zero {w h η : ℝ} (hw : 0 < w) (hh : 0 < h) (hη : 0 < η)
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : HasDerivAt f v t) (hv : v ≠ 0) : deriv (fun s => slabMap w h η (f s)) t ≠ 0 := by
  have hc : ∀ i : Fin 3, HasDerivAt (fun s => f s i) (v i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
  have h0 := (hasDerivAt_squeeze w (f t 0)).comp t (hc 0)
  have h1 := (hasDerivAt_squeeze h (f t 1)).comp t (hc 1)
  have h2 := ((hasDerivAt_squeeze η (f t 2)).comp t (hc 2)).const_add (-1)
  have hd : HasDerivAt (fun s => slabMap w h η (f s)) _ t := h0.prodMk (h2.prodMk h1)
  rw [hd.deriv]
  intro hz
  have e0 := congrArg Prod.fst hz
  have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hz
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hz
  simp only [Prod.fst_zero, Prod.snd_zero] at e0 e1 e2
  apply hv
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 e0).resolve_left (deriv_squeeze_ne_zero hw _)
  · exact (mul_eq_zero.1 e1).resolve_left (deriv_squeeze_ne_zero hh _)
  · exact (mul_eq_zero.1 e2).resolve_left (deriv_squeeze_ne_zero hη _)

/-- The closed curve of `ℝ³` that the map `TangleB.slabMap` carries to the `j`-th closed
component of `T` flattened into the middle plane of the slab, run with period `2π`. -/
noncomputable def frontCurve (T : TangleB a c) (j : Fin c) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.log (T.width / (T.circle j (θ / (2 * Real.pi))).1 - 1),
    -Real.log (T.height / (T.circle j (θ / (2 * Real.pi))).2.2 - 1), 0]

/-- The first coordinate of the curve `TangleB.frontCurve` is squeezed to the `x`-coordinate of the
closed component. -/
theorem squeeze_frontCurve_zero (T : TangleB a c) (j : Fin c) (θ : ℝ) :
    squeeze T.width (T.frontCurve j θ 0) = (T.circle j (θ / (2 * Real.pi))).1 := by
  have hb := T.circle_mem_openBox j (θ / (2 * Real.pi))
  exact squeeze_neg_log hb.1 hb.2.1

/-- The second coordinate of the curve `TangleB.frontCurve` is squeezed to the `z`-coordinate of
the closed component. -/
theorem squeeze_frontCurve_one (T : TangleB a c) (j : Fin c) (θ : ℝ) :
    squeeze T.height (T.frontCurve j θ 1) = (T.circle j (θ / (2 * Real.pi))).2.2 := by
  have hb := T.circle_mem_openBox j (θ / (2 * Real.pi))
  exact squeeze_neg_log hb.2.2.2.2.1 hb.2.2.2.2.2

/-- The curve `TangleB.frontCurve` lies in the plane of height `0`. -/
theorem frontCurve_two (T : TangleB a c) (j : Fin c) (θ : ℝ) : T.frontCurve j θ 2 = 0 := rfl

/-- The curve `TangleB.frontCurve` is smooth. -/
theorem contDiff_frontCurve (T : TangleB a c) (j : Fin c) : ContDiff ℝ ∞ (T.frontCurve j) := by
  have hγ : ContDiff ℝ ∞ fun θ : ℝ => T.circle j (θ / (2 * Real.pi)) :=
    (T.circle_contDiff j).comp (contDiff_id.div_const _)
  have hx : ContDiff ℝ ∞ fun θ : ℝ => (T.circle j (θ / (2 * Real.pi))).1 :=
    contDiff_fst.comp hγ
  have hz : ContDiff ℝ ∞ fun θ : ℝ => (T.circle j (θ / (2 * Real.pi))).2.2 :=
    contDiff_snd.comp (contDiff_snd.comp hγ)
  have hb := fun θ : ℝ => T.circle_mem_openBox j (θ / (2 * Real.pi))
  unfold frontCurve
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · have h1 : ContDiff ℝ ∞ fun θ : ℝ => T.width / (T.circle j (θ / (2 * Real.pi))).1 - 1 :=
      (contDiff_const.div hx fun θ => (hb θ).1.ne').sub contDiff_const
    refine (ContDiff.log h1 fun θ => ?_).neg
    have : 1 < T.width / (T.circle j (θ / (2 * Real.pi))).1 := (one_lt_div (hb θ).1).2 (hb θ).2.1
    linarith
  · have h1 : ContDiff ℝ ∞
        fun θ : ℝ => T.height / (T.circle j (θ / (2 * Real.pi))).2.2 - 1 :=
      (contDiff_const.div hz fun θ => (hb θ).2.2.2.2.1.ne').sub contDiff_const
    refine (ContDiff.log h1 fun θ => ?_).neg
    have : 1 < T.height / (T.circle j (θ / (2 * Real.pi))).2.2 :=
      (one_lt_div (hb θ).2.2.2.2.1).2 (hb θ).2.2.2.2.2
    linarith
  · exact contDiff_const

/-- The curve `TangleB.frontCurve` has period `2π`. -/
theorem frontCurve_periodic (T : TangleB a c) (j : Fin c) :
    Function.Periodic (T.frontCurve j) (2 * Real.pi) := by
  intro θ
  have h : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
    field_simp
  unfold frontCurve
  rw [h, T.circle_periodic j]

/-- Two parameters of the curve `TangleB.frontCurve` of a closed component without crossings with
the same vertical projection differ by a multiple of the period. -/
theorem frontCurve_vertProj_injective (T : TangleB a c) (j : Fin c)
    (hj : ∀ t, proj (T.circle j t) ∉ T.crossings) {θ θ' : ℝ}
    (h : Diagram.vertProj (T.frontCurve j θ) = Diagram.vertProj (T.frontCurve j θ')) :
    ∃ k : ℤ, θ - θ' = k * (2 * Real.pi) := by
  have h0 : T.frontCurve j θ 0 = T.frontCurve j θ' 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simpa [Diagram.vertProj] using this
  have h1 : T.frontCurve j θ 1 = T.frontCurve j θ' 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simpa [Diagram.vertProj] using this
  have hp : proj (T.circle j (θ / (2 * Real.pi))) = proj (T.circle j (θ' / (2 * Real.pi))) := by
    refine Prod.ext ?_ ?_
    · show (T.circle j (θ / (2 * Real.pi))).1 = (T.circle j (θ' / (2 * Real.pi))).1
      rw [← squeeze_frontCurve_zero, ← squeeze_frontCurve_zero, h0]
    · show (T.circle j (θ / (2 * Real.pi))).2.2 = (T.circle j (θ' / (2 * Real.pi))).2.2
      rw [← squeeze_frontCurve_one, ← squeeze_frontCurve_one, h1]
  obtain ⟨-, n, hn⟩ := T.circle_eq_imp (T.eq_of_proj_eq_of_notMem_crossings (hj _)
    (Or.inr (mem_iUnion.2 ⟨j, _, rfl⟩)) hp)
  refine ⟨n, ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp at hn
  linarith

/-- The vertical projection of the curve `TangleB.frontCurve` of a closed component with regular
projection is regular. -/
theorem vertProj_deriv_frontCurve_ne_zero (T : TangleB a c) (j : Fin c)
    (hreg : ∀ t, proj (deriv (T.circle j) t) ≠ 0) (θ : ℝ) :
    Diagram.vertProj (deriv (T.frontCurve j) θ) ≠ 0 := by
  intro h
  have hv0 : deriv (T.frontCurve j) θ 0 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simpa [Diagram.vertProj] using this
  have hv1 : deriv (T.frontCurve j) θ 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simpa [Diagram.vertProj] using this
  have hκ : HasDerivAt (T.frontCurve j) (deriv (T.frontCurve j) θ) θ :=
    ((T.contDiff_frontCurve j).differentiable (by simp)).differentiableAt.hasDerivAt
  have hc : ∀ i : Fin 3,
      HasDerivAt (fun s => T.frontCurve j s i) (deriv (T.frontCurve j) θ i) θ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt θ hκ
  -- the velocity of the component, by the chain rule
  have hd : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) θ := by
    simpa using (hasDerivAt_id θ).div_const (2 * Real.pi)
  have hγ : HasDerivAt (fun s : ℝ => T.circle j (s / (2 * Real.pi)))
      ((1 / (2 * Real.pi)) • deriv (T.circle j) (θ / (2 * Real.pi))) θ :=
    (((T.circle_contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt).scomp θ hd
  have hx : HasDerivAt (fun s : ℝ => (T.circle j (s / (2 * Real.pi))).1)
      ((1 / (2 * Real.pi)) • deriv (T.circle j) (θ / (2 * Real.pi))).1 θ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt θ hγ
  have hz2 : HasDerivAt (fun s : ℝ => (T.circle j (s / (2 * Real.pi))).2)
      ((1 / (2 * Real.pi)) • deriv (T.circle j) (θ / (2 * Real.pi))).2 θ :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt θ hγ
  have hz : HasDerivAt (fun s : ℝ => (T.circle j (s / (2 * Real.pi))).2.2)
      ((1 / (2 * Real.pi)) • deriv (T.circle j) (θ / (2 * Real.pi))).2.2 θ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hz2
  -- the same functions through the squeezing map
  have hx' := (hasDerivAt_squeeze T.width (T.frontCurve j θ 0)).comp θ (hc 0)
  have hz' := (hasDerivAt_squeeze T.height (T.frontCurve j θ 1)).comp θ (hc 1)
  have ex : (fun s : ℝ => (T.circle j (s / (2 * Real.pi))).1) =
      squeeze T.width ∘ fun s => T.frontCurve j s 0 :=
    funext fun s => (T.squeeze_frontCurve_zero j s).symm
  have ez : (fun s : ℝ => (T.circle j (s / (2 * Real.pi))).2.2) =
      squeeze T.height ∘ fun s => T.frontCurve j s 1 :=
    funext fun s => (T.squeeze_frontCurve_one j s).symm
  rw [ex] at hx
  rw [ez] at hz
  have e1 := hx.unique hx'
  have e2 := hz.unique hz'
  rw [hv0, mul_zero] at e1
  rw [hv1, mul_zero] at e2
  have hpi : (1 / (2 * Real.pi)) ≠ 0 := one_div_ne_zero (by positivity)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  exact hreg (θ / (2 * Real.pi))
    (Prod.ext ((mul_eq_zero.1 e1).resolve_left hpi) ((mul_eq_zero.1 e2).resolve_left hpi))

/-- **Turning over a flattened closed component.**  Let the `j`-th closed component of `T` have
no crossings and a regular projection.  For a suitable depth `y`, in front of all of `T`, the
tangle with this component flattened into the plane of depth `y` is fixed-end isotopic to the
tangle with the component run backwards and flattened into the same plane: in the slab in front
of `T` the flattened component is an unknot with an embedded projection, and such a knot is
isotopic to its reverse. -/
theorem exists_fixedEndIsotopic_turnOver (T : TangleB a c) (j : Fin c)
    (hreg : ∀ t, proj (deriv (T.circle j) t) ≠ 0)
    (hj : ∀ t, proj (T.circle j t) ∉ T.crossings) :
    ∃ (y : ℝ) (hy1 : -1 < y) (hy2 : y < 1),
      (T.replaceCircle j (relevel (T.loopCurve j false) fun _ => y)
        (T.canReplace_relevel j hreg hj false _ contDiff_const (fun _ => rfl) (fun _ => hy1)
          (fun _ => hy2))).FixedEndIsotopic
      (T.replaceCircle j (relevel (T.loopCurve j true) fun _ => y)
        (T.canReplace_relevel j hreg hj true _ contDiff_const (fun _ => rfl) (fun _ => hy1)
          (fun _ => hy2))) := by
  obtain ⟨η, hη0, hη2, hη⟩ := T.exists_depth_margin j
  have hw := T.width_pos
  have hh := T.height_pos
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨-1 + η / 2, by linarith, by linarith, ?_⟩
  have hv0 : Diagram.vertProj (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    fin_cases i <;> simp [Diagram.vertProj]
  -- the flattened component as a knot with an embedded projection
  let K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Knot.Link.ofContDiff (fun _ => T.frontCurve j) (fun _ => T.contDiff_frontCurve j)
      (fun _ => T.frontCurve_periodic j)
      (fun _ θ h0 => T.vertProj_deriv_frontCurve_ne_zero j hreg θ (by rw [h0]; exact hv0))
      (fun i i' s t h => ⟨Subsingleton.elim i i',
        T.frontCurve_vertProj_injective j hj (congrArg Diagram.vertProj h)⟩)
  obtain ⟨G, hG, hG0, hG1⟩ := isotopic_reverse_of_vertProj_injective K
    (fun _ θ => T.vertProj_deriv_frontCurve_ne_zero j hreg θ)
    (fun i i' s t h => ⟨Subsingleton.elim i i', T.frontCurve_vertProj_injective j hj h⟩)
  have hGs : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 0 p.2 :=
    Knot.Link.contMDiff_prod_iff_contDiff.1 (hG 0)
  -- the isotopy, carried into the slab in front of the tangle
  let δ : ℝ → ℝ → ℝ × ℝ × ℝ := fun s t =>
    slabMap T.width T.height η (G s 0 (2 * Real.pi * t))
  have hδ : ContDiff ℝ ∞ fun p : ℝ × ℝ => δ p.1 p.2 :=
    contDiff_slabMap_comp _ _ _
      (hGs.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
  have hdepth : ∀ s t, (δ s t).2.1 < -1 + η := fun s t => by
    show -1 + squeeze η _ < -1 + η
    linarith [squeeze_lt hη0 (G s 0 (2 * Real.pi * t) 2)]
  have hcan : ∀ s, T.CanReplace j (δ s) := by
    intro s
    have hc : ContDiff ℝ ∞ fun t : ℝ => G s 0 (2 * Real.pi * t) :=
      ((G s).contDiff 0).comp (contDiff_const.mul contDiff_id)
    refine ⟨contDiff_slabMap_comp _ _ _ hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      show slabMap _ _ _ (G s 0 (2 * Real.pi * (t + 1))) = slabMap _ _ _ (G s 0 (2 * Real.pi * t))
      rw [mul_add, mul_one, (G s).periodic 0]
    · intro t
      have hd : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hG' : HasDerivAt (G s 0) (deriv (G s 0) (2 * Real.pi * t)) (2 * Real.pi * t) :=
        (((G s).contDiff 0).differentiable (by simp)).differentiableAt.hasDerivAt
      exact deriv_slabMap_comp_ne_zero hw hh hη0 (hG'.scomp t hd)
        (smul_ne_zero hpi ((G s).deriv_ne_zero 0 _))
    · intro t ht t' ht' he
      obtain ⟨-, k, hk⟩ := (G s).injective (slabMap_injective hw hh hη0 he)
      have hk' : t - t' = k := by
        have : 2 * Real.pi * (t - t') = 2 * Real.pi * k := by linarith
        exact mul_left_cancel₀ hpi this
      have h1 : (k : ℝ) < 1 := by rw [← hk']; linarith [ht.1, ht.2, ht'.1, ht'.2]
      have h2 : (-1 : ℝ) < k := by rw [← hk']; linarith [ht.1, ht.2, ht'.1, ht'.2]
      have h3 : k < 1 := by exact_mod_cast h1
      have h4 : -1 < k := by exact_mod_cast h2
      have h5 : k = 0 := by omega
      rw [h5, Int.cast_zero] at hk'
      linarith
    · intro t
      exact ⟨squeeze_pos hw _, squeeze_lt hw _,
        by show -1 < -1 + squeeze η _; linarith [squeeze_pos hη0 (G s 0 (2 * Real.pi * t) 2)],
        by linarith [hdepth s t], squeeze_pos hh _, squeeze_lt hh _⟩
    · intro i t ht t' he
      have h1 := hη _ (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
      rw [he] at h1
      linarith [hdepth s t']
    · intro j' hj' t t' he
      have h1 := hη _ (Or.inr (mem_iUnion.2 ⟨j', t, rfl⟩))
      rw [he] at h1
      linarith [hdepth s t']
  have key := T.fixedEndIsotopic_replaceCircle j δ hδ hcan
  have e0 : T.replaceCircle j (relevel (T.loopCurve j false) fun _ => -1 + η / 2)
      (T.canReplace_relevel j hreg hj false _ contDiff_const (fun _ => rfl)
        (fun _ => by linarith) (fun _ => by linarith)) = T.replaceCircle j (δ 0) (hcan 0) := by
    refine eq_replaceCircle (hcan 0) rfl rfl (fun i t => rfl) (fun t => ?_) (fun j' hj' t => ?_)
    · rw [replaceCircle_circle_self]
      show ((T.circle j t).1, -1 + η / 2, (T.circle j t).2.2) =
        slabMap T.width T.height η (G 0 0 (2 * Real.pi * t))
      rw [hG0]
      show _ = (squeeze T.width (T.frontCurve j (2 * Real.pi * t) 0),
        -1 + squeeze η (T.frontCurve j (2 * Real.pi * t) 2),
        squeeze T.height (T.frontCurve j (2 * Real.pi * t) 1))
      rw [squeeze_frontCurve_zero, squeeze_frontCurve_one, frontCurve_two, squeeze_zero,
        mul_div_cancel_left₀ t hpi]
    · rw [replaceCircle_circle_of_ne _ _ _ _ hj']
  have e1 : T.replaceCircle j (relevel (T.loopCurve j true) fun _ => -1 + η / 2)
      (T.canReplace_relevel j hreg hj true _ contDiff_const (fun _ => rfl)
        (fun _ => by linarith) (fun _ => by linarith)) = T.replaceCircle j (δ 1) (hcan 1) := by
    refine eq_replaceCircle (hcan 1) rfl rfl (fun i t => rfl) (fun t => ?_) (fun j' hj' t => ?_)
    · rw [replaceCircle_circle_self]
      show ((T.circle j (-t)).1, -1 + η / 2, (T.circle j (-t)).2.2) =
        slabMap T.width T.height η (G 1 0 (2 * Real.pi * t))
      rw [hG1]
      show _ = (squeeze T.width (T.frontCurve j (-(2 * Real.pi * t)) 0),
        -1 + squeeze η (T.frontCurve j (-(2 * Real.pi * t)) 2),
        squeeze T.height (T.frontCurve j (-(2 * Real.pi * t)) 1))
      rw [squeeze_frontCurve_zero, squeeze_frontCurve_one, frontCurve_two, squeeze_zero,
        neg_div, mul_div_cancel_left₀ t hpi]
    · rw [replaceCircle_circle_of_ne _ _ _ _ hj']
  rw [e0, e1]
  exact key

/-! ### Reversing closed components without crossings -/

/-- **A closed component without crossings may be reversed.**  If the `j`-th closed component
of a tangle passes through no crossing of the diagram and has a regular projection, the tangle
with this component run backwards is fixed-end isotopic to the tangle: the component is moved
in front of the tangle, turned over there, and moved back. -/
theorem fixedEndIsotopic_reverse_loop (T : TangleB a c) (j : Fin c)
    (hreg : ∀ t, proj (deriv (T.circle j) t) ≠ 0)
    (hj : ∀ t, proj (T.circle j t) ∉ T.crossings) :
    T.FixedEndIsotopic (T.reverse (fun _ => false) fun j' => decide (j' = j)) := by
  obtain ⟨y, hy1, hy2, hB⟩ := T.exists_fixedEndIsotopic_turnOver j hreg hj
  have hA0 := T.fixedEndIsotopic_flatten j hreg hj false y hy1 hy2
  have hA1 := T.fixedEndIsotopic_flatten j hreg hj true y hy1 hy2
  have e0 : T.reverse (fun _ => false) (fun j' => decide (j' = j) && false) = T := by
    simp only [Bool.and_false]
    exact reverse_false T
  have e1 : (fun j' => decide (j' = j) && true) = fun j' => decide (j' = j) := by
    funext j'
    simp
  rw [e0] at hA0
  rw [e1] at hA1
  exact hA0.trans (hB.trans hA1.symm)

/-- The crossings of the diagram of a tangle do not change when components are reversed. -/
theorem crossings_reverse (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    (T.reverse s r).crossings = T.crossings := by
  unfold crossings
  rw [carrier_reverse]

/-- **Closed components without crossings may be reversed.**  A tangle with any of its closed
components that pass through no crossing of the diagram, and have a regular projection, run
backwards is fixed-end isotopic to the tangle. -/
theorem fixedEndIsotopic_reverse_loops (T : TangleB a c) (r : Fin c → Bool)
    (hreg : ∀ j, r j = true → ∀ t, proj (deriv (T.circle j) t) ≠ 0)
    (hr : ∀ j, r j = true → ∀ t, proj (T.circle j t) ∉ T.crossings) :
    T.FixedEndIsotopic (T.reverse (fun _ => false) r) := by
  classical
  suffices key : ∀ s : Finset (Fin c), (∀ j ∈ s, ∀ t, proj (deriv (T.circle j) t) ≠ 0) →
      (∀ j ∈ s, ∀ t, proj (T.circle j t) ∉ T.crossings) →
      T.FixedEndIsotopic (T.reverse (fun _ => false) fun j => decide (j ∈ s)) by
    have h := key (Finset.univ.filter fun j => r j = true)
      (fun j hj => hreg j (Finset.mem_filter.1 hj).2) (fun j hj => hr j (Finset.mem_filter.1 hj).2)
    have e : (fun j => decide (j ∈ Finset.univ.filter fun j => r j = true)) = r := by
      funext j
      simp
    rwa [e] at h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    have e : (fun j : Fin c => decide (j ∈ (∅ : Finset (Fin c)))) = fun _ => false := by
      funext j
      simp
    rw [e, reverse_false]
    exact FixedEndIsotopic.refl T
  | insert j s hjs ih =>
    intro h1 h2
    have hs := ih (fun k hk => h1 k (Finset.mem_insert_of_mem hk))
      (fun k hk => h2 k (Finset.mem_insert_of_mem hk))
    set S := T.reverse (fun _ => false) fun k => decide (k ∈ s) with hS
    have hcj : S.circle j = T.circle j := by
      funext t
      show T.circle j (negParam (decide (j ∈ s)) t) = T.circle j t
      simp [hjs, negParam]
    have hstep := S.fixedEndIsotopic_reverse_loop j
      (by rw [hcj]; exact h1 j (Finset.mem_insert_self j s))
      (by rw [hcj, hS, crossings_reverse]; exact h2 j (Finset.mem_insert_self j s))
    have e : S.reverse (fun _ => false) (fun k => decide (k = j)) =
        T.reverse (fun _ => false) fun k => decide (k ∈ insert j s) := by
      refine ext_of rfl rfl (fun i t => rfl) (fun k t => ?_)
      show T.circle k (negParam (decide (k ∈ s)) (negParam (decide (k = j)) t)) =
        T.circle k (negParam (decide (k ∈ insert j s)) t)
      by_cases hk : k = j
      · subst hk
        simp [hjs, negParam]
      · simp [hk, negParam]
    rw [e] at hstep
    exact hs.trans hstep

end TangleB
