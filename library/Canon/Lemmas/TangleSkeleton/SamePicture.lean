/-
Two tangles with one plane diagram: the tangles between them.
-/
import Canon.Topology.Knot.Tangle.Category
import Canon.Lemmas.TangleSkeleton.Circles
import Canon.Lemmas.TangleSkeleton.Rescale

/-!
# Tangles with one plane diagram

Two tangles `T` and `T'` on one skeleton that have generic projections and equal plane diagrams
have the same picture, point by point of the skeleton, and over every double point of the
picture the same point has the smaller coordinate `y` in both. The points
`(1 - a) T p + a T' p` with `0 ≤ a ≤ 1` then form a tangle with the same picture: the
coordinates `x` and `z` are those of `T`, and two points over one point of the plane keep the
order of their coordinates `y`. For boxes of one height these tangles join `T` to `T'`.

## Main definitions

* `Tangle.mix T T' a`: the tangle of the points `(1 - a) T p + a T' p`.

## Main statements

* `Tangle.toFun_one_lt_of_planeDiagram_eq`: over a double point of the picture the same point
  has the smaller coordinate `y` in two tangles with one plane diagram.
* `Tangle.mix_zero`, `Tangle.mix_one`: the tangles for `a = 0` and `a = 1` are `T` and `T'`.
* `Tangle.isGeneric_mix`: the tangles between have generic projections.
* `Tangle.contDiff_mix_circ`, `Tangle.contDiff_mix_arc`: the tangles between form a smooth
  family.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Tangle

variable {X : TangleSkeleton}

/-! ### Mixing two numbers, two vectors, two curves -/

/-- A number below two numbers is below the numbers between them. -/
theorem lt_mix {a c u v : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hu : c < u) (hv : c < v) :
    c < (1 - a) * u + a * v := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_pos.2 hu).le, mul_nonneg ha.1 (sub_pos.2 hv).le,
    ha.1, ha.2]

/-- A number above two numbers is above the numbers between them. -/
theorem mix_lt {a c u v : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hu : u < c) (hv : v < c) :
    (1 - a) * u + a * v < c := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_pos.2 hu).le, mul_nonneg ha.1 (sub_pos.2 hv).le,
    ha.1, ha.2]

/-- A coordinate of the vectors between two vectors with this coordinate in common. -/
theorem mix_apply_of_eq {a : ℝ} {u v : EuclideanSpace ℝ (Fin 3)} {k : Fin 3} (h : u k = v k) :
    ((1 - a) • u + a • v) k = u k := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← h]
  ring

/-- The points between two points of two boxes of one height, with the same coordinates `x`
and `z`, lie in the box of the width between. -/
theorem mix_mem_tangleBoxInterior {a w w' h : ℝ} {u v : EuclideanSpace ℝ (Fin 3)}
    (ha : a ∈ Icc (0 : ℝ) 1) (hu : u ∈ tangleBoxInterior w h) (hv : v ∈ tangleBoxInterior w' h)
    (h0 : u 0 = v 0) (h2 : u 2 = v 2) :
    (1 - a) • u + a • v ∈ tangleBoxInterior ((1 - a) * w + a * w') h := by
  show ((1 - a) • u + a • v) 0 ∈ Ioo 0 ((1 - a) * w + a * w') ∧
    ((1 - a) • u + a • v) 1 ∈ Ioo (-1 : ℝ) 1 ∧ ((1 - a) • u + a • v) 2 ∈ Ioo 0 h
  rw [mix_apply_of_eq h0, mix_apply_of_eq h2]
  have e1 : ((1 - a) • u + a • v) 1 = (1 - a) * u 1 + a * v 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [e1]
  exact ⟨⟨hu.1.1, lt_mix ha hu.1.2 (h0 ▸ hv.1.2)⟩,
    ⟨lt_mix ha hu.2.1.1 hv.2.1.1, mix_lt ha hu.2.1.2 hv.2.1.2⟩, hu.2.2⟩

/-- The velocity of the curves between two curves. -/
theorem deriv_mix {a t : ℝ} {f g : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) :
    deriv (fun s => (1 - a) • f s + a • g s) t = (1 - a) • deriv f t + a • deriv g t :=
  ((hf.hasDerivAt.const_smul (1 - a)).add (hg.hasDerivAt.const_smul a)).deriv

/-- A coordinate of the velocity of the curves between two curves whose velocities have this
coordinate in common. -/
theorem deriv_mix_apply {a t : ℝ} {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) {k : Fin 3}
    (hk : deriv f t k = deriv g t k) :
    deriv (fun s => (1 - a) • f s + a • g s) t k = deriv f t k := by
  rw [deriv_mix hf hg]
  exact mix_apply_of_eq hk

/-- A coordinate of the velocity of a curve is the derivative of the coordinate. -/
theorem deriv_apply_eq_deriv {t : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f t) (k : Fin 3) : deriv f t k = deriv (fun s => f s k) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv.symm

/-- Two curves with one coordinate in common have this coordinate of their velocities in
common. -/
theorem deriv_apply_eq_of_forall_eq {t : ℝ} {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) {k : Fin 3}
    (h : ∀ s, f s k = g s k) : deriv f t k = deriv g t k := by
  rw [deriv_apply_eq_deriv hf, deriv_apply_eq_deriv hg, show (fun s => f s k) = fun s => g s k
    from funext h]

/-! ### Two tangles with one plane diagram -/

/-- Tangles with one plane diagram have the same coordinates `x` and `z` at every point of the
skeleton. -/
theorem toFun_apply_eq_of_planeDiagram_eq {T T' : Tangle X}
    (hd : T.planeDiagram = T'.planeDiagram) (p : X.Point) :
    T.toFun p 0 = T'.toFun p 0 ∧ T.toFun p 2 = T'.toFun p 2 := by
  have h : T.projection p = T'.projection p := congrFun (congrArg Prod.fst hd) p
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Tangles with one plane diagram have the same upper end points. -/
theorem topX_eq_of_planeDiagram_eq {T T' : Tangle X} (hd : T.planeDiagram = T'.planeDiagram) :
    T.topX = T'.topX := by
  funext k
  have h := (toFun_apply_eq_of_planeDiagram_eq hd
    (.inr ((X.ends.symm (.inl k)).1, endPoint (X.ends.symm (.inl k)).2))).1
  rw [T.toFun_endPoint, T'.toFun_endPoint, Prod.mk.eta, Equiv.apply_symm_apply] at h
  exact h

/-- Tangles with one plane diagram have the same lower end points. -/
theorem bottomX_eq_of_planeDiagram_eq {T T' : Tangle X}
    (hd : T.planeDiagram = T'.planeDiagram) : T.bottomX = T'.bottomX := by
  funext k
  have h := (toFun_apply_eq_of_planeDiagram_eq hd
    (.inr ((X.ends.symm (.inr k)).1, endPoint (X.ends.symm (.inr k)).2))).1
  rw [T.toFun_endPoint, T'.toFun_endPoint, Prod.mk.eta, Equiv.apply_symm_apply] at h
  exact h

/-- **The crossing data fix the order over every double point**: of two points of the skeleton
over one point of the plane, the one with the smaller coordinate `y` in a tangle has the
smaller coordinate `y` in every tangle with the same plane diagram and a generic projection. -/
theorem toFun_one_lt_of_planeDiagram_eq {T T' : Tangle X} (hT' : T'.IsGeneric)
    (hd : T.planeDiagram = T'.planeDiagram) {p q : X.Point} (hne : p ≠ q)
    (hpq : T.projection p = T.projection q) (hlt : T.toFun p 1 < T.toFun q 1) :
    T'.toFun p 1 < T'.toFun q 1 := by
  have hp : p ∈ T.planeDiagram.2 := ⟨q, hne.symm, hpq.symm, hlt⟩
  rw [hd] at hp
  obtain ⟨q', hq'ne, hq', hlt'⟩ := hp
  rw [show T.projection = T'.projection from congrArg Prod.fst hd] at hpq
  rcases hT'.2.1 p q q' hpq hq'.symm with e | e | e
  · exact absurd e hne
  · exact absurd e.symm hq'ne
  · rwa [e]

/-- The points between the points of two tangles with one plane diagram are different for
different points of the skeleton. -/
theorem eq_of_mix_toFun_eq {T T' : Tangle X} (hT' : T'.IsGeneric)
    (hd : T.planeDiagram = T'.planeDiagram) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {p q : X.Point}
    (h : (1 - a) • T.toFun p + a • T'.toFun p = (1 - a) • T.toFun q + a • T'.toFun q) :
    p = q := by
  by_contra hne
  obtain ⟨px, pz⟩ := toFun_apply_eq_of_planeDiagram_eq hd p
  obtain ⟨qx, qz⟩ := toFun_apply_eq_of_planeDiagram_eq hd q
  have hx : T.toFun p 0 = T.toFun q 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simpa only [mix_apply_of_eq px, mix_apply_of_eq qx] using this
  have hz : T.toFun p 2 = T.toFun q 2 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simpa only [mix_apply_of_eq pz, mix_apply_of_eq qz] using this
  have hy : (1 - a) * T.toFun p 1 + a * T'.toFun p 1 =
      (1 - a) * T.toFun q 1 + a * T'.toFun q 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hpq : T.projection p = T.projection q := Prod.ext hx hz
  have hy' : T.toFun p 1 ≠ T.toFun q 1 := fun e => hne (T.injective (by
    show T.toFun p = T.toFun q
    ext k
    fin_cases k
    · exact hx
    · exact e
    · exact hz))
  rcases lt_or_gt_of_ne hy' with hlt | hlt
  · have hlt' := toFun_one_lt_of_planeDiagram_eq hT' hd hne hpq hlt
    have := lt_mix ha (sub_pos.2 hlt) (sub_pos.2 hlt')
    linarith
  · have hlt' := toFun_one_lt_of_planeDiagram_eq hT' hd (Ne.symm hne) hpq.symm hlt
    have := lt_mix ha (sub_pos.2 hlt) (sub_pos.2 hlt')
    linarith

/-- The velocities of the circles of two tangles with one plane diagram have the same
coordinates `x` and `z`. -/
theorem deriv_circ_apply_eq_of_planeDiagram_eq {T T' : Tangle X}
    (hd : T.planeDiagram = T'.planeDiagram) (i : Fin X.circles) (z : Circle) (t : ℝ) :
    deriv (fun t : ℝ => T.circ i (z * Circle.exp t)) t 0 =
        deriv (fun t : ℝ => T'.circ i (z * Circle.exp t)) t 0 ∧
      deriv (fun t : ℝ => T.circ i (z * Circle.exp t)) t 2 =
        deriv (fun t : ℝ => T'.circ i (z * Circle.exp t)) t 2 := by
  have key : ∀ S : Tangle X, DifferentiableAt ℝ (fun t : ℝ => S.circ i (z * Circle.exp t)) t := by
    intro S
    obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = z := ⟨Complex.arg z, Circle.exp_arg z⟩
    have h : (fun t : ℝ => S.circ i (Circle.exp θ * Circle.exp t)) =
        fun t => (fun u : ℝ => S.circ i (Circle.exp u)) (θ + t) := by
      funext t
      rw [← Circle.exp_add]
    rw [h]
    exact (((S.circ_contDiff i).differentiable (by simp)).differentiableAt).comp t
      ((differentiableAt_id).const_add θ)
  exact ⟨deriv_apply_eq_of_forall_eq (key T) (key T') fun s =>
      (toFun_apply_eq_of_planeDiagram_eq hd (.inl (i, z * Circle.exp s))).1,
    deriv_apply_eq_of_forall_eq (key T) (key T') fun s =>
      (toFun_apply_eq_of_planeDiagram_eq hd (.inl (i, z * Circle.exp s))).2⟩

/-- The velocities of the arcs of two tangles with one plane diagram have the same coordinates
`x` and `z`, also at the end points. -/
theorem deriv_arc_apply_eq_of_planeDiagram_eq {T T' : Tangle X}
    (hd : T.planeDiagram = T'.planeDiagram) (j : Fin X.arcs) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (T.arc j) s 0 = deriv (T'.arc j) s 0 ∧ deriv (T.arc j) s 2 = deriv (T'.arc j) s 2 := by
  have key : ∀ k : Fin 3, (∀ t ∈ Icc (0 : ℝ) 1, T'.arc j t k = T.arc j t k) →
      deriv (T.arc j) s k = deriv (T'.arc j) s k := by
    intro k hk
    have h1 := (T.hasDerivAt_arc_apply j k s).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have h2 := (T'.hasDerivAt_arc_apply j k s).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ (h1.congr hk (hk s hs)) h2
  exact ⟨key 0 fun t ht => (toFun_apply_eq_of_planeDiagram_eq hd (.inr (j, ⟨t, ht⟩))).1.symm,
    key 2 fun t ht => (toFun_apply_eq_of_planeDiagram_eq hd (.inr (j, ⟨t, ht⟩))).2.symm⟩

/-- A curve between two curves does not stop where the velocities of the two curves have the
same coordinates `x` and `z`, not both zero. -/
theorem deriv_mix_ne_zero {a t : ℝ} {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (h0 : deriv f t 0 = deriv g t 0) (h2 : deriv f t 2 = deriv g t 2)
    (hne : (deriv f t 0, deriv f t 2) ≠ 0) :
    deriv (fun s => (1 - a) • f s + a • g s) t ≠ 0 := by
  intro h
  refine hne (Prod.ext ?_ ?_)
  · rw [← deriv_mix_apply (a := a) hf hg h0, h]
    rfl
  · rw [← deriv_mix_apply (a := a) hf hg h2, h]
    rfl

/-! ### The tangles between -/

/-- The tangle of the points `(1 - a) T p + a T' p`, for two tangles `T` and `T'` in boxes of
one height with generic projections and one plane diagram, and `0 ≤ a ≤ 1`. -/
def mix (T T' : Tangle X) (hT : T.IsGeneric) (hT' : T'.IsGeneric) (hh : T.height = T'.height)
    (hd : T.planeDiagram = T'.planeDiagram) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : Tangle X where
  width := (1 - a) * T.width + a * T'.width
  height := T.height
  width_pos := lt_mix ha T.width_pos T'.width_pos
  height_pos := T.height_pos
  circ i z := (1 - a) • T.circ i z + a • T'.circ i z
  arc j s := (1 - a) • T.arc j s + a • T'.arc j s
  circ_contDiff i :=
    ((T.circ_contDiff i).const_smul (1 - a)).add ((T'.circ_contDiff i).const_smul a)
  arc_contDiff j := ((T.arc_contDiff j).const_smul (1 - a)).add ((T'.arc_contDiff j).const_smul a)
  circ_deriv_ne_zero i t := by
    have e := deriv_circ_apply_eq_of_planeDiagram_eq hd i 1 t
    simp only [one_mul] at e
    refine deriv_mix_ne_zero ((T.circ_contDiff i).differentiable (by simp)).differentiableAt
      ((T'.circ_contDiff i).differentiable (by simp)).differentiableAt e.1 e.2 ?_
    have h := hT.1 (.inl (i, Circle.exp t))
    have e' : T.velocity (.inl (i, Circle.exp t)) =
        deriv (fun t : ℝ => T.circ i (Circle.exp t)) t := T.deriv_circ_mul_exp i t
    rwa [e'] at h
  arc_deriv_ne_zero j s hs :=
    deriv_mix_ne_zero ((T.arc_contDiff j).differentiable (by simp)).differentiableAt
      ((T'.arc_contDiff j).differentiable (by simp)).differentiableAt
      (deriv_arc_apply_eq_of_planeDiagram_eq hd j hs).1
      (deriv_arc_apply_eq_of_planeDiagram_eq hd j hs).2 (hT.1 (.inr (j, ⟨s, hs⟩)))
  injective := by
    intro p q h
    have hF : ∀ p : X.Point, Sum.elim
        (fun p : Fin X.circles × Circle => (1 - a) • T.circ p.1 p.2 + a • T'.circ p.1 p.2)
        (fun p : Fin X.arcs × unitInterval => (1 - a) • T.arc p.1 p.2 + a • T'.arc p.1 p.2) p =
        (1 - a) • T.toFun p + a • T'.toFun p := by
      rintro (p | p) <;> rfl
    rw [hF, hF] at h
    exact eq_of_mix_toFun_eq hT' hd ha h
  topX := T.topX
  bottomX := T.bottomX
  topX_strictMono := T.topX_strictMono
  bottomX_strictMono := T.bottomX_strictMono
  topX_mem k := ⟨(T.topX_mem k).1, lt_mix ha (T.topX_mem k).2
    (topX_eq_of_planeDiagram_eq hd ▸ (T'.topX_mem k).2)⟩
  bottomX_mem k := ⟨(T.bottomX_mem k).1, lt_mix ha (T.bottomX_mem k).2
    (bottomX_eq_of_planeDiagram_eq hd ▸ (T'.bottomX_mem k).2)⟩
  arc_end j b := by
    have e : T'.arc j (if b then 1 else 0) = T.arc j (if b then 1 else 0) := by
      rw [T.arc_end, T'.arc_end, hh, topX_eq_of_planeDiagram_eq hd,
        bottomX_eq_of_planeDiagram_eq hd]
    show (1 - a) • T.arc j (if b then 1 else 0) + a • T'.arc j (if b then 1 else 0) = _
    rw [e, ← add_smul, sub_add_cancel, one_smul, T.arc_end]
  circ_mem i z := mix_mem_tangleBoxInterior ha (T.circ_mem i z) (hh ▸ T'.circ_mem i z)
    (toFun_apply_eq_of_planeDiagram_eq hd (.inl (i, z))).1
    (toFun_apply_eq_of_planeDiagram_eq hd (.inl (i, z))).2
  arc_mem j s hs := mix_mem_tangleBoxInterior ha (T.arc_mem j s hs) (hh ▸ T'.arc_mem j s hs)
    (toFun_apply_eq_of_planeDiagram_eq hd (.inr (j, ⟨s, Ioo_subset_Icc_self hs⟩))).1
    (toFun_apply_eq_of_planeDiagram_eq hd (.inr (j, ⟨s, Ioo_subset_Icc_self hs⟩))).2

variable {T T' : Tangle X} (hT : T.IsGeneric) (hT' : T'.IsGeneric) (hh : T.height = T'.height)
  (hd : T.planeDiagram = T'.planeDiagram)

/-- The tangle between depends on the number `a` only. -/
theorem mix_congr {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (e : a = b) :
    T.mix T' hT hT' hh hd a ha = T.mix T' hT hT' hh hd b hb := by
  subst e
  rfl

/-- The first of the tangles between is `T`. -/
theorem mix_zero : T.mix T' hT hT' hh hd 0 ⟨le_rfl, zero_le_one⟩ = T :=
  eq_of_fields_eq (by simp [mix]) rfl (funext fun i => funext fun z => by simp [mix])
    (funext fun j => funext fun s => by simp [mix]) rfl rfl

/-- The last of the tangles between is `T'`. -/
theorem mix_one : T.mix T' hT hT' hh hd 1 ⟨zero_le_one, le_rfl⟩ = T' :=
  eq_of_fields_eq (by simp [mix]) hh (funext fun i => funext fun z => by simp [mix])
    (funext fun j => funext fun s => by simp [mix])
    (topX_eq_of_planeDiagram_eq hd : T.topX = T'.topX)
    (bottomX_eq_of_planeDiagram_eq hd : T.bottomX = T'.bottomX)

/-- The points of the tangles between. -/
theorem mix_toFun {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (p : X.Point) :
    (T.mix T' hT hT' hh hd a ha).toFun p = (1 - a) • T.toFun p + a • T'.toFun p := by
  rcases p with p | p <;> rfl

/-- The tangles between have the picture of `T`. -/
theorem mix_projection {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (T.mix T' hT hT' hh hd a ha).projection = T.projection := by
  funext p
  obtain ⟨px, pz⟩ := toFun_apply_eq_of_planeDiagram_eq hd p
  exact Prod.ext ((congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
      (mix_toFun hT hT' hh hd ha p)).trans (mix_apply_of_eq px))
    ((congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
      (mix_toFun hT hT' hh hd ha p)).trans (mix_apply_of_eq pz))

/-- The velocities of the tangles between have the coordinates `x` and `z` of the velocity of
`T`. -/
theorem mix_velocity_apply {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (p : X.Point) :
    (T.mix T' hT hT' hh hd a ha).velocity p 0 = T.velocity p 0 ∧
      (T.mix T' hT hT' hh hd a ha).velocity p 2 = T.velocity p 2 := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · have e := deriv_circ_apply_eq_of_planeDiagram_eq hd i z 0
    have hf := differentiableAt_of_deriv_ne_zero (T.deriv_circ_mul_exp_ne_zero i z)
    have hg := differentiableAt_of_deriv_ne_zero (T'.deriv_circ_mul_exp_ne_zero i z)
    exact ⟨deriv_mix_apply hf hg e.1, deriv_mix_apply hf hg e.2⟩
  · have e := deriv_arc_apply_eq_of_planeDiagram_eq hd j s.2
    have hf := ((T.arc_contDiff j).differentiable (by simp)).differentiableAt (x := (s : ℝ))
    have hg := ((T'.arc_contDiff j).differentiable (by simp)).differentiableAt (x := (s : ℝ))
    exact ⟨deriv_mix_apply hf hg e.1, deriv_mix_apply hf hg e.2⟩

/-- The tangles between have generic projections. -/
theorem isGeneric_mix {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (T.mix T' hT hT' hh hd a ha).IsGeneric := by
  have hv := mix_velocity_apply hT hT' hh hd ha
  refine ⟨fun p => ?_, ?_, fun p q hne hpq => ?_⟩
  · rw [(hv p).1, (hv p).2]
    exact hT.1 p
  · rw [mix_projection hT hT' hh hd ha]
    exact hT.2.1
  · rw [(hv p).1, (hv p).2, (hv q).1, (hv q).2]
    rw [mix_projection hT hT' hh hd ha] at hpq
    exact hT.2.2 p q hne hpq

/-- The circles of the tangles between depend smoothly on the point and on the number `a`,
which runs through the values of a smooth function. -/
theorem contDiff_mix_circ {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ01 : ∀ u, τ u ∈ Icc (0 : ℝ) 1)
    (i : Fin X.circles) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (T.mix T' hT hT' hh hd (τ p.1) (hτ01 p.1)).circ i (Circle.exp p.2) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.circ i (Circle.exp p.2) :=
    (T.circ_contDiff i).comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => T'.circ i (Circle.exp p.2) :=
    (T'.circ_contDiff i).comp contDiff_snd
  have hτ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ p.1 := hτ.comp contDiff_fst
  exact ((contDiff_const.sub hτ').smul h1).add (hτ'.smul h2)

/-- The arcs of the tangles between depend smoothly on the point and on the number `a`, which
runs through the values of a smooth function. -/
theorem contDiff_mix_arc {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ01 : ∀ u, τ u ∈ Icc (0 : ℝ) 1)
    (j : Fin X.arcs) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (T.mix T' hT hT' hh hd (τ p.1) (hτ01 p.1)).arc j p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.arc j p.2 := (T.arc_contDiff j).comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => T'.arc j p.2 := (T'.arc_contDiff j).comp contDiff_snd
  have hτ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ p.1 := hτ.comp contDiff_fst
  exact ((contDiff_const.sub hτ').smul h1).add (hτ'.smul h2)

end Tangle
