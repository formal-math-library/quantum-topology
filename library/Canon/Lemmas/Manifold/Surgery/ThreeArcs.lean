/-
Three arcs: the trace of the surgery that removes a zero-sphere from two zero-spheres.
-/
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.Manifold.Surgery.ZeroSphere
import Canon.Lemmas.Manifold.Surgery.TwoLines
import Canon.Lemmas.Manifold.IccCollar
import Canon.Lemmas.Manifold.IccCurve

/-!
# Three arcs

Let `M = S⁰ ⊔ S⁰` be two zero-spheres, with points `A₊, A₋` and `B₊, B₋`, and let `S` be the
framed `0`-sphere `S⁰ × D⁰ → M`, `(x, y) ↦ -x`, whose image is the first zero-sphere.  Surgery
along `S` removes the first zero-sphere: `M(S) = S⁰`, with points `N₊, N₋`.  The trace of this
surgery is a union of three arcs `X = [0, 1] ⊔ [0, 1] ⊔ [0, 1]`:

* the first arc joins `A₊` to `A₋`: it is the union of the two segments `A₊ × [0, 1]` and
  `A₋ × [0, 1]` of the cylinder `M × [0, 1]`, placed on its thirds `[0, 1/3]` and `[2/3, 1]`,
  and of the `1`-handle `D¹ × D⁰`, placed on its middle third;
* the second arc is the segment `B₊ × [0, 1]`, from `B₊` to `N₊`;
* the third arc is the segment `B₋ × [0, 1]`, from `B₋` to `N₋`.

The file provides the pieces of this trace and their properties, over the abbreviations
`Manifold.ThreeArcs.ZeroSphere` for `S⁰`, `Manifold.ThreeArcs.Arcs` for `X` and
`Manifold.ThreeArcs.disc` for `D¹ × D⁰`:

* `Manifold.ThreeArcs.cyl : (S⁰ ⊔ S⁰) × [0, 1] → X`, the cylinder;
* `Manifold.ThreeArcs.handle : ℝ¹ × ℝ⁰ → X`, the handle on `D¹ × D⁰`;
* `Manifold.ThreeArcs.j : (S⁰ ⊔ S⁰) ⊔ S⁰ → X`, the two ends;
* `Manifold.ThreeArcs.oX`, the orientation of `X` for which `-M ⊔ M(S)` is its oriented
  boundary: the first two arcs run in the direction of increasing parameter and the third
  against it.
-/

open scoped Manifold Topology ContDiff
open Module Metric Set

noncomputable section

namespace Manifold

namespace ThreeArcs

/-- The unit interval, a manifold with boundary of dimension `1`, as one of dimension `0 + 1`:
instance search does not identify the two numerals. -/
noncomputable local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

/-- The zero-sphere `S⁰`: the two points `1` and `-1` of the line. -/
abbrev ZeroSphere : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1

/-- The three arcs `X = [0, 1] ⊔ [0, 1] ⊔ [0, 1]`. -/
abbrev Arcs : Type :=
  unitInterval ⊕ (unitInterval ⊕ unitInterval)

/-- The two end points of an arc: two copies of the point `ℝ⁰`, the starting point on the left
and the end point on the right. -/
abbrev TwoPoints : Type :=
  EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

/-- The domain `D¹ × D⁰` of the handle, a subset of `ℝ¹ × ℝ⁰`. -/
abbrev disc : Set (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) :=
  closedBall 0 1 ×ˢ closedBall 0 1

variable {v w : ZeroSphere} {q : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)}

/-! ### The zero-sphere -/

/-- A point of the zero-sphere of positive coordinate has coordinate `1`. -/
theorem coe_apply_eq_one_of_pos (hv : 0 < v.1 0) : v.1 0 = 1 := by
  rcases coe_sphere_zero_apply_eq_one_or v with h | h
  · exact h
  · rw [h] at hv
    norm_num at hv

/-- A point of the zero-sphere whose coordinate is not positive has coordinate `-1`. -/
theorem coe_apply_eq_neg_one_of_not_pos (hv : ¬ 0 < v.1 0) : v.1 0 = -1 := by
  rcases coe_sphere_zero_apply_eq_one_or v with h | h
  · rw [h] at hv
    norm_num at hv
  · exact h

/-- Two points of the zero-sphere on the same side are equal. -/
theorem eq_of_pos_iff_pos (h : 0 < v.1 0 ↔ 0 < w.1 0) : v = w := by
  by_cases hv : 0 < v.1 0
  · exact sphere_zero_ext
      ((coe_apply_eq_one_of_pos hv).trans (coe_apply_eq_one_of_pos (h.1 hv)).symm)
  · exact sphere_zero_ext ((coe_apply_eq_neg_one_of_not_pos hv).trans
      (coe_apply_eq_neg_one_of_not_pos fun hw => hv (h.2 hw)).symm)

/-- The zero-sphere is finite. -/
theorem finite_sphere_zero : Finite ZeroSphere :=
  Finite.of_injective (fun v : ZeroSphere => 0 < v.1 0) fun _ _ h => eq_of_pos_iff_pos (iff_of_eq h)

attribute [local instance] finite_sphere_zero

/-- The norm of a vector of the line is the absolute value of its coordinate. -/
theorem norm_eq_abs_apply (u : EuclideanSpace ℝ (Fin (0 + 1))) : ‖u‖ = |u 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- The coordinate of a point of `D¹ × D⁰` lies between `-1` and `1`. -/
theorem abs_apply_le_one (hq : q ∈ disc) : |q.1 0| ≤ 1 := by
  have h : ‖q.1‖ ≤ 1 := by simpa using hq.1
  rwa [norm_eq_abs_apply] at h

/-! ### The pieces -/

/-- The cylinder `(S⁰ ⊔ S⁰) × [0, 1] → X`: the segments over the two points of the first
zero-sphere are the first third and the last third of the first arc, each starting at an end
point of the arc, and the segments over the two points of the second zero-sphere are the second
and the third arc. -/
def cyl : (ZeroSphere ⊕ ZeroSphere) × unitInterval → Arcs
  | (Sum.inl v, t) => Sum.inl (projIcc 0 1 zero_le_one
      (if 0 < v.1 0 then (t : ℝ) / 3 else 1 - (t : ℝ) / 3))
  | (Sum.inr v, t) => Sum.inr (if 0 < v.1 0 then Sum.inl t else Sum.inr t)

/-- The handle `ℝ¹ × ℝ⁰ → X`: it carries `D¹ × D⁰` onto the middle third of the first arc. -/
def handle (w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) : Arcs :=
  Sum.inl (projIcc 0 1 zero_le_one (1 / 2 + w.1 0 / 6))

/-- The two ends `(S⁰ ⊔ S⁰) ⊔ S⁰ → X`: the points of the first zero-sphere are the end points of
the first arc, those of the second zero-sphere are the starting points of the second and the
third arc, and those of the third zero-sphere are their end points. -/
def j : (ZeroSphere ⊕ ZeroSphere) ⊕ ZeroSphere → Arcs
  | Sum.inl (Sum.inl v) => Sum.inl (if 0 < v.1 0 then 0 else 1)
  | Sum.inl (Sum.inr v) => Sum.inr (if 0 < v.1 0 then Sum.inl 0 else Sum.inr 0)
  | Sum.inr v => Sum.inr (if 0 < v.1 0 then Sum.inl 1 else Sum.inr 1)

/-- The orientation of the three arcs: the first two run in the direction of increasing
parameter and the third against it. -/
def oX : Orientation (𝓡∂ (0 + 1)) Arcs :=
  (Orientation.icc 0 1 : Orientation (𝓡∂ (0 + 1)) unitInterval).sum
    ((Orientation.icc 0 1 : Orientation (𝓡∂ (0 + 1)) unitInterval).sum
      (-(Orientation.icc 0 1 : Orientation (𝓡∂ (0 + 1)) unitInterval)))

/-- Over the point of positive coordinate of the first zero-sphere the cylinder is the first
third of the first arc. -/
theorem cyl_inl_of_pos (hv : 0 < v.1 0) (t : unitInterval) :
    cyl (Sum.inl v, t) = Sum.inl (projIcc 0 1 zero_le_one ((t : ℝ) / 3)) :=
  congrArg (fun s : ℝ => (Sum.inl (projIcc 0 1 zero_le_one s) : Arcs)) (if_pos hv)

/-- Over the point of negative coordinate of the first zero-sphere the cylinder is the last
third of the first arc, run backwards. -/
theorem cyl_inl_of_not_pos (hv : ¬ 0 < v.1 0) (t : unitInterval) :
    cyl (Sum.inl v, t) = Sum.inl (projIcc 0 1 zero_le_one (1 - (t : ℝ) / 3)) :=
  congrArg (fun s : ℝ => (Sum.inl (projIcc 0 1 zero_le_one s) : Arcs)) (if_neg hv)

/-- Over the point of positive coordinate of the second zero-sphere the cylinder is the second
arc. -/
theorem cyl_inr_of_pos (hv : 0 < v.1 0) (t : unitInterval) :
    cyl (Sum.inr v, t) = Sum.inr (Sum.inl t) :=
  congrArg (fun s : unitInterval ⊕ unitInterval => (Sum.inr s : Arcs)) (if_pos hv)

/-- Over the point of negative coordinate of the second zero-sphere the cylinder is the third
arc. -/
theorem cyl_inr_of_not_pos (hv : ¬ 0 < v.1 0) (t : unitInterval) :
    cyl (Sum.inr v, t) = Sum.inr (Sum.inr t) :=
  congrArg (fun s : unitInterval ⊕ unitInterval => (Sum.inr s : Arcs)) (if_neg hv)

/-- A third of a point of the unit interval is a point of the unit interval. -/
theorem div_three_mem (t : unitInterval) : (t : ℝ) / 3 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- One minus a third of a point of the unit interval is a point of the unit interval. -/
theorem one_sub_div_three_mem (t : unitInterval) : 1 - (t : ℝ) / 3 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [t.2.2], by linarith [t.2.1]⟩

/-- The handle carries `D¹ × D⁰` into the unit interval. -/
theorem handle_arg_mem (hq : q ∈ disc) : 1 / 2 + q.1 0 / 6 ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le.1 (abs_apply_le_one hq)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The first arc's coordinate of a point of the cylinder over the first zero-sphere. -/
theorem cyl_inl_eq (v : ZeroSphere) (t : unitInterval) :
    ∃ s : unitInterval, cyl (Sum.inl v, t) = Sum.inl s ∧
      ((0 < v.1 0 ∧ (s : ℝ) = (t : ℝ) / 3) ∨
        (¬ 0 < v.1 0 ∧ (s : ℝ) = 1 - (t : ℝ) / 3)) := by
  by_cases hv : 0 < v.1 0
  · exact ⟨_, cyl_inl_of_pos hv t, Or.inl ⟨hv, by rw [projIcc_of_mem _ (div_three_mem t)]⟩⟩
  · exact ⟨_, cyl_inl_of_not_pos hv t,
      Or.inr ⟨hv, by rw [projIcc_of_mem _ (one_sub_div_three_mem t)]⟩⟩

/-! ### The cylinder -/

/-- The cylinder is injective. -/
theorem cyl_injective : Function.Injective cyl := by
  rintro ⟨x | x, t⟩ ⟨y | y, u⟩ h
  · obtain ⟨s, hs, hs'⟩ := cyl_inl_eq x t
    obtain ⟨r, hr, hr'⟩ := cyl_inl_eq y u
    have hsr : (s : ℝ) = r := congrArg Subtype.val (Sum.inl_injective (hs.symm.trans (h.trans hr)))
    have ht := t.2
    have hu := u.2
    rcases hs' with ⟨hx, e₁⟩ | ⟨hx, e₁⟩ <;> rcases hr' with ⟨hy, e₂⟩ | ⟨hy, e₂⟩
    · have htu : t = u := Subtype.ext (by linarith)
      rw [eq_of_pos_iff_pos (iff_of_true hx hy), htu]
    · exfalso
      linarith [ht.1, ht.2, hu.1, hu.2]
    · exfalso
      linarith [ht.1, ht.2, hu.1, hu.2]
    · have htu : t = u := Subtype.ext (by linarith)
      rw [eq_of_pos_iff_pos (iff_of_false hx hy), htu]
  · by_cases hx : 0 < x.1 0
    · rw [cyl_inl_of_pos hx] at h
      exact absurd h Sum.inl_ne_inr
    · rw [cyl_inl_of_not_pos hx] at h
      exact absurd h Sum.inl_ne_inr
  · by_cases hy : 0 < y.1 0
    · rw [cyl_inl_of_pos hy] at h
      exact absurd h Sum.inr_ne_inl
    · rw [cyl_inl_of_not_pos hy] at h
      exact absurd h Sum.inr_ne_inl
  · by_cases hx : 0 < x.1 0 <;> by_cases hy : 0 < y.1 0
    · rw [cyl_inr_of_pos hx, cyl_inr_of_pos hy] at h
      rw [eq_of_pos_iff_pos (iff_of_true hx hy), Sum.inl_injective (Sum.inr_injective h)]
    · rw [cyl_inr_of_pos hx, cyl_inr_of_not_pos hy] at h
      exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
    · rw [cyl_inr_of_not_pos hx, cyl_inr_of_pos hy] at h
      exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · rw [cyl_inr_of_not_pos hx, cyl_inr_of_not_pos hy] at h
      rw [eq_of_pos_iff_pos (iff_of_false hx hy), Sum.inr_injective (Sum.inr_injective h)]

/-- The cylinder is continuous. -/
theorem continuous_cyl : Continuous cyl := by
  refine continuous_prod_of_discrete_left.2 ?_
  rintro (v | v)
  · by_cases hv : 0 < v.1 0
    · have e : (fun t : unitInterval => cyl (Sum.inl v, t)) =
          fun t : unitInterval => (Sum.inl (projIcc 0 1 zero_le_one ((t : ℝ) / 3)) : Arcs) :=
        funext fun t => cyl_inl_of_pos hv t
      rw [e]
      exact continuous_inl.comp (continuous_projIcc.comp (continuous_subtype_val.div_const 3))
    · have e : (fun t : unitInterval => cyl (Sum.inl v, t)) =
          fun t : unitInterval => (Sum.inl (projIcc 0 1 zero_le_one (1 - (t : ℝ) / 3)) : Arcs) :=
        funext fun t => cyl_inl_of_not_pos hv t
      rw [e]
      exact continuous_inl.comp (continuous_projIcc.comp
        (continuous_const.sub (continuous_subtype_val.div_const 3)))
  · by_cases hv : 0 < v.1 0
    · have e : (fun t : unitInterval => cyl (Sum.inr v, t)) = fun t => Sum.inr (Sum.inl t) :=
        funext fun t => cyl_inr_of_pos hv t
      rw [e]
      exact continuous_inr.comp continuous_inl
    · have e : (fun t : unitInterval => cyl (Sum.inr v, t)) = fun t => Sum.inr (Sum.inr t) :=
        funext fun t => cyl_inr_of_not_pos hv t
      rw [e]
      exact continuous_inr.comp continuous_inr

/-- The cylinder is a closed embedding. -/
theorem isClosedEmbedding_cyl : Topology.IsClosedEmbedding cyl :=
  continuous_cyl.isClosedEmbedding cyl_injective

/-! ### The handle -/

/-- The handle is continuous. -/
theorem continuous_handle : Continuous handle :=
  continuous_inl.comp (continuous_projIcc.comp (continuous_const.add
    (((EuclideanSpace.proj (0 : Fin (0 + 1)) (𝕜 := ℝ)).continuous.comp
      continuous_fst).div_const 6)))

/-- The handle is continuous on `D¹ × D⁰`. -/
theorem continuousOn_handle : ContinuousOn handle disc :=
  continuous_handle.continuousOn

/-- The handle is injective on `D¹ × D⁰`. -/
theorem injOn_handle : InjOn handle disc := by
  intro q hq q' hq' h
  have h1 := congrArg Subtype.val (Sum.inl_injective h)
  rw [projIcc_of_mem _ (handle_arg_mem hq), projIcc_of_mem _ (handle_arg_mem hq')] at h1
  have h2 : q.1 0 = q'.1 0 := by
    have h3 : 1 / 2 + q.1 0 / 6 = 1 / 2 + q'.1 0 / 6 := h1
    linarith
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  ext i
  rw [Fin.fin_one_eq_zero i]
  exact h2

/-- The cylinder and the handle cover the three arcs. -/
theorem range_cyl_union_image_handle : range cyl ∪ handle '' disc = univ := by
  refine eq_univ_of_forall ?_
  rintro (s | s | s)
  · by_cases h1 : (s : ℝ) ≤ 1 / 3
    · refine Or.inl ⟨(Sum.inl sphereZeroPos, ⟨3 * (s : ℝ), by linarith [s.2.1], by linarith⟩), ?_⟩
      rw [cyl_inl_of_pos (by simp)]
      refine congrArg Sum.inl (Subtype.ext ?_)
      rw [projIcc_of_mem _ (div_three_mem _)]
      show 3 * (s : ℝ) / 3 = s
      ring
    · by_cases h2 : 2 / 3 ≤ (s : ℝ)
      · refine Or.inl ⟨(Sum.inl sphereZeroNeg,
          ⟨3 * (1 - (s : ℝ)), by linarith [s.2.2], by linarith⟩), ?_⟩
        rw [cyl_inl_of_not_pos (by simp)]
        refine congrArg Sum.inl (Subtype.ext ?_)
        rw [projIcc_of_mem _ (one_sub_div_three_mem _)]
        show 1 - 3 * (1 - (s : ℝ)) / 3 = s
        ring
      · have hmem : ((EuclideanSpace.single (0 : Fin (0 + 1)) (6 * ((s : ℝ) - 1 / 2)) :
            EuclideanSpace ℝ (Fin (0 + 1))), (0 : EuclideanSpace ℝ (Fin 0))) ∈ disc := by
          refine ⟨?_, by simp⟩
          rw [mem_closedBall_zero_iff, norm_eq_abs_apply, abs_le]
          simp only [PiLp.single_apply, if_true]
          exact ⟨by linarith, by linarith⟩
        refine Or.inr ⟨_, hmem, ?_⟩
        refine congrArg Sum.inl (Subtype.ext ?_)
        rw [projIcc_of_mem _ (handle_arg_mem hmem)]
        simp only [PiLp.single_apply, if_true]
        ring
  · exact Or.inl ⟨(Sum.inr sphereZeroPos, s), cyl_inr_of_pos (by simp) s⟩
  · exact Or.inl ⟨(Sum.inr sphereZeroNeg, s), cyl_inr_of_not_pos (by simp) s⟩

/-- On `S⁰ × D⁰` the handle is the end of the cylinder over the framed sphere
`(x, y) ↦ -x`. -/
theorem handle_eq_cyl (p : ZeroSphere × closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :
    handle (p.1, p.2) = cyl (Sum.inl (-p.1), 1) := by
  by_cases hp : 0 < p.1.1 0
  · have h1 := coe_apply_eq_one_of_pos hp
    have hneg : ¬ 0 < (-p.1).1 0 := by
      simp [h1]
    rw [cyl_inl_of_not_pos hneg]
    refine congrArg Sum.inl (congrArg _ ?_)
    show 1 / 2 + p.1.1 0 / 6 = 1 - ((1 : unitInterval) : ℝ) / 3
    rw [h1]
    norm_num
  · have h1 := coe_apply_eq_neg_one_of_not_pos hp
    have hpos : 0 < (-p.1).1 0 := by
      simp [h1]
    rw [cyl_inl_of_pos hpos]
    refine congrArg Sum.inl (congrArg _ ?_)
    show 1 / 2 + p.1.1 0 / 6 = ((1 : unitInterval) : ℝ) / 3
    rw [h1]
    norm_num

/-- The cylinder and the handle meet only along `S⁰ × D⁰`. -/
theorem norm_eq_one_of_cyl_eq_handle (z : (ZeroSphere ⊕ ZeroSphere) × unitInterval)
    (q : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) (hq : q ∈ disc)
    (h : cyl z = handle q) : ‖q.1‖ = 1 := by
  have hq1 := abs_le.1 (abs_apply_le_one hq)
  rw [norm_eq_abs_apply]
  obtain ⟨x | x, t⟩ := z
  · obtain ⟨s, hs, hs'⟩ := cyl_inl_eq x t
    have h1 : (s : ℝ) = 1 / 2 + q.1 0 / 6 := by
      have h2 := congrArg Subtype.val (Sum.inl_injective (hs.symm.trans h))
      rwa [projIcc_of_mem _ (handle_arg_mem hq)] at h2
    have ht := t.2
    rcases hs' with ⟨-, e⟩ | ⟨-, e⟩
    · have h3 : q.1 0 = -1 := by linarith [ht.1, ht.2]
      rw [h3]
      norm_num
    · have h3 : q.1 0 = 1 := by linarith [ht.1, ht.2]
      rw [h3]
      norm_num
  · by_cases hx : 0 < x.1 0
    · rw [cyl_inr_of_pos hx] at h
      exact absurd h Sum.inr_ne_inl
    · rw [cyl_inr_of_not_pos hx] at h
      exact absurd h Sum.inr_ne_inl

/-! ### Smoothness of the cylinder and of the handle -/

/-- A map into the unit interval has injective differential at a point where its composite with
the inclusion of the interval into the line has. -/
theorem injective_mfderiv_of_subtypeVal_comp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] {G : P → unitInterval} {p : P}
    (hG : MDifferentiableAt J (𝓡∂ 1) G p)
    (h : Function.Injective (mfderiv J 𝓘(ℝ) (fun q => (G q : ℝ)) p)) :
    Function.Injective (mfderiv J (𝓡∂ 1) G p) := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (G p) :=
    (contMDiff_subtypeVal_Icc (n := 1) (G p)).mdifferentiableAt one_ne_zero
  have hcomp : mfderiv J 𝓘(ℝ) (Subtype.val ∘ G) p =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (G p)).comp (mfderiv J (𝓡∂ 1) G p) :=
    mfderiv_comp p hval hG
  intro v w hvw
  refine h ?_
  change mfderiv J 𝓘(ℝ) (Subtype.val ∘ G) p v = mfderiv J 𝓘(ℝ) (Subtype.val ∘ G) p w
  rw [hcomp]
  exact congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (G p)) hvw

/-- A smooth real function that maps the unit interval into itself induces a self-map of the
unit interval whose differential is injective wherever the derivative of the function is not
zero. -/
theorem injective_mfderiv_projIcc_comp_val {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1) (t : unitInterval) (hd : deriv g t ≠ 0) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (g t)) t) := by
  refine injective_mfderiv_of_subtypeVal_comp
    ((contMDiff_projIcc_comp_val hg hmem t).mdifferentiableAt (by simp)) ?_
  have e : (fun q : unitInterval => ((projIcc (0 : ℝ) 1 zero_le_one (g q) : unitInterval) : ℝ)) =
      fun q : Icc (0 : ℝ) 1 => g q :=
    funext fun q => by rw [projIcc_of_mem _ (hmem q q.2)]
  rw [e]
  exact injective_mfderiv_comp_subtypeVal_Icc t (hg.differentiable (by simp) _) hd

/-- Over a point `x` of `S⁰ ⊔ S⁰` the cylinder is a map `F` of the unit interval; if `F` is
smooth with injective differentials, so is the cylinder at the points over `x`. -/
theorem cyl_slice {F : unitInterval → Arcs} (hF : ContMDiff (𝓡∂ 1) (𝓡∂ (0 + 1)) ∞ F)
    (hF' : ∀ t, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ (0 + 1)) F t)) (x : ZeroSphere ⊕ ZeroSphere)
    (hx : ∀ t, cyl (x, t) = F t) (t : unitInterval) :
    ContMDiffAt ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ (0 + 1)) ∞ cyl (x, t) ∧
      Function.Injective (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ (0 + 1)) cyl (x, t)) := by
  have he : cyl =ᶠ[𝓝 (x, t)] F ∘ Prod.snd := by
    have hopen : IsOpen {w : (ZeroSphere ⊕ ZeroSphere) × unitInterval | w.1 = x} :=
      (isOpen_discrete {x}).preimage continuous_fst
    filter_upwards [hopen.mem_nhds rfl] with w hw
    obtain ⟨y, u⟩ := w
    obtain rfl : y = x := hw
    exact hx u
  have hsnd : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : (ZeroSphere ⊕ ZeroSphere) × unitInterval → unitInterval) (x, t) :=
    mdifferentiableAt_snd
  refine ⟨((hF.comp contMDiff_snd) (x, t)).congr_of_eventuallyEq he, ?_⟩
  rw [he.mfderiv_eq, mfderiv_comp (x, t) ((hF t).mdifferentiableAt (by simp)) hsnd, mfderiv_snd]
  exact (hF' t).comp fun a b hab => Prod.ext (Subsingleton.elim _ _) hab

/-- The cylinder is smooth, with injective differential, at every point. -/
theorem contMDiffAt_cyl_and_injective_mfderiv (z : (ZeroSphere ⊕ ZeroSphere) × unitInterval) :
    ContMDiffAt ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ (0 + 1)) ∞ cyl z ∧
      Function.Injective (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ (0 + 1)) cyl z) := by
  obtain ⟨x | x, t⟩ := z
  · by_cases hx : 0 < x.1 0
    · have hg : ContDiff ℝ ∞ (fun s : ℝ => s / 3) := contDiff_id.div_const 3
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s / 3 ∈ Icc (0 : ℝ) 1 := fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine cyl_slice
        (F := Sum.inl ∘ fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) / 3))
        (ContMDiff.inl.comp (contMDiff_projIcc_comp_val hg hmem)) (fun u => ?_) (Sum.inl x)
        (fun u => cyl_inl_of_pos hx u) t
      have e : mfderiv (𝓡∂ 1) (𝓡∂ (0 + 1))
          ((Sum.inl : unitInterval → Arcs) ∘
            fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) / 3)) u =
          mfderiv (𝓡∂ 1) (𝓡∂ 1)
            (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) / 3)) u :=
        mfderiv_inl_comp _ u
      rw [e]
      exact injective_mfderiv_projIcc_comp_val hg hmem u (by simp)
    · have hg : ContDiff ℝ ∞ (fun s : ℝ => 1 - s / 3) :=
        contDiff_const.sub (contDiff_id.div_const 3)
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s / 3 ∈ Icc (0 : ℝ) 1 := fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      refine cyl_slice
        (F := Sum.inl ∘ fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (1 - (t : ℝ) / 3))
        (ContMDiff.inl.comp (contMDiff_projIcc_comp_val hg hmem)) (fun u => ?_) (Sum.inl x)
        (fun u => cyl_inl_of_not_pos hx u) t
      have e : mfderiv (𝓡∂ 1) (𝓡∂ (0 + 1))
          ((Sum.inl : unitInterval → Arcs) ∘
            fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (1 - (t : ℝ) / 3)) u =
          mfderiv (𝓡∂ 1) (𝓡∂ 1)
            (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (1 - (t : ℝ) / 3)) u :=
        mfderiv_inl_comp _ u
      rw [e]
      exact injective_mfderiv_projIcc_comp_val hg hmem u (by simp)
  · by_cases hx : 0 < x.1 0
    · refine cyl_slice (F := (Sum.inr : unitInterval ⊕ unitInterval → Arcs) ∘ Sum.inl)
        (ContMDiff.inr.comp ContMDiff.inl) (fun u => ?_) (Sum.inr x)
        (fun u => cyl_inr_of_pos hx u) t
      have e : mfderiv (𝓡∂ 1) (𝓡∂ (0 + 1))
          ((Sum.inr : unitInterval ⊕ unitInterval → Arcs) ∘ Sum.inl) u =
          mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : unitInterval → unitInterval) u :=
        (mfderiv_inr_comp _ u).trans (mfderiv_inl_comp id u)
      rw [e, mfderiv_id]
      exact Function.injective_id
    · refine cyl_slice (F := (Sum.inr : unitInterval ⊕ unitInterval → Arcs) ∘ Sum.inr)
        (ContMDiff.inr.comp ContMDiff.inr) (fun u => ?_) (Sum.inr x)
        (fun u => cyl_inr_of_not_pos hx u) t
      have e : mfderiv (𝓡∂ 1) (𝓡∂ (0 + 1))
          ((Sum.inr : unitInterval ⊕ unitInterval → Arcs) ∘ Sum.inr) u =
          mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : unitInterval → unitInterval) u :=
        (mfderiv_inr_comp _ u).trans (mfderiv_inr_comp id u)
      rw [e, mfderiv_id]
      exact Function.injective_id

/-- The cylinder is smooth at every point. -/
theorem contMDiffAt_cyl (z : (ZeroSphere ⊕ ZeroSphere) × unitInterval) :
    ContMDiffAt ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ (0 + 1)) ∞ cyl z :=
  (contMDiffAt_cyl_and_injective_mfderiv z).1

/-- The differential of the cylinder is injective at every point. -/
theorem injective_mfderiv_cyl (z : (ZeroSphere ⊕ ZeroSphere) × unitInterval) :
    Function.Injective (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ (0 + 1)) cyl z) :=
  (contMDiffAt_cyl_and_injective_mfderiv z).2

/-- The points of coordinate between `-3` and `3` form an open set. -/
theorem isOpen_abs_apply_lt_three :
    IsOpen {w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0) | |w.1 0| < 3} :=
  isOpen_lt (continuous_abs.comp
    ((EuclideanSpace.proj (0 : Fin (0 + 1)) (𝕜 := ℝ)).continuous.comp continuous_fst))
    continuous_const

/-- Every point of `D¹ × D⁰` has coordinate between `-3` and `3`. -/
theorem abs_apply_lt_three (hq : q ∈ disc) : |q.1 0| < 3 :=
  lt_of_le_of_lt (abs_apply_le_one hq) (by norm_num)

/-- The coordinate of the handle on the first arc is smooth at the points of coordinate between
`-3` and `3`. -/
theorem contMDiffAt_projIcc_handle (hq : |q.1 0| < 3) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ 1) ∞
      (fun w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0) =>
        projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + w.1 0 / 6)) q := by
  have hℓ : ContDiff ℝ ∞
      (fun w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0) => 1 / 2 + w.1 0 / 6) :=
    contDiff_const.add (((EuclideanSpace.proj (0 : Fin (0 + 1)) (𝕜 := ℝ)).contDiff.comp
      contDiff_fst).div_const 6)
  have hmaps : MapsTo
      (fun w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0) => 1 / 2 + w.1 0 / 6)
      {w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0) | |w.1 0| < 3}
      (Icc (0 : ℝ) 1) := fun w hw => by
    have h := abs_lt.1 (show |w.1 0| < 3 from hw)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp hℓ.contMDiff.contMDiffOn
    hmaps).contMDiffAt (isOpen_abs_apply_lt_three.mem_nhds hq)

/-- The handle is smooth at the points of coordinate between `-3` and `3`. -/
theorem contMDiffAt_handle (hq : |q.1 0| < 3) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ (0 + 1)) ∞
      handle q :=
  (ContMDiff.inl (M := unitInterval) (M' := unitInterval ⊕ unitInterval)
    (I := 𝓡∂ (0 + 1)) (n := ∞)).contMDiffAt.comp q (contMDiffAt_projIcc_handle hq)

/-- The handle is smooth on `D¹ × D⁰`. -/
theorem contMDiffWithinAt_handle (hq : q ∈ disc) :
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0))
      (𝓡∂ (0 + 1)) ∞ handle disc q :=
  (contMDiffAt_handle (abs_apply_lt_three hq)).contMDiffWithinAt

/-- The differential of the handle is injective at the points of coordinate between `-3` and
`3`. -/
theorem injective_mfderiv_handle (hq : |q.1 0| < 3) :
    Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ (0 + 1))
        handle q) := by
  have e : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ (0 + 1))
      handle q =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ 1)
        (fun w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0) =>
          projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + w.1 0 / 6)) q :=
    mfderiv_inl_comp (I := 𝓡∂ (0 + 1)) (M' := unitInterval ⊕ unitInterval) _ q
  rw [e]
  refine injective_mfderiv_of_subtypeVal_comp
    ((contMDiffAt_projIcc_handle hq).mdifferentiableAt (by simp)) ?_
  set L : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0) →L[ℝ] ℝ :=
    (1 / 6 : ℝ) • ((EuclideanSpace.proj (0 : Fin (0 + 1)) (𝕜 := ℝ)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (0 + 1))) (EuclideanSpace ℝ (Fin 0))))
  have hev : (fun w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0) =>
      ((projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + w.1 0 / 6) : unitInterval) : ℝ)) =ᶠ[𝓝 q]
        fun w => 1 / 2 + L w := by
    filter_upwards [isOpen_abs_apply_lt_three.mem_nhds hq] with w hw
    have h := abs_lt.1 (show |w.1 0| < 3 from hw)
    rw [projIcc_of_mem _ ⟨by linarith [h.1], by linarith [h.2]⟩]
    show 1 / 2 + w.1 0 / 6 = 1 / 2 + (1 / 6 : ℝ) * w.1 0
    ring
  have hd : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0) => 1 / 2 + L w) L q :=
    L.hasFDerivAt.const_add (1 / 2)
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv, hd.fderiv]
  intro a b hab
  have h1 : (1 / 6 : ℝ) * a.1 0 = (1 / 6 : ℝ) * b.1 0 := hab
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  ext i
  rw [Fin.fin_one_eq_zero i]
  linarith

/-- The differential of the handle within `D¹ × D⁰` is injective. -/
theorem injective_mfderivWithin_handle (hq : q ∈ disc) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0))
        (𝓡∂ (0 + 1)) handle disc q) := by
  have hconv : Convex ℝ disc := (convex_closedBall 0 1).prod (convex_closedBall 0 1)
  have hint : (interior disc).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [interior_prod_eq]
    exact ⟨ball_subset_interior_closedBall (mem_ball_self one_pos),
      ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  have hu : UniqueMDiffWithinAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin 0)) disc q :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_convex hconv hint q hq)
  rw [mfderivWithin_eq_mfderiv hu
    ((contMDiffAt_handle (abs_apply_lt_three hq)).mdifferentiableAt (by simp))]
  exact injective_mfderiv_handle (abs_apply_lt_three hq)

/-! ### The ends -/

/-- The first end is the bottom of the cylinder. -/
theorem j_inl (x : ZeroSphere ⊕ ZeroSphere) : j (Sum.inl x) = cyl (x, 0) := by
  rcases x with v | v
  · by_cases hv : 0 < v.1 0
    · rw [cyl_inl_of_pos hv]
      refine (congrArg Sum.inl (if_pos hv)).trans (congrArg Sum.inl (Subtype.ext ?_))
      rw [projIcc_of_mem _ (div_three_mem _)]
      simp
    · rw [cyl_inl_of_not_pos hv]
      refine (congrArg Sum.inl (if_neg hv)).trans (congrArg Sum.inl (Subtype.ext ?_))
      rw [projIcc_of_mem _ (one_sub_div_three_mem _)]
      simp
  · rfl

/-- The ends are smooth: their source has dimension zero. -/
theorem contMDiff_j : ContMDiff (𝓡 0) (𝓡∂ (0 + 1)) ∞ j :=
  Orientation.contMDiff_of_finrank_eq_zero finrank_euclideanSpace_fin
    continuous_of_discreteTopology

/-! ### The oriented boundary -/

/-- The point of the zero-sphere of positive coordinate. -/
theorem sphereZeroPos_eq (hv : 0 < v.1 0) : sphereZeroPos = v :=
  eq_of_pos_iff_pos (iff_of_true (by simp) hv)

/-- The point of the zero-sphere of negative coordinate. -/
theorem sphereZeroNeg_eq (hv : ¬ 0 < v.1 0) : sphereZeroNeg = v :=
  eq_of_pos_iff_pos (iff_of_false (by simp) hv)

/-- At its point of positive coordinate the zero-sphere carries the sign `+`. -/
theorem sphereOrientation_toFun_of_pos (hv : 0 < v.1 0) :
    (sphereOrientation 0).toFun v = (Orientation.euclidean 0).toFun 0 :=
  (sphereOrientation_zero_toFun_of_pos v hv).trans (Orientation.euclidean_zero_toFun 0).symm

/-- At its point of negative coordinate the zero-sphere carries the sign `-`. -/
theorem sphereOrientation_toFun_of_not_pos (hv : ¬ 0 < v.1 0) :
    (sphereOrientation 0).toFun v = -(Orientation.euclidean 0).toFun 0 := by
  have hv' : v.1 0 < 0 := by
    rw [coe_apply_eq_neg_one_of_not_pos hv]
    norm_num
  have h : -(sphereOrientation 0).toFun v = (Orientation.euclidean 0).toFun 0 :=
    (neg_sphereOrientation_zero_toFun_of_neg v hv').trans
      (Orientation.euclidean_zero_toFun 0).symm
  exact (neg_neg ((sphereOrientation 0).toFun v)).symm.trans (congrArg Neg.neg h)

/-- The six points of `(S⁰ ⊔ S⁰) ⊔ S⁰` listed arc by arc, each arc with its starting point and
its end point. -/
def endsFun : (ZeroSphere ⊕ ZeroSphere) ⊕ ZeroSphere → TwoPoints ⊕ (TwoPoints ⊕ TwoPoints)
  | Sum.inl (Sum.inl v) => Sum.inl (if 0 < v.1 0 then Sum.inl 0 else Sum.inr 0)
  | Sum.inl (Sum.inr v) =>
    Sum.inr (if 0 < v.1 0 then Sum.inl (Sum.inl 0) else Sum.inr (Sum.inl 0))
  | Sum.inr v => Sum.inr (if 0 < v.1 0 then Sum.inl (Sum.inr 0) else Sum.inr (Sum.inr 0))

/-- The inverse of the list `Manifold.ThreeArcs.endsFun`. -/
def endsInv : TwoPoints ⊕ (TwoPoints ⊕ TwoPoints) → (ZeroSphere ⊕ ZeroSphere) ⊕ ZeroSphere
  | Sum.inl (Sum.inl _) => Sum.inl (Sum.inl sphereZeroPos)
  | Sum.inl (Sum.inr _) => Sum.inl (Sum.inl sphereZeroNeg)
  | Sum.inr (Sum.inl (Sum.inl _)) => Sum.inl (Sum.inr sphereZeroPos)
  | Sum.inr (Sum.inl (Sum.inr _)) => Sum.inr sphereZeroPos
  | Sum.inr (Sum.inr (Sum.inl _)) => Sum.inl (Sum.inr sphereZeroNeg)
  | Sum.inr (Sum.inr (Sum.inr _)) => Sum.inr sphereZeroNeg

/-- The six points of `(S⁰ ⊔ S⁰) ⊔ S⁰` are the end points of the three arcs. -/
def endsHomeomorph :
    (ZeroSphere ⊕ ZeroSphere) ⊕ ZeroSphere ≃ₜ TwoPoints ⊕ (TwoPoints ⊕ TwoPoints) :=
  Equiv.toHomeomorphOfDiscrete
    { toFun := endsFun
      invFun := endsInv
      left_inv := by
        rintro ((v | v) | v) <;> by_cases hv : 0 < v.1 0 <;>
          simp only [endsFun, endsInv, hv, if_true, if_false] <;>
          first
          | rw [sphereZeroPos_eq hv]
          | rw [sphereZeroNeg_eq hv]
      right_inv := by
        rintro ((u | u) | (u | u) | (u | u)) <;>
          simp [endsFun, endsInv, show ¬ (1 : ℝ) < 0 by norm_num, eq_iff_true_of_subsingleton] }

/-- The homeomorphism `Manifold.ThreeArcs.endsHomeomorph` is the list
`Manifold.ThreeArcs.endsFun`. -/
theorem endsHomeomorph_apply (x : (ZeroSphere ⊕ ZeroSphere) ⊕ ZeroSphere) :
    endsHomeomorph x = endsFun x :=
  rfl

/-- The two zero-spheres with the reversed orientation, together with the zero-sphere that
results from the surgery, are the oriented boundary of the three arcs. -/
theorem isBoundary_j :
    ((-((sphereOrientation 0).sum (sphereOrientation 0))).sum (sphereOrientation 0)).IsBoundary
      j oX := by
  have h₀ : ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)).IsBoundary
      (Sum.elim (fun _ => (0 : unitInterval)) (fun _ => (1 : unitInterval)))
      (Orientation.icc 0 1 : Orientation (𝓡∂ (0 + 1)) unitInterval) :=
    Orientation.isBoundary_endpoints_icc 0 1 rfl rfl
  have h := h₀.sumMap (h₀.sumMap h₀.neg)
  have hj : j = Sum.map (Sum.elim (fun _ => (0 : unitInterval)) (fun _ => (1 : unitInterval)))
      (Sum.map (Sum.elim (fun _ => (0 : unitInterval)) (fun _ => (1 : unitInterval)))
        (Sum.elim (fun _ => (0 : unitInterval)) (fun _ => (1 : unitInterval)))) ∘
        endsHomeomorph := by
    funext x
    rcases x with (v | v) | v <;> by_cases hv : 0 < v.1 0 <;>
      simp [j, endsHomeomorph_apply, endsFun, hv]
  rw [hj]
  refine h.comp_homeomorph_of_finrank_eq_zero finrank_euclideanSpace_fin endsHomeomorph ?_
  rintro ((v | v) | v) <;> by_cases hv : 0 < v.1 0
  · have e : endsHomeomorph (Sum.inl (Sum.inl v)) = Sum.inl (Sum.inl 0) :=
      congrArg Sum.inl (if_pos hv)
    rw [e]
    exact congrArg Neg.neg (sphereOrientation_toFun_of_pos hv)
  · have e : endsHomeomorph (Sum.inl (Sum.inl v)) = Sum.inl (Sum.inr 0) :=
      congrArg Sum.inl (if_neg hv)
    rw [e]
    exact (congrArg Neg.neg (sphereOrientation_toFun_of_not_pos hv)).trans
      (neg_neg ((Orientation.euclidean 0).toFun 0))
  · have e : endsHomeomorph (Sum.inl (Sum.inr v)) = Sum.inr (Sum.inl (Sum.inl 0)) :=
      congrArg Sum.inr (if_pos hv)
    rw [e]
    exact congrArg Neg.neg (sphereOrientation_toFun_of_pos hv)
  · have e : endsHomeomorph (Sum.inl (Sum.inr v)) = Sum.inr (Sum.inr (Sum.inl 0)) :=
      congrArg Sum.inr (if_neg hv)
    rw [e]
    exact congrArg Neg.neg (sphereOrientation_toFun_of_not_pos hv)
  · have e : endsHomeomorph (Sum.inr v) = Sum.inr (Sum.inl (Sum.inr 0)) :=
      congrArg Sum.inr (if_pos hv)
    rw [e]
    exact sphereOrientation_toFun_of_pos hv
  · have e : endsHomeomorph (Sum.inr v) = Sum.inr (Sum.inr (Sum.inr 0)) :=
      congrArg Sum.inr (if_neg hv)
    rw [e]
    exact sphereOrientation_toFun_of_not_pos hv

end ThreeArcs

end Manifold
