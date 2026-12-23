/-
Transversality of the shadows of the cores of a link to the edges of a cut system of the surface.
-/
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.CoreFamily
import Canon.Lemmas.Skein.Fibred.GeneralPosition
import Canon.Lemmas.Skein.Fibred.PushGeneric

/-!
# Transversality to the edges of a cut system

Let `p : M → F` be a fibred map from an oriented three-manifold (`Skein.Fibred.IsFibred`).  An
edge of a cut system of the surface `F` is given in the base chart `e` of a fibre chart as a
compact piece `Z` of the plane, of which the points on the axis `y = 0` count.  This file moves a
core system, by a smooth family of core systems, until its shadows are regular, cross the edges
transversally, avoid finitely many given points, and have no crossing on an edge.

The move is a slide: in the fibre chart the points over a disc are translated horizontally by a
small vector, the translation being damped to zero away from the disc and from the heights of
the cores.  The component of the vector across the axis is chosen by Sard's lemma in dimension
one, the component along the axis off finitely many values; and the conditions already reached
in other fibre charts survive every small slide.

## Main definitions

* `Skein.Fibred.IsTransverseAt p e Z c`: the shadows of the curves `c` cross the axis of the
  chart `e` transversally at the points of `Z`.
* `Skein.Fibred.AvoidsAt p e P c`: the shadows avoid the points of `P`, read in the chart `e`.
* `Skein.Fibred.CrossingsOffAt p e Z c`: no crossing of the shadows lies on the axis in `Z`.
* `Skein.Fibred.slideMap ψ f μ a`: the slide by the vector `a` in the fibre chart `ψ`.

## Main results

* `Skein.Fibred.IsFibreChart.exists_pos_forall_diffeomorph_slideMap`: the slides by short
  vectors are diffeomorphisms joined to the identity.
* `Skein.Fibred.IsFibreChart.isRegularOver_slideMap`: a small slide keeps the shadows regular.
* `Skein.Fibred.IsFibreChart.exists_generic_vector`: the short vectors whose slide makes the
  shadows transverse to the axis, off finitely many points and without crossing on the axis.
* `Skein.Fibred.IsFibreChart.eventually_isTransverseAt_slideMap`,
  `Skein.Fibred.IsFibreChart.eventually_avoidsAt_slideMap`,
  `Skein.Fibred.IsFibreChart.eventually_crossingsOffAt_slideMap`: the three conditions, for
  compact sets read in any fibre chart, survive the small slides.
* `Skein.Fibred.exists_isCoreFamily_isTransverseAt`: every core system is joined by a smooth
  family of core systems to one whose shadows are regular and satisfy the three conditions for
  finitely many fibre charts, without leaving a given open set of the base.
* `Skein.Fibred.exists_isCoreSystem_isTransverseAt`: the same, with the equality of the spans of
  the classes of the framed links with these cores in the skein module.
* `Skein.Fibred.IsFibreChart.finite_setOf_proj_mem_of_isTransverseAt`: a transverse core system
  has finitely many points over an edge.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Reidemeister Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {f : EuclideanSpace ℝ (Fin 2) → ℝ} {μ : ℝ → ℝ}

/-! ### The three conditions -/

/-- The shadows of the curves `c` **cross the axis transversally** at the points of `Z`, read in
the chart `e` of the base: at every parameter whose shadow lies in the domain of `e` and is
mapped by `e` to a point of `Z` on the axis `y = 0`, the second coordinate of the shadow has
nonzero derivative. -/
def IsTransverseAt (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (Z : Set (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (c : Fin n → ℝ → M) : Prop :=
  ∀ i s, p (c i s) ∈ e.source → e (p (c i s)) ∈ Z → e (p (c i s)) 1 = 0 →
    deriv (fun t => e (p (c i t)) 1) s ≠ 0

/-- The shadows of the curves `c` **avoid** the points which the chart `e` of the base maps into
the set `P` of the plane. -/
def AvoidsAt (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (P : Set (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (c : Fin n → ℝ → M) : Prop :=
  ∀ i s, p (c i s) ∈ e.source → e (p (c i s)) ∉ P

/-- The shadows of the curves `c` have **no crossing on the axis** in `Z`, read in the chart `e`
of the base: no double point of the shadows in the domain of `e` is mapped by `e` to a point of
`Z` on the axis `y = 0`. -/
def CrossingsOffAt (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (Z : Set (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (c : Fin n → ℝ → M) : Prop :=
  ∀ y ∈ crossingSet p c, y ∈ e.source → e y ∈ Z → e y 1 ≠ 0

/-! ### The slide in a fibre chart -/

/-- The displacement of the slide in the coordinates of the fibre chart, as a function of the
vector and the point: the horizontal lift of the vector, damped by the function `f` of the
shadow and by the function `μ` of the height. -/
def slideDisp (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (f (shadowL z.2) * μ (z.2 2)) • horizLift z.1

/-- The displacement is smooth in the vector and the point. -/
theorem contDiff_slideDisp (hf : ContDiff ℝ ∞ f) (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ (slideDisp f μ) := by
  have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) =>
      f (shadowL z.2) := hf.comp (shadowL.contDiff.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) =>
      μ (z.2 2) := hμ.comp ((contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).comp contDiff_snd)
  exact (h1.mul h2).smul (horizLift.contDiff.comp contDiff_fst)

/-- The displacement by the zero vector vanishes. -/
@[simp]
theorem slideDisp_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : slideDisp f μ (0, q) = 0 := by
  simp [slideDisp]

/-- The cylinder over the closed support of `f` with heights in the closed support of `μ`: the
points outside it are not displaced. -/
def slideCyl (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | shadowL q ∈ tsupport f ∧ q 2 ∈ tsupport μ}

/-- The cylinder is compact when `f` and `μ` have compact support. -/
theorem isCompact_slideCyl (hfc : HasCompactSupport f) (hμc : HasCompactSupport μ) :
    IsCompact (slideCyl f μ) := by
  have hc2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  have hcl : IsClosed (slideCyl f μ) :=
    ((isClosed_tsupport f).preimage shadowL.continuous).inter
      ((isClosed_tsupport μ).preimage hc2)
  have hJ : Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (horizLift z.1 + z.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) :=
    (horizLift.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
  refine (hfc.prod hμc).image hJ |>.of_isClosed_subset hcl ?_
  rintro q ⟨hq1, hq2⟩
  refine ⟨(shadowL q, q 2), ⟨hq1, hq2⟩, ?_⟩
  ext i
  fin_cases i <;> simp [horizLift, shadowL]

/-- The points outside the cylinder are not displaced. -/
theorem slideDisp_of_notMem (a : EuclideanSpace ℝ (Fin 2)) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ slideCyl f μ) : slideDisp f μ (a, q) = 0 := by
  by_cases h1 : shadowL q ∈ tsupport f
  · have h2 : q 2 ∉ tsupport μ := fun h2 => hq ⟨h1, h2⟩
    have h3 : μ (q 2) = 0 := image_eq_zero_of_notMem_tsupport h2
    simp [slideDisp, h3]
  · have h3 : f (shadowL q) = 0 := image_eq_zero_of_notMem_tsupport h1
    simp [slideDisp, h3]

/-- The **slide** of `M` by the vector `a` in the chart `ψ`: the point with coordinates `q` is
moved horizontally by `a`, damped by the function `f` of its shadow and by the function `μ` of
its height; the points outside the image of the chart are not moved. -/
def slideMap (ψ : EuclideanSpace ℝ (Fin 3) → M) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) : M → M :=
  implant ψ fun q => q + slideDisp f μ (a, q)

namespace IsFibreChart

/-- The slide in the coordinates of the fibre chart. -/
theorem slideMap_apply (h : IsFibreChart o p e ψ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 3)) :
    slideMap ψ f μ a (ψ q) = ψ (q + slideDisp f μ (a, q)) :=
  h.implant_apply _ q

/-- The slide fixes the points which are not images of points of the cylinder. -/
theorem slideMap_of_notMem_image (h : IsFibreChart o p e ψ) (a : EuclideanSpace ℝ (Fin 2))
    {x : M} (hx : x ∉ ψ '' slideCyl f μ) : slideMap ψ f μ a x = x :=
  h.implant_of_notMem (fun q hq => by rw [slideDisp_of_notMem a hq, add_zero]) hx

/-- The slide by the zero vector is the identity. -/
theorem slideMap_zero (h : IsFibreChart o p e ψ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (x : M) : slideMap ψ f μ 0 x = x := by
  by_cases hx : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hx
    rw [h.slideMap_apply, slideDisp_zero, add_zero]
  · simp [slideMap, implant, hx]

/-- The slides are interior points. -/
theorem isInteriorPoint_slideMap (h : IsFibreChart o p e ψ) (a : EuclideanSpace ℝ (Fin 2))
    {x : M} (hx : I.IsInteriorPoint x) : I.IsInteriorPoint (slideMap ψ f μ a x) := by
  by_cases hr : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hr
    rw [h.slideMap_apply]
    exact h.isInteriorPoint _
  · have h1 : slideMap ψ f μ a x = x := by simp [slideMap, implant, hr]
    rw [h1]
    exact hx

/-- The slides depend smoothly on the vector and the point. -/
theorem contMDiff_slideMap [T2Space M] (h : IsFibreChart o p e ψ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod I) I ∞
      fun z : EuclideanSpace ℝ (Fin 2) × M => slideMap ψ f μ z.1 z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) =>
      z.2 + slideDisp f μ (z.1, z.2) := contDiff_snd.add ((contDiff_slideDisp hf hμ).comp
        (contDiff_fst.prodMk contDiff_snd))
  exact h.contMDiff_implant (Φ := fun a q => q + slideDisp f μ (a, q)) h1
    (isCompact_slideCyl hfc hμc) fun a q hq => by rw [slideDisp_of_notMem a hq, add_zero]

/-- **The slides by small vectors are diffeomorphisms joined to the identity.**  For every small
vector `a` there is a smooth family of diffeomorphisms `φ v` of `M` which starts at the identity
and ends at the slide by `a`. -/
theorem exists_pos_forall_diffeomorph_slideMap [T2Space M] (h : IsFibreChart o p e ψ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ)
    (hμc : HasCompactSupport μ) :
    ∃ ε > 0, ∀ a : EuclideanSpace ℝ (Fin 2), ‖a‖ < ε → ∃ φ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => φ z.1 z.2) ∧
      (∀ x, φ 0 x = x) ∧ ∀ x, φ 1 x = slideMap ψ f μ a x := by
  obtain ⟨ε, hε, hall⟩ := h.exists_pos_forall_diffeomorph_family (contDiff_slideDisp hf hμ)
    (isCompact_slideCyl hfc hμc) (fun a q hq => slideDisp_of_notMem a hq) (slideDisp_zero f μ)
  refine ⟨ε, hε, fun a ha => ?_⟩
  obtain ⟨φ, h1, h2, h3⟩ := hall a ha
  have key : ∀ v x, φ v x = slideMap ψ f μ (Real.smoothTransition v • a) x := by
    intro v x
    by_cases hx : x ∈ ψ '' slideCyl f μ
    · obtain ⟨q, -, rfl⟩ := hx
      rw [h2, h.slideMap_apply]
    · rw [h3 v x hx, h.slideMap_of_notMem_image _ hx]
  refine ⟨φ, h1, fun x => ?_, fun x => ?_⟩
  · rw [key, Real.smoothTransition.zero, zero_smul, h.slideMap_zero]
  · rw [key, Real.smoothTransition.one, one_smul]

end IsFibreChart

/-! ### The slide of the plane and of the base -/

/-- The slide of the plane by the vector `a`, damped by the function `f`. -/
def planeSlide (f : EuclideanSpace ℝ (Fin 2) → ℝ) (a x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  x + f x • a

/-- The slide of the plane by the zero vector is the identity. -/
@[simp]
theorem planeSlide_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeSlide f 0 x = x := by
  simp [planeSlide]

/-- The slide of the plane moves a point by at most the length of the vector, if the damping
function takes values of absolute value at most one. -/
theorem dist_planeSlide_le (hf1 : ∀ x, |f x| ≤ 1) (a x : EuclideanSpace ℝ (Fin 2)) :
    dist (planeSlide f a x) x ≤ ‖a‖ := by
  rw [planeSlide, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg a) (hf1 x)

/-- A small slide of the plane is injective. -/
theorem planeSlide_injective {K : NNReal} (hf : LipschitzWith K f)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : (K : ℝ) * ‖a‖ < 1) : Injective (planeSlide f a) := by
  intro x y hxy
  have h1 : x - y = (f y - f x) • a := by
    have h2 : x + f x • a = y + f y • a := hxy
    rw [sub_smul]
    calc x - y = (x + f x • a) - f x • a - y := by abel
      _ = (y + f y • a) - f x • a - y := by rw [h2]
      _ = f y • a - f x • a := by abel
  have h3 : ‖x - y‖ ≤ (K : ℝ) * ‖a‖ * ‖x - y‖ := by
    calc ‖x - y‖ = |f y - f x| * ‖a‖ := by rw [h1, norm_smul, Real.norm_eq_abs]
      _ ≤ ((K : ℝ) * ‖x - y‖) * ‖a‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
        have h4 := hf.dist_le_mul y x
        rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h4
        exact h4
      _ = (K : ℝ) * ‖a‖ * ‖x - y‖ := by ring
  have h5 : ‖x - y‖ ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < ‖x - y‖ := lt_of_not_ge hpos
    have h6 : (K : ℝ) * ‖a‖ * ‖x - y‖ < 1 * ‖x - y‖ := mul_lt_mul_of_pos_right ha hpos'
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)

/-- The derivative of the slide of the plane. -/
theorem hasFDerivAt_planeSlide {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x)
    (a : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (planeSlide f a)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + (fderiv ℝ f x).smulRight a) x :=
  (hasFDerivAt_id x).add (hf.hasFDerivAt.smul_const a)

/-- The derivative of a small slide of the plane is injective. -/
theorem injective_fderiv_planeSlide {K : NNReal} (hf : LipschitzWith K f)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : (K : ℝ) * ‖a‖ < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    Injective (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (fderiv ℝ f x).smulRight a) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : v = -(fderiv ℝ f x v • a) := by
    have h2 : v + fderiv ℝ f x v • a = 0 := by simpa using hv
    exact eq_neg_of_add_eq_zero_left h2
  have h3 : ‖v‖ ≤ (K : ℝ) * ‖a‖ * ‖v‖ := by
    calc ‖v‖ = ‖fderiv ℝ f x v‖ * ‖a‖ := by
          conv_lhs => rw [h1]
          rw [norm_neg, norm_smul]
      _ ≤ ((K : ℝ) * ‖v‖) * ‖a‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
        exact ((fderiv ℝ f x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))
      _ = (K : ℝ) * ‖a‖ * ‖v‖ := by ring
  have h5 : ‖v‖ ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < ‖v‖ := lt_of_not_ge hpos
    have h6 : (K : ℝ) * ‖a‖ * ‖v‖ < 1 * ‖v‖ := mul_lt_mul_of_pos_right ha hpos'
    linarith
  exact norm_le_zero_iff.1 h5

open Classical in
/-- The slide of the base: in the chart `e` it is the slide of the plane, and it fixes the
points outside the domain of the chart. -/
def baseSlide (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (a : EuclideanSpace ℝ (Fin 2)) (y : F) : F :=
  if y ∈ e.source then e.symm (planeSlide f a (e y)) else y

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The slide of the base fixes the points outside the domain of the chart. -/
theorem baseSlide_of_notMem (f : EuclideanSpace ℝ (Fin 2) → ℝ) (a : EuclideanSpace ℝ (Fin 2))
    {y : F} (hy : y ∉ e.source) : baseSlide e f a y = y := by
  simp [baseSlide, hy]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The slide of the base by the zero vector is the identity. -/
theorem baseSlide_zero (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y : F) : baseSlide e f 0 y = y := by
  by_cases hy : y ∈ e.source
  · have h1 : baseSlide e f 0 y = e.symm (planeSlide f 0 (e y)) := by simp [baseSlide, hy]
    rw [h1, planeSlide_zero, e.left_inv hy]
  · exact baseSlide_of_notMem f 0 hy

namespace IsFibreChart

/-- The slide of the base maps the domain of the chart to itself, and in the chart it is the
slide of the plane. -/
theorem baseSlide_of_mem (h : IsFibreChart o p e ψ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) {y : F} (hy : y ∈ e.source) :
    baseSlide e f a y ∈ e.source ∧ e (baseSlide e f a y) = planeSlide f a (e y) := by
  have ht : planeSlide f a (e y) ∈ e.target := by rw [h.target_eq]; exact mem_univ _
  have h1 : baseSlide e f a y = e.symm (planeSlide f a (e y)) := by simp [baseSlide, hy]
  rw [h1]
  exact ⟨e.map_target ht, e.right_inv ht⟩

/-- A point lies in the domain of the chart exactly if its slide does. -/
theorem baseSlide_mem_source_iff (h : IsFibreChart o p e ψ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) {y : F} : baseSlide e f a y ∈ e.source ↔ y ∈ e.source := by
  constructor
  · intro hy
    by_contra hn
    rw [baseSlide_of_notMem f a hn] at hy
    exact hn hy
  · exact fun hy => (h.baseSlide_of_mem f a hy).1

/-- A small slide of the base is injective. -/
theorem baseSlide_injective (h : IsFibreChart o p e ψ) {K : NNReal} (hf : LipschitzWith K f)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : (K : ℝ) * ‖a‖ < 1) : Injective (baseSlide e f a) := by
  intro y y' hyy
  by_cases hy : y ∈ e.source
  · have hy' : y' ∈ e.source := by
      rw [← h.baseSlide_mem_source_iff f a, ← hyy]
      exact (h.baseSlide_of_mem f a hy).1
    have h1 := (h.baseSlide_of_mem f a hy).2
    have h2 := (h.baseSlide_of_mem f a hy').2
    rw [hyy, h2] at h1
    exact e.injOn hy hy' (planeSlide_injective hf ha h1.symm)
  · have hy' : y' ∉ e.source := by
      intro hy'
      exact hy ((h.baseSlide_mem_source_iff f a).1 (hyy ▸ (h.baseSlide_of_mem f a hy').1))
    rw [baseSlide_of_notMem f a hy, baseSlide_of_notMem f a hy'] at hyy
    exact hyy

/-- The slide of the base depends continuously on the vector. -/
theorem continuous_baseSlide (h : IsFibreChart o p e ψ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : F) : Continuous fun a : EuclideanSpace ℝ (Fin 2) => baseSlide e f a y := by
  by_cases hy : y ∈ e.source
  · have h1 : (fun a : EuclideanSpace ℝ (Fin 2) => baseSlide e f a y) =
        fun a => e.symm (e y + f (e y) • a) := by
      funext a
      simp [baseSlide, hy, planeSlide]
    rw [h1]
    have h2 : Continuous fun a : EuclideanSpace ℝ (Fin 2) => e y + f (e y) • a := by fun_prop
    exact h.continuous_symm.comp h2
  · have h1 : (fun a : EuclideanSpace ℝ (Fin 2) => baseSlide e f a y) = fun _ => y := by
      funext a
      exact baseSlide_of_notMem f a hy
    rw [h1]
    exact continuous_const

/-- **The shadow of a slide.**  Let `x` be an interior point of `M` such that `μ` is `1` at the
height of `x` in the fibre chart, if the damping function `f` does not vanish at the shadow of
`x`.  Then the shadow of the slide of `x` is the slide of the shadow of `x`. -/
theorem proj_slideMap (h : IsFibreChart o p e ψ) (a : EuclideanSpace ℝ (Fin 2)) {x : M}
    (hx : I.IsInteriorPoint x)
    (hμ1 : p x ∈ e.source → f (e (p x)) ≠ 0 → μ (fibreInv ψ x 2) = 1) :
    p (slideMap ψ f μ a x) = baseSlide e f a (p x) := by
  by_cases hr : x ∈ range ψ
  · have hsrc : p x ∈ e.source := (h.mem_range_iff hx).1 hr
    obtain ⟨q, rfl⟩ := hr
    have hq : e (p (ψ q)) = shadowL q := h.chart_proj q
    have hdisp : slideDisp f μ (a, q) = f (shadowL q) • horizLift a := by
      by_cases hf0 : f (shadowL q) = 0
      · simp [slideDisp, hf0]
      · have h1 := hμ1 hsrc (by rw [hq]; exact hf0)
        rw [h.fibreInv_apply] at h1
        simp [slideDisp, h1]
    have hsh : shadowL (q + f (shadowL q) • horizLift a) = planeSlide f a (shadowL q) := by
      have h2 : shadowL (horizLift a) = a := by
        ext i
        fin_cases i <;> simp [shadowL, horizLift]
      rw [map_add, map_smul, h2, planeSlide]
    have h3 : baseSlide e f a (p (ψ q)) = e.symm (planeSlide f a (e (p (ψ q)))) := by
      simp [baseSlide, hsrc]
    rw [h.slideMap_apply, hdisp, h3, hq, ← hsh]
    have h4 := h.chart_proj (q + f (shadowL q) • horizLift a)
    rw [← h4, e.left_inv (h.proj_mem_source _)]
  · have hsrc : p x ∉ e.source := fun hs => hr ((h.mem_range_iff hx).2 hs)
    have h1 : slideMap ψ f μ a x = x := by simp [slideMap, implant, hr]
    rw [h1, baseSlide_of_notMem f a hsrc]

end IsFibreChart

/-! ### The slide of a core system -/

/-- **The height bump of a core system.**  For a compactly supported damping function `f` there
is a smooth compactly supported function `μ` which is `1` at the heights, in the fibre chart, of
all the points of the core system whose shadow lies where `f` does not vanish. -/
theorem IsFibreChart.exists_heightBump_of_isCoreSystem [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hfc : HasCompactSupport f) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ HasCompactSupport μ ∧
      ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1 := by
  have hD : IsClosed (e.symm '' tsupport f) := (h.isCompact_symm_image hfc).isClosed
  -- a bound for the heights on each core
  have hbound : ∀ i : Fin n, ∃ Z : ℝ, ∀ s, p (c i s) ∈ e.symm '' tsupport f →
      |fibreInv ψ (c i s) 2| ≤ Z := by
    intro i
    have hpσ : Continuous fun s : ℝ => p (c i s) := hp.continuous_comp_core hc i
    set A : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun s : ℝ => p (c i s)) ⁻¹' (e.symm '' tsupport f) with hA
    have hAc : IsCompact A := isCompact_Icc.inter_right (hD.preimage hpσ)
    have hcont : ContinuousOn (fun s : ℝ => fibreInv ψ (c i s) 2) A := by
      intro s hs
      have hsrc : p (c i s) ∈ e.source := (h.mem_symm_image_iff.1 hs.2).1
      have hr : c i s ∈ range ψ := h.mem_range _ (hc.2.2.2.2 i s) hsrc
      have h1 : ContinuousAt (fun s : ℝ => fibreInv ψ (c i s)) s :=
        ContinuousAt.comp (f := fun s : ℝ => c i s) (h.contMDiffAt_fibreInv hr).continuousAt
          (hc.1 i).continuous.continuousAt
      exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.comp h1).continuousWithinAt
    obtain ⟨Z, hZ⟩ := hAc.exists_bound_of_continuousOn hcont
    refine ⟨Z, fun s hs => ?_⟩
    have hfr : c i (Int.fract s) = c i s := by
      have h2 := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
      rw [Int.fract_add_floor] at h2
      exact h2.symm
    have hmem : Int.fract s ∈ A :=
      ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, by
        show p (c i (Int.fract s)) ∈ e.symm '' tsupport f
        rw [hfr]
        exact hs⟩
    have h3 := hZ (Int.fract s) hmem
    simp only [hfr, Real.norm_eq_abs] at h3
    exact h3
  choose Z hZ using hbound
  set Z₀ : ℝ := ∑ i, |Z i| with hZ₀
  have hZle : ∀ i, Z i ≤ Z₀ := fun i =>
    (le_abs_self (Z i)).trans
      (Finset.single_le_sum (f := fun i => |Z i|) (fun j _ => abs_nonneg (Z j))
        (Finset.mem_univ i))
  have hZ₀nn : 0 ≤ Z₀ := Finset.sum_nonneg fun i _ => abs_nonneg (Z i)
  set r : ℝ := Z₀ + 1 with hr
  have hrpos : 0 < r := by positivity
  let β : ContDiffBump (0 : ℝ) := ⟨r, r + 1, hrpos, by linarith⟩
  refine ⟨β, β.contDiff, β.hasCompactSupport, fun i s hsrc hne => ?_⟩
  have hmem : p (c i s) ∈ e.symm '' tsupport f :=
    h.mem_symm_image_iff.2 ⟨hsrc, subset_tsupport f hne⟩
  have h1 := (hZ i s hmem).trans (hZle i)
  refine β.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  show |fibreInv ψ (c i s) 2| ≤ r
  linarith

section Slid

variable {n : ℕ} {c : Fin n → ℝ → M} {K : NNReal} {a : EuclideanSpace ℝ (Fin 2)}

/-- The shadow of the slide of a point of a core system is the slide of its shadow. -/
theorem IsFibreChart.proj_slideMap_core (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    (a : EuclideanSpace ℝ (Fin 2)) (i : Fin n) (s : ℝ) :
    p (slideMap ψ f μ a (c i s)) = baseSlide e f a (p (c i s)) :=
  h.proj_slideMap a (hc.2.2.2.2 i s) (hμ1 i s)

/-- In the chart of the base the shadow of the slide of a point of a core system is the slide of
the plane applied to the shadow of the point. -/
theorem IsFibreChart.chart_proj_slideMap_core (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    (a : EuclideanSpace ℝ (Fin 2)) {i : Fin n} {s : ℝ} (hs : p (c i s) ∈ e.source) :
    p (slideMap ψ f μ a (c i s)) ∈ e.source ∧
      e (p (slideMap ψ f μ a (c i s))) = planeSlide f a (e (p (c i s))) := by
  rw [h.proj_slideMap_core hc hμ1]
  exact h.baseSlide_of_mem f a hs

/-- Near a parameter whose shadow lies outside the domain of the chart of the base the slide
does not move the core. -/
theorem IsFibreChart.eventually_slideMap_core_eq [T2Space M] (h : IsFibreChart o p e ψ)
    (hc : IsCoreSystem I c) (hfc : HasCompactSupport f) (hμc : HasCompactSupport μ)
    (a : EuclideanSpace ℝ (Fin 2)) {i : Fin n} {s : ℝ} (hs : p (c i s) ∉ e.source) :
    ∀ᶠ t in 𝓝 s, slideMap ψ f μ a (c i t) = c i t := by
  have hcl : IsClosed (ψ '' slideCyl f μ) :=
    ((isCompact_slideCyl hfc hμc).image h.contMDiff.continuous).isClosed
  have hnot : c i s ∉ ψ '' slideCyl f μ := by
    rintro ⟨q, -, hq⟩
    exact hs (hq ▸ h.proj_mem_source q)
  filter_upwards [(hc.1 i).continuous.continuousAt.preimage_mem_nhds
    (hcl.isOpen_compl.mem_nhds hnot)] with t ht
  exact h.slideMap_of_notMem_image a ht

/-- Two points of a core system have the same shadow after a small slide exactly if they have
the same shadow before. -/
theorem IsFibreChart.proj_slideMap_core_eq_iff (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    (hf : LipschitzWith K f) (ha : (K : ℝ) * ‖a‖ < 1) (i j : Fin n) (s s' : ℝ) :
    p (slideMap ψ f μ a (c i s)) = p (slideMap ψ f μ a (c j s')) ↔ p (c i s) = p (c j s') := by
  rw [h.proj_slideMap_core hc hμ1, h.proj_slideMap_core hc hμ1]
  exact (h.baseSlide_injective hf ha).eq_iff

/-- The crossings of the shadows of a core system after a small slide are the slides of the
crossings before. -/
theorem IsFibreChart.crossingSet_slideMap (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    (hf : LipschitzWith K f) (ha : (K : ℝ) * ‖a‖ < 1) :
    crossingSet p (fun i s => slideMap ψ f μ a (c i s)) = baseSlide e f a '' crossingSet p c := by
  ext y
  constructor
  · rintro ⟨i, j, s, s', h1, h2, hne⟩
    refine ⟨p (c i s), ⟨i, j, s, s', rfl, ?_, hne⟩, ?_⟩
    · exact ((h.proj_slideMap_core_eq_iff hc hμ1 hf ha i j s s').1 (h1.trans h2.symm)).symm
    · rw [← h.proj_slideMap_core hc hμ1]
      exact h1
  · rintro ⟨y', ⟨i, j, s, s', h1, h2, hne⟩, rfl⟩
    refine ⟨i, j, s, s', ?_, ?_, hne⟩
    · show p (slideMap ψ f μ a (c i s)) = baseSlide e f a y'
      rw [h.proj_slideMap_core hc hμ1, h1]
    · show p (slideMap ψ f μ a (c j s')) = baseSlide e f a y'
      rw [h.proj_slideMap_core hc hμ1, h2]

/-- **The velocity of the shadow of a slid core** in the chart of the base is the image of the
velocity of the shadow of the core under the derivative of the slide of the plane. -/
theorem IsFibreChart.deriv_chart_slideMap_core (h : IsFibreChart o p e ψ) (hp : IsFibred o p)
    (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    (hf : ContDiff ℝ ∞ f) (a : EuclideanSpace ℝ (Fin 2)) {i : Fin n} {s : ℝ}
    (hs : p (c i s) ∈ e.source) :
    deriv (fun t => e (p (slideMap ψ f μ a (c i t)))) s =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (fderiv ℝ f (e (p (c i s)))).smulRight a) (deriv (fun t => e (p (c i t))) s) := by
  have hσ : HasDerivAt (fun t => e (p (c i t))) (deriv (fun t => e (p (c i t))) s) s :=
    ((h.contDiffAt_comp (hc.1 i) (hc.2.2.2.2 i s) hs).differentiableAt (by simp)).hasDerivAt
  have hτ := hasFDerivAt_planeSlide (f := f) (x := e (p (c i s)))
    (hf.differentiable (by simp) _) a
  have hcomp := hτ.comp_hasDerivAt s hσ
  have hev : (fun t => e (p (slideMap ψ f μ a (c i t)))) =ᶠ[𝓝 s]
      planeSlide f a ∘ fun t => e (p (c i t)) := by
    filter_upwards [(hp.continuous_comp_core hc i).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hs)] with t ht
    exact (h.chart_proj_slideMap_core hc hμ1 a ht).2
  rw [hev.deriv_eq]
  exact hcomp.deriv

/-- **A small slide keeps the shadows regular.**  If the shadows of a core system are regular
and the small slide of the core system is a core system, its shadows are regular. -/
theorem IsFibreChart.isRegularOver_slideMap [T2Space M] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hμc : HasCompactSupport μ)
    (hfK : LipschitzWith K f) (ha : (K : ℝ) * ‖a‖ < 1)
    (hca : IsCoreSystem I fun i s => slideMap ψ f μ a (c i s))
    (hreg : IsRegularOver o p c univ) :
    IsRegularOver o p (fun i s => slideMap ψ f μ a (c i s)) univ := by
  have hiff := h.proj_slideMap_core_eq_iff hc hμ1 hfK ha
  refine isRegularOver_of_exists_isFibreChart hca (fun i s _ => ?_) (fun i j s s' _ heq hne => ?_)
    (fun i j k s s' s'' _ h12 h23 => ?_)
  · by_cases hs : p (c i s) ∈ e.source
    · refine ⟨e, ψ, h, (h.chart_proj_slideMap_core hc hμ1 a hs).1, ?_⟩
      rw [h.deriv_chart_slideMap_core hp hc hμ1 hf a hs]
      intro h0
      exact hreg.1 e ψ h i s (mem_univ _) hs
        (injective_fderiv_planeSlide hfK ha _ (h0.trans (map_zero _).symm))
    · obtain ⟨e', ψ', h', hs'⟩ := hp _ (hc.2.2.2.2 i s)
      have hev := h.eventually_slideMap_core_eq hc hfc hμc a hs
      refine ⟨e', ψ', h', ?_, ?_⟩
      · show p (slideMap ψ f μ a (c i s)) ∈ e'.source
        rw [hev.self_of_nhds]
        exact hs'
      · have hev' : (fun t => e' (p (slideMap ψ f μ a (c i t)))) =ᶠ[𝓝 s]
            fun t => e' (p (c i t)) := hev.mono fun t ht => by simp only [ht]
        rw [hev'.deriv_eq]
        exact hreg.1 e' ψ' h' i s (mem_univ _) hs'
  · have heq' : p (c i s) = p (c j s') := (hiff i j s s').1 heq
    by_cases hs : p (c i s) ∈ e.source
    · have hs' : p (c j s') ∈ e.source := heq' ▸ hs
      refine ⟨e, ψ, h, (h.chart_proj_slideMap_core hc hμ1 a hs).1, ?_⟩
      rw [h.deriv_chart_slideMap_core hp hc hμ1 hf a hs,
        h.deriv_chart_slideMap_core hp hc hμ1 hf a hs', ← heq']
      have hli := hreg.2.1 e ψ h i j s s' (mem_univ _) hs heq' hne
      set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          (fderiv ℝ f (e (p (c i s)))).smulRight a with hL
      have hmap := hli.map' (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        (LinearMap.ker_eq_bot.2 (injective_fderiv_planeSlide hfK ha _))
      have hfun : ![L (deriv (fun t => e (p (c i t))) s), L (deriv (fun t => e (p (c j t))) s')] =
          ⇑(L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘
            ![deriv (fun t => e (p (c i t))) s, deriv (fun t => e (p (c j t))) s'] := by
        ext k : 1
        fin_cases k <;> rfl
      rw [hfun]
      exact hmap
    · have hs' : p (c j s') ∉ e.source := heq' ▸ hs
      obtain ⟨e', ψ', h', hsrc'⟩ := hp _ (hc.2.2.2.2 i s)
      have hev := h.eventually_slideMap_core_eq hc hfc hμc a hs
      have hevj := h.eventually_slideMap_core_eq hc hfc hμc a hs'
      refine ⟨e', ψ', h', ?_, ?_⟩
      · show p (slideMap ψ f μ a (c i s)) ∈ e'.source
        rw [hev.self_of_nhds]
        exact hsrc'
      · have hev' : (fun t => e' (p (slideMap ψ f μ a (c i t)))) =ᶠ[𝓝 s]
            fun t => e' (p (c i t)) := hev.mono fun t ht => by simp only [ht]
        have hevj' : (fun t => e' (p (slideMap ψ f μ a (c j t)))) =ᶠ[𝓝 s']
            fun t => e' (p (c j t)) := hevj.mono fun t ht => by simp only [ht]
        rw [hev'.deriv_eq, hevj'.deriv_eq]
        exact hreg.2.1 e' ψ' h' i j s s' (mem_univ _) hsrc' heq' hne
  · exact hreg.2.2 i j k s s' s'' (mem_univ _) ((hiff i j s s').1 h12) ((hiff j k s' s'').1 h23)

end Slid

/-! ### The conditions after a slide -/

/-- A point which a slide of the plane by a vector shorter than `1` maps into the closed disc of
radius `ρ - 1` lies in the open disc of radius `ρ`. -/
theorem dist_lt_of_planeSlide_mem (hfabs : ∀ x, |f x| ≤ 1) {ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin 2)} (ha : ‖a‖ < 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : dist (planeSlide f a x) 0 ≤ ρ - 1) : dist x 0 < ρ := by
  have h1 := dist_triangle x (planeSlide f a x) 0
  have h2 := dist_planeSlide_le hfabs a x
  rw [dist_comm] at h2
  linarith

section Generic

variable {n : ℕ} {c : Fin n → ℝ → M} {K : NNReal} {a : EuclideanSpace ℝ (Fin 2)}

/-- The second coordinate of the shadow of a core, read in the chart of the base, is
differentiable at the parameters whose shadow lies in the domain of the chart. -/
theorem IsFibreChart.hasDerivAt_chart_snd (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    {i : Fin n} {s : ℝ} (hs : p (c i s) ∈ e.source) :
    HasDerivAt (fun t => e (p (c i t)) 1) (deriv (fun t => e (p (c i t)) 1) s) s := by
  have h1 : DifferentiableAt ℝ (fun t => e (p (c i t))) s :=
    (h.contDiffAt_comp (hc.1 i) (hc.2.2.2.2 i s) hs).differentiableAt (by simp)
  exact ((EuclideanSpace.proj (1 : Fin 2)).differentiableAt.comp s h1).hasDerivAt

/-- Where the damping function is `1` near the shadow of a point of a core, the shadow of the
slid core is, in the chart of the base, the translate of the shadow of the core. -/
theorem IsFibreChart.eventually_chart_slideMap_core_eq_add (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    {ρ : ℝ} (hf1 : ∀ x, dist x 0 < ρ → f x = 1) (a : EuclideanSpace ℝ (Fin 2)) {i : Fin n}
    {s : ℝ} (hs : p (c i s) ∈ e.source) (hd : dist (e (p (c i s))) 0 < ρ) :
    ∀ᶠ t in 𝓝 s, e (p (slideMap ψ f μ a (c i t))) = e (p (c i t)) + a := by
  filter_upwards [hp.eventually_mem_disc hc hs hd] with t ht
  rw [(h.chart_proj_slideMap_core hc hμ1 a ht.1).2, planeSlide, hf1 _ ht.2, one_smul]

/-- **Transversality after a slide.**  If the level `-a 1` is a regular value of the second
coordinates of the shadows of the core system in the chart of the base, then after the slide by
the short vector `a` the shadows cross the axis transversally at the points of `Z`. -/
theorem IsFibreChart.isTransverseAt_slideMap (h : IsFibreChart o p e ψ) (hp : IsFibred o p)
    (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    (hfabs : ∀ x, |f x| ≤ 1) {ρ : ℝ} (hf1 : ∀ x, dist x 0 < ρ → f x = 1)
    {Z : Set (EuclideanSpace ℝ (Fin 2))} (hZρ : ∀ x ∈ Z, dist x 0 ≤ ρ - 1) (ha : ‖a‖ < 1)
    (hlev : ∀ i s, p (c i s) ∈ e.source → e (p (c i s)) 1 = 0 - a 1 →
      deriv (fun t => e (p (c i t)) 1) s ≠ 0) :
    IsTransverseAt p e Z fun i s => slideMap ψ f μ a (c i s) := by
  intro i s hsrc hZ h0
  beta_reduce at hsrc hZ h0 ⊢
  have hs : p (c i s) ∈ e.source := by
    rw [h.proj_slideMap_core hc hμ1] at hsrc
    exact (h.baseSlide_mem_source_iff f a).1 hsrc
  have hch := (h.chart_proj_slideMap_core hc hμ1 a hs).2
  have hd : dist (e (p (c i s))) 0 < ρ :=
    dist_lt_of_planeSlide_mem hfabs ha (hch ▸ hZρ _ hZ)
  have hev := h.eventually_chart_slideMap_core_eq_add hp hc hμ1 hf1 a hs hd
  have hev1 : (fun t => e (p (slideMap ψ f μ a (c i t))) 1) =ᶠ[𝓝 s]
      fun t => e (p (c i t)) 1 + a 1 := hev.mono fun t ht => by simp [ht]
  rw [hev1.deriv_eq, deriv_add_const]
  refine hlev i s hs ?_
  rw [hev.self_of_nhds] at h0
  have h1 : e (p (c i s)) 1 + a 1 = 0 := by simpa using h0
  linarith

/-- **Avoidance after a slide.**  If no translate by `a` of a point of the shadows of the core
system lies in `P`, then after the slide by the short vector `a` the shadows avoid `P`. -/
theorem IsFibreChart.avoidsAt_slideMap (h : IsFibreChart o p e ψ) (hp : IsFibred o p)
    (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    (hfabs : ∀ x, |f x| ≤ 1) {ρ : ℝ} (hf1 : ∀ x, dist x 0 < ρ → f x = 1)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hPρ : ∀ x ∈ P, dist x 0 ≤ ρ - 1) (ha : ‖a‖ < 1)
    (hav : ∀ i s, p (c i s) ∈ e.source → e (p (c i s)) + a ∉ P) :
    AvoidsAt p e P fun i s => slideMap ψ f μ a (c i s) := by
  intro i s hsrc hP
  beta_reduce at hsrc hP
  have hs : p (c i s) ∈ e.source := by
    rw [h.proj_slideMap_core hc hμ1] at hsrc
    exact (h.baseSlide_mem_source_iff f a).1 hsrc
  have hch := (h.chart_proj_slideMap_core hc hμ1 a hs).2
  have hd : dist (e (p (c i s))) 0 < ρ :=
    dist_lt_of_planeSlide_mem hfabs ha (hch ▸ hPρ _ hP)
  have hev := h.eventually_chart_slideMap_core_eq_add hp hc hμ1 hf1 a hs hd
  rw [hev.self_of_nhds] at hP
  exact hav i s hs hP

/-- **Crossings after a slide.**  If no crossing of the shadows of the core system has second
coordinate `-a 1` in the chart of the base, then after the small slide by `a` no crossing of the
shadows lies on the axis in `Z`. -/
theorem IsFibreChart.crossingsOffAt_slideMap (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    (hfabs : ∀ x, |f x| ≤ 1) {ρ : ℝ} (hf1 : ∀ x, dist x 0 < ρ → f x = 1)
    (hfK : LipschitzWith K f) (haK : (K : ℝ) * ‖a‖ < 1)
    {Z : Set (EuclideanSpace ℝ (Fin 2))} (hZρ : ∀ x ∈ Z, dist x 0 ≤ ρ - 1) (ha : ‖a‖ < 1)
    (hcr : ∀ y ∈ crossingSet p c, y ∈ e.source → e y 1 ≠ 0 - a 1) :
    CrossingsOffAt p e Z fun i s => slideMap ψ f μ a (c i s) := by
  intro y' hy' hsrc hZ
  rw [h.crossingSet_slideMap hc hμ1 hfK haK] at hy'
  obtain ⟨y, hy, rfl⟩ := hy'
  have hs : y ∈ e.source := (h.baseSlide_mem_source_iff f a).1 hsrc
  have hch := (h.baseSlide_of_mem f a hs).2
  have hd : dist (e y) 0 < ρ := dist_lt_of_planeSlide_mem hfabs ha (hch ▸ hZρ _ hZ)
  rw [hch, planeSlide, hf1 _ hd, one_smul]
  intro h0
  have h1 : e y 1 + a 1 = 0 := by simpa using h0
  exact hcr y hy hs (by linarith)

/-! ### The generic vector -/

open MeasureTheory in
/-- **Generic levels.**  For almost every real number `t` the levels `ℓ - t`, with `ℓ` in a
countable set, are regular values of the second coordinates of the shadows of the core system,
read in the chart of the base: this is Sard's lemma in dimension one. -/
theorem IsFibreChart.ae_forall_deriv_chart_snd_ne_zero (h : IsFibreChart o p e ψ)
    (hc : IsCoreSystem I c) {Λ : Set ℝ} (hΛ : Λ.Countable) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ ℓ ∈ Λ, ∀ i s, p (c i s) ∈ e.source →
      e (p (c i s)) 1 = ℓ - t → deriv (fun t => e (p (c i t)) 1) s ≠ 0 := by
  have hnull : ∀ (ℓ : ℝ) (i : Fin n), volume ((fun s => ℓ - e (p (c i s)) 1) ''
      {s | p (c i s) ∈ e.source ∧ deriv (fun t => e (p (c i t)) 1) s = 0}) = 0 := by
    intro ℓ i
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
      (fun s hs => ?_) (fun s _ => by simp)
    have hd : HasDerivAt (fun s => ℓ - e (p (c i s)) 1)
        (-deriv (fun t => e (p (c i t)) 1) s) s := (h.hasDerivAt_chart_snd hc hs.1).const_sub _
    rw [hs.2, neg_zero] at hd
    simpa using hd.hasFDerivAt.hasFDerivWithinAt
      (s := {s | p (c i s) ∈ e.source ∧ deriv (fun t => e (p (c i t)) 1) s = 0})
  have hB : volume (⋃ ℓ ∈ Λ, ⋃ i : Fin n, (fun s => ℓ - e (p (c i s)) 1) ''
      {s | p (c i s) ∈ e.source ∧ deriv (fun t => e (p (c i t)) 1) s = 0}) = 0 :=
    (measure_biUnion_null_iff hΛ).2 fun ℓ _ => measure_iUnion_null fun i => hnull ℓ i
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB] with t ht ℓ hℓ i s hs hlev hd
  exact ht (mem_biUnion hℓ (mem_iUnion.2 ⟨i, s, ⟨hs, hd⟩, by
    show ℓ - e (p (c i s)) 1 = t
    linarith⟩))

/-- **Regular levels are finite.**  The parameters in `[0, 1]` at which the shadow of a core
lies, in the chart of the base, in a compact set `Z` and on a level of the second coordinate
which is regular on `Z`, are finitely many. -/
theorem IsFibreChart.finite_setOf_chart_snd_eq [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) {Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hZ : IsCompact Z) (i : Fin n) (ℓ : ℝ)
    (hreg : ∀ s, p (c i s) ∈ e.source → e (p (c i s)) ∈ Z → e (p (c i s)) 1 = ℓ →
      deriv (fun t => e (p (c i t)) 1) s ≠ 0) :
    {s | s ∈ Icc (0 : ℝ) 1 ∧ p (c i s) ∈ e.source ∧ e (p (c i s)) ∈ Z ∧
      e (p (c i s)) 1 = ℓ}.Finite := by
  have hD : IsClosed (e.symm '' Z) := (h.isCompact_symm_image hZ).isClosed
  have hpσ : Continuous fun s : ℝ => p (c i s) := hp.continuous_comp_core hc i
  set A : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun s : ℝ => p (c i s)) ⁻¹' (e.symm '' Z) with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (hD.preimage hpσ)
  have hcont : ContinuousOn (fun s : ℝ => e (p (c i s)) 1) A := fun s hs =>
    (h.hasDerivAt_chart_snd hc (h.mem_symm_image_iff.1 hs.2).1).continuousAt.continuousWithinAt
  set T : Set ℝ := A ∩ (fun s : ℝ => e (p (c i s)) 1) ⁻¹' {ℓ} with hT
  have hTc : IsCompact T :=
    hAc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hAc.isClosed isClosed_singleton)
      inter_subset_left
  have hsub : {s | s ∈ Icc (0 : ℝ) 1 ∧ p (c i s) ∈ e.source ∧ e (p (c i s)) ∈ Z ∧
      e (p (c i s)) 1 = ℓ} ⊆ T := fun s hs =>
    ⟨⟨hs.1, h.mem_symm_image_iff.2 ⟨hs.2.1, hs.2.2.1⟩⟩, hs.2.2.2⟩
  refine Set.Finite.subset ?_ hsub
  by_contra hinf
  obtain ⟨x, hxT, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hTc Subset.rfl
  have hxs := h.mem_symm_image_iff.1 hxT.1.2
  have hne := hreg x hxs.1 hxs.2 hxT.2
  have hev := (h.hasDerivAt_chart_snd hc hxs.1).eventually_ne (c := ℓ) hne
  obtain ⟨y, hyT, hy⟩ := ((accPt_iff_frequently_nhdsNE.1 hacc).and_eventually hev).exists
  exact hy hyT.2

open MeasureTheory in
/-- **The generic vector.**  Let the shadows of a core system be regular and let `P` be a finite
set of the plane.  There are arbitrarily short vectors `a` such that `-a 1` is a regular value
of the second coordinates of the shadows read in the chart of the base, no translate by `a` of a
point of the shadows lies in `P`, and no crossing of the shadows has second coordinate `-a 1`. -/
theorem IsFibreChart.exists_generic_vector [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c univ)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : P.Finite) {η : ℝ} (hη : 0 < η) :
    ∃ a : EuclideanSpace ℝ (Fin 2), ‖a‖ < η ∧
      (∀ i s, p (c i s) ∈ e.source → e (p (c i s)) 1 = 0 - a 1 →
        deriv (fun t => e (p (c i t)) 1) s ≠ 0) ∧
      (∀ i s, p (c i s) ∈ e.source → e (p (c i s)) + a ∉ P) ∧
      ∀ y ∈ crossingSet p c, y ∈ e.source → e y 1 ≠ 0 - a 1 := by
  classical
  -- the second component
  have hΛ : (insert (0 : ℝ) ((fun z : EuclideanSpace ℝ (Fin 2) => z 1) '' P)).Countable :=
    ((hP.image _).insert 0).countable
  have hae1 := h.ae_forall_deriv_chart_snd_ne_zero hc hΛ
  have hCv : ((fun y : F => -(e y 1)) '' crossingSet p c).Finite :=
    (hreg.finite_crossingSet hp hc).image _
  have hae2 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ (fun y : F => -(e y 1)) '' crossingSet p c :=
    measure_eq_zero_iff_ae_notMem.1 (hCv.measure_zero volume)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < η / 2 := by
    have h1 : Metric.ball (0 : ℝ) (η / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by linarith)
    filter_upwards [h1] with t ht
    simpa [Real.dist_eq] using ht
  obtain ⟨a₁, ha₁, hgen, hcr⟩ :=
    exists_and_of_eventually_of_ae volume (0 : ℝ) hsmall (hae1.and hae2)
  -- the first component
  obtain ⟨R, hR⟩ := hP.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hfin : ∀ (z : EuclideanSpace ℝ (Fin 2)) (i : Fin n), z ∈ P →
      {s | s ∈ Icc (0 : ℝ) 1 ∧ p (c i s) ∈ e.source ∧
        e (p (c i s)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + η) ∧
        e (p (c i s)) 1 = z 1 - a₁}.Finite := fun z i hz =>
    h.finite_setOf_chart_snd_eq hp hc (isCompact_closedBall _ _) i (z 1 - a₁)
      fun s hs _ hlev => hgen (z 1) (mem_insert_of_mem _ ⟨z, hz, rfl⟩) i s hs hlev
  have hEx : (⋃ z ∈ P, ⋃ i : Fin n, (fun s => z 0 - e (p (c i s)) 0) ''
      {s | s ∈ Icc (0 : ℝ) 1 ∧ p (c i s) ∈ e.source ∧
        e (p (c i s)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + η) ∧
        e (p (c i s)) 1 = z 1 - a₁}).Finite :=
    hP.biUnion fun z hz => Set.finite_iUnion fun i => (hfin z i hz).image _
  obtain ⟨a₀, ha₀I, ha₀Ex⟩ :=
    ((Set.Ioo_infinite (show -(η / 2) < η / 2 by linarith)).sdiff hEx).nonempty
  have hnorm : ‖(!₂[a₀, a₁] : EuclideanSpace ℝ (Fin 2))‖ < η := by
    have h1 : ‖(!₂[a₀, a₁] : EuclideanSpace ℝ (Fin 2))‖ ≤ |a₀| + |a₁| := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      show a₀ ^ 2 + a₁ ^ 2 ≤ (|a₀| + |a₁|) ^ 2
      nlinarith [abs_nonneg a₀, abs_nonneg a₁, sq_abs a₀, sq_abs a₁,
        mul_nonneg (abs_nonneg a₀) (abs_nonneg a₁)]
    have h2 : |a₀| < η / 2 := abs_lt.2 ha₀I
    linarith
  have e0 : (!₂[a₀, a₁] : EuclideanSpace ℝ (Fin 2)) 0 = a₀ := by simp
  have e1 : (!₂[a₀, a₁] : EuclideanSpace ℝ (Fin 2)) 1 = a₁ := by simp
  refine ⟨!₂[a₀, a₁], hnorm, fun i s hs hlev => ?_, fun i s hs hmem => ?_, fun y hy hys h0 => ?_⟩
  · rw [e1] at hlev
    exact hgen 0 (mem_insert _ _) i s hs hlev
  · -- the parameter reduced to `[0, 1]`
    have hfr : c i (Int.fract s) = c i s := by
      have h2 := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
      rw [Int.fract_add_floor] at h2
      exact h2.symm
    set z : EuclideanSpace ℝ (Fin 2) := e (p (c i s)) + !₂[a₀, a₁] with hz
    have hzR : ‖z‖ ≤ R := by simpa using hR hmem
    have hxz : e (p (c i s)) = z - !₂[a₀, a₁] := by rw [hz, add_sub_cancel_right]
    have hball : e (p (c i s)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + η) := by
      rw [mem_closedBall_zero_iff, hxz]
      exact (norm_sub_le _ _).trans (by linarith)
    have h1 : e (p (c i s)) 1 = z 1 - a₁ := by
      rw [hxz]
      simp
    have h0 : z 0 - e (p (c i s)) 0 = a₀ := by
      rw [hxz]
      simp
    refine ha₀Ex (mem_biUnion hmem (mem_iUnion.2 ⟨i, Int.fract s, ⟨?_, ?_, ?_, ?_⟩, ?_⟩))
    · exact ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    · rw [hfr]; exact hs
    · rw [hfr]; exact hball
    · rw [hfr]; exact h1
    · show z 0 - e (p (c i (Int.fract s))) 0 = a₀
      rw [hfr]; exact h0
  · rw [e1] at h0
    refine hcr ⟨y, hy, ?_⟩
    show -(e y 1) = a₁
    rw [h0]
    ring

end Generic

/-! ### Small slides keep the conditions reached in other charts -/

/-- The derivative in the last variable of a smooth function of two variables is continuous. -/
theorem continuousAt_deriv_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V × ℝ → ℝ} {z₀ : V × ℝ} (hG : ContDiffAt ℝ ∞ G z₀) :
    ContinuousAt (fun z : V × ℝ => deriv (fun t => G (z.1, t)) z.2) z₀ := by
  have h2 : ContDiffAt ℝ 2 G z₀ := hG.of_le (WithTop.coe_le_coe.2 le_top)
  have hev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 G z := h2.eventually (by simp)
  have hc : ContinuousAt (fun z => fderiv ℝ G z ((0 : V), (1 : ℝ))) z₀ := by
    have h3 : ContDiffAt ℝ 1 (fderiv ℝ G) z₀ := h2.fderiv_right (by norm_num)
    exact h3.continuousAt.clm_apply continuousAt_const
  refine hc.congr ?_
  filter_upwards [hev] with z hz
  have hd : HasFDerivAt G (fderiv ℝ G z) (z.1, z.2) :=
    (hz.differentiableAt (by norm_num)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => ((z.1, t) : V × ℝ)) ((0 : V), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact (hd.comp_hasDerivAt z.2 hline).deriv.symm

/-- The shadow of a smooth map into the interior of `M`, read in the base chart of a fibre chart,
is smooth at the points whose shadow lies in the domain of the chart. -/
theorem IsFibreChart.contDiffAt_chart_comp (h : IsFibreChart o p e ψ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : V → M} (hS : ContMDiff 𝓘(ℝ, V) I ∞ S) {z : V}
    (hi : I.IsInteriorPoint (S z)) (hs : p (S z) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun w => e (p (S w))) z := by
  have hr : S z ∈ range ψ := h.mem_range _ hi hs
  have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun w => fibreInv ψ (S w)) z :=
    (h.contMDiffAt_fibreInv hr).comp z hS.contMDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun w => fibreInv ψ (S w)) z := contMDiffAt_iff_contDiffAt.1 h1
  have h3 : ContDiffAt ℝ ∞ (fun w => shadowL (fibreInv ψ (S w))) z :=
    shadowL.contDiff.contDiffAt.comp z h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hS.continuous.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hr)]
    with w hw
  exact h.chart_proj_fibreInv hw

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Transversality to the axis may be checked at the parameters in `[0, 1]`. -/
theorem isTransverseAt_of_forall_mem_Icc {Z : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {c : Fin n → ℝ → M} (hper : ∀ i s, c i (s + 1) = c i s)
    (hI : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, p (c i s) ∈ e.source → e (p (c i s)) ∈ Z →
      e (p (c i s)) 1 = 0 → deriv (fun t => e (p (c i t)) 1) s ≠ 0) :
    IsTransverseAt p e Z c := by
  intro i s hs hZ h0
  have hk : ∀ t, c i (t - ⌊s⌋) = c i t := fun t => by
    have h1 := (show Function.Periodic (c i) 1 from hper i).sub_int_mul_eq ⌊s⌋ (x := t)
    rwa [mul_one] at h1
  have hfr : c i (Int.fract s) = c i s := hk s
  have hmem : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have h1 := hI i (Int.fract s) hmem (by rw [hfr]; exact hs) (by rw [hfr]; exact hZ)
    (by rw [hfr]; exact h0)
  have h2 : (fun t => e (p (c i t)) 1) = fun t => (fun t => e (p (c i t)) 1) (t - ⌊s⌋) := by
    funext t
    simp only [hk]
  have h3 := deriv_comp_sub_const (fun t => e (p (c i t)) 1) (⌊s⌋ : ℝ) s
  rw [← h2] at h3
  rw [h3]
  exact h1

section Stable

variable [T2Space M] {n : ℕ} {c : Fin n → ℝ → M} {K : NNReal}
  {e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The slid cores depend smoothly on the vector and the parameter. -/
theorem IsFibreChart.contMDiff_slideMap_core (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ)
    (hμc : HasCompactSupport μ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I ∞
      fun z : EuclideanSpace ℝ (Fin 2) × ℝ => slideMap ψ f μ z.1 (c i z.2) := by
  have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod I) ∞
      fun z : EuclideanSpace ℝ (Fin 2) × ℝ => (z.1, c i z.2) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((hc.1 i).comp contMDiff_snd)
  exact (h.contMDiff_slideMap hf hfc hμ hμc).comp h1

/-- The shadows of the slid cores depend continuously on the vector and the parameter. -/
theorem IsFibreChart.continuous_proj_slideMap_core (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) (i : Fin n) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ => p (slideMap ψ f μ z.1 (c i z.2)) :=
  hp.continuous_comp (h.contMDiff_slideMap_core hc hf hfc hμ hμc i).continuous
    fun z => h.isInteriorPoint_slideMap z.1 (hc.2.2.2.2 i z.2)

/-- **Small slides keep the shadows inside an open set.** -/
theorem IsFibreChart.eventually_forall_proj_slideMap_mem (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) {W : Set F}
    (hW : IsOpen W) (hcW : ∀ i s, p (c i s) ∈ W) :
    ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ i s, p (slideMap ψ f μ a (c i s)) ∈ W := by
  have hI : ∀ i : Fin n, ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ s ∈ Icc (0 : ℝ) 1,
      p (slideMap ψ f μ a (c i s)) ∈ W := by
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s₀ _ => ?_
    have hcont := (h.continuous_proj_slideMap_core hp hc hf hfc hμ hμc i).continuousAt
      (x := ((0 : EuclideanSpace ℝ (Fin 2)), s₀))
    refine hcont.preimage_mem_nhds (hW.mem_nhds ?_)
    show p (slideMap ψ f μ 0 (c i s₀)) ∈ W
    rw [h.slideMap_zero]
    exact hcW i s₀
  filter_upwards [Filter.eventually_all.2 hI] with a ha i s
  have hfr : c i (Int.fract s) = c i s := by
    have h2 := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at h2
    exact h2.symm
  rw [← hfr]
  exact ha i (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

/-- **Small slides keep the shadows off a compact set of points**, read in another chart. -/
theorem IsFibreChart.eventually_avoidsAt_slideMap [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (h' : IsFibreChart o p e' ψ') {P' : Set (EuclideanSpace ℝ (Fin 2))} (hP' : IsCompact P')
    (hav : AvoidsAt p e' P' c) :
    ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      AvoidsAt p e' P' fun i s => slideMap ψ f μ a (c i s) := by
  have hcl : IsClosed (e'.symm '' P') := (h'.isCompact_symm_image hP').isClosed
  have h0 : ∀ i s, p (c i s) ∈ (e'.symm '' P')ᶜ := fun i s hmem =>
    hav i s (h'.mem_symm_image_iff.1 hmem).1 (h'.mem_symm_image_iff.1 hmem).2
  filter_upwards [h.eventually_forall_proj_slideMap_mem hp hc hf hfc hμ hμc hcl.isOpen_compl h0]
    with a ha i s hs hP
  exact ha i s (h'.mem_symm_image_iff.2 ⟨hs, hP⟩)

/-- **Small slides keep the shadows transverse to the axis of another chart.** -/
theorem IsFibreChart.eventually_isTransverseAt_slideMap [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (h' : IsFibreChart o p e' ψ') {Z' : Set (EuclideanSpace ℝ (Fin 2))} (hZ' : IsCompact Z')
    (ht : IsTransverseAt p e' Z' c) :
    ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      IsTransverseAt p e' Z' fun i s => slideMap ψ f μ a (c i s) := by
  have haxis : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} :=
    isClosed_eq (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
  have hcl : IsClosed (e'.symm '' (Z' ∩ {x | x 1 = 0})) :=
    (h'.isCompact_symm_image (hZ'.inter_right haxis)).isClosed
  have hI : ∀ i : Fin n, ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ s ∈ Icc (0 : ℝ) 1,
      p (slideMap ψ f μ a (c i s)) ∈ e'.source → e' (p (slideMap ψ f μ a (c i s))) ∈ Z' →
      e' (p (slideMap ψ f μ a (c i s))) 1 = 0 →
      deriv (fun t => e' (p (slideMap ψ f μ a (c i t))) 1) s ≠ 0 := by
    intro i
    have hS := h.contMDiff_slideMap_core hc hf hfc hμ hμc i
    have hpS := h.continuous_proj_slideMap_core hp hc hf hfc hμ hμc i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s₀ _ => ?_
    have hz0 : slideMap ψ f μ (0 : EuclideanSpace ℝ (Fin 2)) (c i s₀) = c i s₀ :=
      h.slideMap_zero f μ _
    by_cases hQ : p (c i s₀) ∈ e'.symm '' (Z' ∩ {x | x 1 = 0})
    · -- on the edge: the derivative stays nonzero
      obtain ⟨hsrc, hZ, hax⟩ := h'.mem_symm_image_iff.1 hQ
      have hG : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
          e' (p (slideMap ψ f μ z.1 (c i z.2))) 1) ((0 : EuclideanSpace ℝ (Fin 2)), s₀) := by
        have h1 := h'.contDiffAt_chart_comp hS
          (z := ((0 : EuclideanSpace ℝ (Fin 2)), s₀))
          (h.isInteriorPoint_slideMap _ (hc.2.2.2.2 i s₀)) (by
            show p (slideMap ψ f μ 0 (c i s₀)) ∈ e'.source
            rw [hz0]
            exact hsrc)
        exact (EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.comp _ h1
      have hcont := continuousAt_deriv_snd hG
      have hne : deriv (fun t => e' (p (slideMap ψ f μ (0 : EuclideanSpace ℝ (Fin 2))
          (c i t))) 1) s₀ ≠ 0 := by
        have h2 : (fun t => e' (p (slideMap ψ f μ (0 : EuclideanSpace ℝ (Fin 2)) (c i t))) 1) =
            fun t => e' (p (c i t)) 1 := by
          funext t
          rw [h.slideMap_zero]
        rw [h2]
        exact ht i s₀ hsrc hZ hax
      filter_upwards [hcont.eventually_ne hne] with z hz _ _ _
      exact hz
    · -- off the edge: the shadow stays off the edge
      have hcont := hpS.continuousAt (x := ((0 : EuclideanSpace ℝ (Fin 2)), s₀))
      have hmem : p (slideMap ψ f μ (0 : EuclideanSpace ℝ (Fin 2)) (c i s₀)) ∈
          (e'.symm '' (Z' ∩ {x | x 1 = 0}))ᶜ := by
        rw [hz0]
        exact hQ
      filter_upwards [hcont.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hmem)]
        with z hz hsrc hZ hax
      exact (hz (h'.mem_symm_image_iff.2 ⟨hsrc, hZ, hax⟩)).elim
  filter_upwards [Filter.eventually_all.2 hI] with a ha
  exact isTransverseAt_of_forall_mem_Icc
    (fun i s => congrArg (slideMap ψ f μ a) (hc.2.1 i s)) fun i s hs => ha i s hs

omit [T2Space M] in
/-- **Small slides keep the crossings of the shadows off the axis of another chart.** -/
theorem IsFibreChart.eventually_crossingsOffAt_slideMap [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c)
    (hμ1 : ∀ i s, p (c i s) ∈ e.source → f (e (p (c i s))) ≠ 0 → μ (fibreInv ψ (c i s) 2) = 1)
    (hfK : LipschitzWith K f) (hreg : IsRegularOver o p c univ)
    (h' : IsFibreChart o p e' ψ') {Z' : Set (EuclideanSpace ℝ (Fin 2))} (hZ' : IsCompact Z')
    (hcr : CrossingsOffAt p e' Z' c) :
    ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      CrossingsOffAt p e' Z' fun i s => slideMap ψ f μ a (c i s) := by
  have haxis : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} :=
    isClosed_eq (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
  have hcl : IsClosed (e'.symm '' (Z' ∩ {x | x 1 = 0})) :=
    (h'.isCompact_symm_image (hZ'.inter_right haxis)).isClosed
  have hfin := hreg.finite_crossingSet hp hc
  have hy : ∀ y ∈ crossingSet p c, ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      baseSlide e f a y ∉ e'.symm '' (Z' ∩ {x | x 1 = 0}) := by
    intro y hy
    have hcont := (h.continuous_baseSlide f y).continuousAt (x := (0 : EuclideanSpace ℝ (Fin 2)))
    refine hcont.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds ?_)
    show baseSlide e f 0 y ∉ e'.symm '' (Z' ∩ {x | x 1 = 0})
    rw [baseSlide_zero]
    intro hmem
    obtain ⟨hsrc, hZ, hax⟩ := h'.mem_symm_image_iff.1 hmem
    exact hcr y hy hsrc hZ hax
  have hsmall : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), (K : ℝ) * ‖a‖ < 1 := by
    have hcont : ContinuousAt (fun a : EuclideanSpace ℝ (Fin 2) => (K : ℝ) * ‖a‖) 0 :=
      (continuous_const.mul continuous_norm).continuousAt
    refine hcont.eventually_lt continuousAt_const ?_
    simp
  filter_upwards [(Filter.eventually_all_finite hfin).2 hy, hsmall] with a ha haK
  intro y' hy' hsrc hZ hax
  rw [h.crossingSet_slideMap hc hμ1 hfK haK] at hy'
  obtain ⟨y, hy, rfl⟩ := hy'
  exact ha y hy (h'.mem_symm_image_iff.2 ⟨hsrc, hZ, hax⟩)

end Stable

/-! ### Transversality to the edges -/

section Position

variable [T2Space M] [T2Space F]

/-- **One more chart.**  Let the shadows of a core system be regular and lie in the open set
`W`, and let them cross transversally the axes of finitely many charts, avoid compact sets of
points and have no crossing on the axes.  For one more fibre chart, a compact piece `Z` of its
axis and a finite set `P` of points, the core system is joined by a smooth family of core
systems to one whose shadows are still regular and in `W`, still satisfy the conditions in the
old charts, and moreover cross the new axis transversally at the points of `Z`, avoid `P` and
have no crossing on the new axis in `Z`. -/
theorem IsFibreChart.exists_isCoreFamily_isTransverseAt (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c univ) {Z P : Set (EuclideanSpace ℝ (Fin 2))} (hZ : IsCompact Z)
    (hP : P.Finite) {ι : Type*} [Finite ι]
    {e' : ι → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ' : ι → EuclideanSpace ℝ (Fin 3) → M} (h' : ∀ k, IsFibreChart o p (e' k) (ψ' k))
    {Z' P' : ι → Set (EuclideanSpace ℝ (Fin 2))} (hZ' : ∀ k, IsCompact (Z' k))
    (hP' : ∀ k, IsCompact (P' k)) (ht' : ∀ k, IsTransverseAt p (e' k) (Z' k) c)
    (hav' : ∀ k, AvoidsAt p (e' k) (P' k) c) (hcr' : ∀ k, CrossingsOffAt p (e' k) (Z' k) c)
    {W : Set F} (hW : IsOpen W) (hcW : ∀ i s, p (c i s) ∈ W) :
    ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧ C 0 = c ∧ IsRegularOver o p (C 1) univ ∧
      IsTransverseAt p e Z (C 1) ∧ AvoidsAt p e P (C 1) ∧ CrossingsOffAt p e Z (C 1) ∧
      (∀ k, IsTransverseAt p (e' k) (Z' k) (C 1)) ∧ (∀ k, AvoidsAt p (e' k) (P' k) (C 1)) ∧
      (∀ k, CrossingsOffAt p (e' k) (Z' k) (C 1)) ∧ ∀ i s, p (C 1 i s) ∈ W := by
  -- the damping function: `1` on a disc which contains `Z` and `P` with room to spare
  obtain ⟨R, hR⟩ := (hZ.union hP.isCompact).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin 2))
  set ρ : ℝ := |R| + 2 with hρ
  have hρpos : 0 < ρ := by positivity
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨ρ, ρ + 1, hρpos, by linarith⟩
  have hf : ContDiff ℝ ∞ (β : EuclideanSpace ℝ (Fin 2) → ℝ) := β.contDiff
  have hfc : HasCompactSupport (β : EuclideanSpace ℝ (Fin 2) → ℝ) := β.hasCompactSupport
  have hfabs : ∀ x, |β x| ≤ 1 := fun x => by
    rw [abs_of_nonneg β.nonneg]
    exact β.le_one
  have hf1 : ∀ x : EuclideanSpace ℝ (Fin 2), dist x 0 < ρ → β x = 1 := fun x hx =>
    β.one_of_mem_closedBall (Metric.mem_closedBall.2 hx.le)
  have hZPρ : ∀ x ∈ Z ∪ P, dist x 0 ≤ ρ - 1 := fun x hx => by
    have h1 : dist x 0 ≤ R := Metric.mem_closedBall.1 (hR hx)
    have h2 := le_abs_self R
    linarith
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by simp)
  obtain ⟨μ, hμ, hμc, hμ1⟩ := h.exists_heightBump_of_isCoreSystem hp hc hfc
  obtain ⟨ε, hε, hdiff⟩ := h.exists_pos_forall_diffeomorph_slideMap hf hfc hμ hμc
  -- the slides by short vectors keep what has been reached
  have hnorm : ContinuousAt (fun a : EuclideanSpace ℝ (Fin 2) => ‖a‖) 0 :=
    continuous_norm.continuousAt
  have e1 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ‖a‖ < ε :=
    hnorm.eventually_lt continuousAt_const (by simpa using hε)
  have e2 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ‖a‖ < 1 :=
    hnorm.eventually_lt continuousAt_const (by simp)
  have e3 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), (K : ℝ) * ‖a‖ < 1 :=
    (continuousAt_const.mul hnorm).eventually_lt continuousAt_const (by simp)
  have e4 := Filter.eventually_all.2 fun k =>
    h.eventually_isTransverseAt_slideMap hp hc hf hfc hμ hμc (h' k) (hZ' k) (ht' k)
  have e5 := Filter.eventually_all.2 fun k =>
    h.eventually_avoidsAt_slideMap hp hc hf hfc hμ hμc (h' k) (hP' k) (hav' k)
  have e6 := Filter.eventually_all.2 fun k =>
    h.eventually_crossingsOffAt_slideMap hp hc hμ1 hK hreg (h' k) (hZ' k) (hcr' k)
  have e7 := h.eventually_forall_proj_slideMap_mem hp hc hf hfc hμ hμc hW hcW
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7))))))
  -- a short generic vector
  obtain ⟨a, haη, hlev, hav, hcr⟩ := h.exists_generic_vector hp hc hreg hP hη
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ :=
    hball a (by rwa [Metric.mem_ball, dist_zero_right])
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := hdiff a ha1
  -- the family of core systems
  have hfam : IsCoreFamily I fun u i s => φ u (c i s) := by
    refine ⟨fun i => ?_, fun u _ => hc.comp_diffeomorph (φ u)⟩
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞ fun z : ℝ × ℝ => (z.1, c i z.2) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiff_fst.prodMk ((hc.1 i).comp contMDiff_snd)
    exact hφ.comp h1
  have hC1 : (fun i s => φ 1 (c i s)) = fun i s => slideMap ψ β μ a (c i s) := by
    funext i s
    exact hφ1 _
  have hca : IsCoreSystem I fun i s => slideMap ψ β μ a (c i s) :=
    hC1 ▸ hfam.2 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨fun u i s => φ u (c i s), hfam, ?_, ?_⟩
  · funext i s
    exact hφ0 _
  · beta_reduce
    rw [hC1]
    exact ⟨h.isRegularOver_slideMap hp hc hμ1 hf hfc hμc hK ha3 hca hreg,
      h.isTransverseAt_slideMap hp hc hμ1 hfabs hf1 (fun x hx => hZPρ x (Or.inl hx)) ha2 hlev,
      h.avoidsAt_slideMap hp hc hμ1 hfabs hf1 (fun x hx => hZPρ x (Or.inr hx)) ha2 hav,
      h.crossingsOffAt_slideMap hc hμ1 hfabs hf1 hK ha3 (fun x hx => hZPρ x (Or.inl hx)) ha2
        hcr, ha4, ha5, ha6, fun i s => (hφ1 (c i s)).symm ▸ ha7 i s⟩

/-- **Transversality to the edges.**  Let the shadows of a core system lie in the open set `W`
of the base.  For finitely many fibre charts, each with a compact piece `Z k` of its axis and a
finite set `P k` of points, the core system is joined by a smooth family of core systems to one
whose shadows are regular, lie in `W`, cross the axis of every chart transversally at the points
of `Z k`, avoid the points of `P k`, and have no crossing on the axis in `Z k`. -/
theorem exists_isCoreFamily_isTransverseAt (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) {κ : Type*} [Finite κ]
    {e : κ → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : κ → EuclideanSpace ℝ (Fin 3) → M} (h : ∀ k, IsFibreChart o p (e k) (ψ k))
    {Z P : κ → Set (EuclideanSpace ℝ (Fin 2))} (hZ : ∀ k, IsCompact (Z k))
    (hP : ∀ k, (P k).Finite) {W : Set F} (hW : IsOpen W) (hcW : ∀ i s, p (c i s) ∈ W) :
    ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧ C 0 = c ∧ IsRegularOver o p (C 1) univ ∧
      (∀ k, IsTransverseAt p (e k) (Z k) (C 1)) ∧ (∀ k, AvoidsAt p (e k) (P k) (C 1)) ∧
      (∀ k, CrossingsOffAt p (e k) (Z k) (C 1)) ∧ ∀ i s, p (C 1 i s) ∈ W := by
  classical
  cases nonempty_fintype κ
  -- one chart after the other
  have key : ∀ t : Finset κ, ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧ C 0 = c ∧
      IsRegularOver o p (C 1) univ ∧ (∀ k ∈ t, IsTransverseAt p (e k) (Z k) (C 1)) ∧
      (∀ k ∈ t, AvoidsAt p (e k) (P k) (C 1)) ∧
      (∀ k ∈ t, CrossingsOffAt p (e k) (Z k) (C 1)) ∧ ∀ i s, p (C 1 i s) ∈ W := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨C, hC, hC0, hreg, hCW⟩ := exists_isCoreFamily_isRegularOver_of_isOpen hp hc hW hcW
      exact ⟨C, hC, hC0, hreg, by simp, by simp, by simp, hCW⟩
    | insert k t _ ih =>
      obtain ⟨C, hC, hC0, hreg, ht, hav, hcr, hCW⟩ := ih
      obtain ⟨C', hC', hC'0, hreg', ht', hav', hcr', ht'', hav'', hcr'', hC'W⟩ :=
        (h k).exists_isCoreFamily_isTransverseAt hp (hC.2 1 (right_mem_Icc.2 zero_le_one)) hreg
          (hZ k) (hP k) (ι := t) (fun j => h j) (fun j => hZ j) (fun j => (hP j).isCompact)
          (fun j => ht j j.2) (fun j => hav j j.2) (fun j => hcr j j.2) hW hCW
      obtain ⟨C'', hC'', h0, h1⟩ := hC.trans hC' hC'0.symm
      refine ⟨C'', hC'', h0.trans hC0, ?_⟩
      rw [h1]
      refine ⟨hreg', fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, hC'W⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ht'
        · exact ht'' ⟨j, hj⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hav'
        · exact hav'' ⟨j, hj⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hcr'
        · exact hcr'' ⟨j, hj⟩
  obtain ⟨C, hC, hC0, hreg, ht, hav, hcr, hCW⟩ := key Finset.univ
  exact ⟨C, hC, hC0, hreg, fun k => ht k (Finset.mem_univ k), fun k => hav k (Finset.mem_univ k),
    fun k => hcr k (Finset.mem_univ k), hCW⟩

/-- **Transversality to the edges, for the skein module.**  Every core system whose shadows lie
in the open set `W` of the base can be replaced, without changing the span of the classes of the
framed links with these cores, by a core system whose shadows are regular, lie in `W`, cross the
axes of finitely many given fibre charts transversally at the points of the compact sets `Z k`,
avoid the finite sets `P k`, and have no crossing on the axes in `Z k`. -/
theorem exists_isCoreSystem_isTransverseAt (hp : IsFibred o p) (R : Type*) [CommRing R] (A : Rˣ)
    {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {κ : Type*} [Finite κ]
    {e : κ → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : κ → EuclideanSpace ℝ (Fin 3) → M} (h : ∀ k, IsFibreChart o p (e k) (ψ k))
    {Z P : κ → Set (EuclideanSpace ℝ (Fin 2))} (hZ : ∀ k, IsCompact (Z k))
    (hP : ∀ k, (P k).Finite) {W : Set F} (hW : IsOpen W) (hcW : ∀ i s, p (c i s) ∈ W) :
    ∃ c' : Fin n → ℝ → M, IsCoreSystem I c' ∧ coreSpan o R A c' = coreSpan o R A c ∧
      IsRegularOver o p c' univ ∧ (∀ k, IsTransverseAt p (e k) (Z k) c') ∧
      (∀ k, AvoidsAt p (e k) (P k) c') ∧ (∀ k, CrossingsOffAt p (e k) (Z k) c') ∧
      ∀ i s, p (c' i s) ∈ W := by
  obtain ⟨C, hC, hC0, hreg, ht, hav, hcr, hCW⟩ :=
    exists_isCoreFamily_isTransverseAt hp hc h hZ hP hW hcW
  refine ⟨C 1, hC.2 1 (right_mem_Icc.2 zero_le_one), ?_, hreg, ht, hav, hcr, hCW⟩
  rw [← coreSpan_eq_of_isCoreFamily o R A hC, hC0]

end Position

/-! ### Finitely many points on an edge -/

section Finite

variable [T2Space F] {n : ℕ} {c : Fin n → ℝ → M}

/-- **A transverse core meets an edge finitely often.**  If the shadows of a core system cross
the axis of the chart transversally at the points of the compact set `Z`, the parameters in
`[0, 1]` at which the shadow of a core lies on the axis in `Z` are finitely many. -/
theorem IsFibreChart.finite_setOf_mem_Icc_of_isTransverseAt (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) {Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hZ : IsCompact Z) (ht : IsTransverseAt p e Z c) (i : Fin n) :
    {s | s ∈ Icc (0 : ℝ) 1 ∧ p (c i s) ∈ e.source ∧ e (p (c i s)) ∈ Z ∧
      e (p (c i s)) 1 = 0}.Finite :=
  h.finite_setOf_chart_snd_eq hp hc hZ i 0 (ht i)

/-- **A transverse core system has finitely many points over an edge.**  If the shadows of a
core system cross the axis of the chart transversally at the points of the compact set `Z`, the
points of the cores whose shadow lies on the axis in `Z` are finitely many. -/
theorem IsFibreChart.finite_setOf_proj_mem_of_isTransverseAt (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) {Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hZ : IsCompact Z) (ht : IsTransverseAt p e Z c) :
    {x | (∃ i s, c i s = x) ∧ p x ∈ e.symm '' (Z ∩ {v | v 1 = 0})}.Finite := by
  have hfin : (⋃ i : Fin n, c i '' {s | s ∈ Icc (0 : ℝ) 1 ∧ p (c i s) ∈ e.source ∧
      e (p (c i s)) ∈ Z ∧ e (p (c i s)) 1 = 0}).Finite :=
    Set.finite_iUnion fun i => (h.finite_setOf_mem_Icc_of_isTransverseAt hp hc hZ ht i).image _
  refine hfin.subset ?_
  rintro x ⟨⟨i, s, rfl⟩, hx⟩
  obtain ⟨hsrc, hxZ, hax⟩ := h.mem_symm_image_iff.1 hx
  have hfr : c i (Int.fract s) = c i s := by
    have h2 := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at h2
    exact h2.symm
  refine mem_iUnion.2 ⟨i, Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_, ?_, ?_⟩,
    hfr⟩
  · rw [hfr]; exact hsrc
  · rw [hfr]; exact hxZ
  · rw [hfr]; exact hax

end Finite

end Skein.Fibred
