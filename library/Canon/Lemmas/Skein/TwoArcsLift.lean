/-
The near arc and the far arc of the half-plane with three marked points, as maps of intervals:
they are a `P`-link, and the classes of the vertical bands over them are products.
-/
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.MarkedSurface.HalfPlanePLink
import Canon.Lemmas.Skein.TwoArcsClass
import Canon.Lemmas.Skein.VerticalArcsOrder
import Canon.Skein.GeneralizedMarkedSurfacePLink

/-!
# The near arc and the far arc as a `P`-link, and the vertical bands over them

In the closed half-plane with the three marked points `(0, -10)`, `(0, -8)`, `(0, 9)` on its
boundary line, the near arc runs from `(0, -8)` to `(0, 9)` and the far arc from `(0, -10)` to
`(0, 9)`.  They meet at the marked point `(0, 9)` only, where the near arc lies clockwise of the
far arc.

## Main definitions

* `Skein.TwoArcsLift.surface`: the half-plane with the three marked points, as a generalized
  marked surface.
* `Skein.TwoArcsLift.nearMap`, `Skein.TwoArcsLift.farMap`, `Skein.TwoArcsLift.linkMap`: the near
  arc and the far arc as maps of the interval `[0, 1]`, and the two together as a map of the
  disjoint union of two intervals.

## Main statements

* `Skein.TwoArcsLift.isPLink_nearMap`, `Skein.TwoArcsLift.isPLink_linkMap`: the near arc, and the
  two arcs together, are `P`-links.
* `Skein.TwoArcsLift.mk_eq_of_band_nearMap`: every tangle that is a vertical band over the near
  arc has the class of the near arc.
* `Skein.TwoArcsLift.mk_eq_of_bands_linkMap`: a tangle that is the union of vertical bands over
  the two arcs has the class of the product of the two arcs, the arc whose band ends higher at
  `(0, 9)` first.
* `Skein.TwoArcsLift.exists_bands_linkMap`: such tangles exist, for both orders of the heights.
* `Skein.TwoArcsLift.isPositivePair_near_far`, `Skein.TwoArcsLift.exists_near_far_sqDist_eq`:
  the near arc lies clockwise of the far arc at `(0, 9)`, and near `(0, 9)` there are points of
  the two arcs at the same distance from `(0, 9)`.
-/

open scoped Manifold ContDiff Topology
open Set Skein HalfPlaneBand HalfPlaneCrossing EndOrder MullerSkein

namespace Skein.TwoArcsLift

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

/-! ### The surface and the two arcs -/

open Classical in
/-- The closed half-plane with its standard orientation and the three marked points `(0, -10)`,
`(0, -8)`, `(0, 9)` on its boundary line, as a generalized marked surface. -/
noncomputable def surface : PointedSurface (EuclideanHalfSpace 2) :=
  ⟨halfPlaneOrientation, {pt 0 (-10), pt 0 (-8), pt 0 9}⟩

/-- The marked points of the surface are `(0, -10)`, `(0, -8)` and `(0, 9)`. -/
theorem mem_marked_iff (p : EuclideanHalfSpace 2) :
    p ∈ surface.marked ↔ p = pt 0 (-10) ∨ p = pt 0 (-8) ∨ p = pt 0 9 := by
  simp [surface]

/-- Two boundary points `(0, y)` and `(0, y')` with `y ≠ y'` are different. -/
theorem pt_zero_ne {y y' : ℝ} (h : y ≠ y') : pt 0 y ≠ pt 0 y' := fun e =>
  h (pt_eq_iff.1 e).2

/-- A sum over the three marked points. -/
theorem sum_marked {M : Type*} [AddCommMonoid M] (f : EuclideanHalfSpace 2 → M) :
    ∑ p ∈ surface.marked, f p = f (pt 0 (-10)) + f (pt 0 (-8)) + f (pt 0 9) := by
  classical
  have h1 : pt 0 (-10) ∉ ({pt 0 (-8), pt 0 9} : Finset (EuclideanHalfSpace 2)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pt_zero_ne (by norm_num), pt_zero_ne (by norm_num)⟩
  have h2 : pt 0 (-8) ∉ ({pt 0 9} : Finset (EuclideanHalfSpace 2)) := by
    rw [Finset.mem_singleton]
    exact pt_zero_ne (by norm_num)
  change ∑ p ∈ ({pt 0 (-10), pt 0 (-8), pt 0 9} : Finset (EuclideanHalfSpace 2)), f p = _
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]

/-- The three marked points contain the end points of the near arc and of the far arc. -/
theorem pt_mem_marked :
    pt 0 (-8) ∈ (surface.marked : Set (EuclideanHalfSpace 2)) ∧
      pt 0 9 ∈ (surface.marked : Set (EuclideanHalfSpace 2)) ∧
      pt 0 (-10) ∈ (surface.marked : Set (EuclideanHalfSpace 2)) ∧
      pt 0 9 ∈ (surface.marked : Set (EuclideanHalfSpace 2)) := by
  simp [mem_marked_iff]

/-- The second coordinates of the marked points take finitely many values. -/
theorem countable_marked :
    ((fun y : EuclideanHalfSpace 2 => y.val 1) ''
      (surface.marked : Set (EuclideanHalfSpace 2))).Countable :=
  ((Finset.finite_toSet _).image _).countable

/-- The marked points lie on the boundary line. -/
theorem val_zero_of_mem_marked (y : EuclideanHalfSpace 2)
    (hy : y ∈ (surface.marked : Set (EuclideanHalfSpace 2))) : y.val 0 = 0 := by
  rcases (mem_marked_iff y).1 hy with rfl | rfl | rfl <;> simp [pt_val_zero]

/-- All the marked points of the surface lie on the boundary of the half-plane. -/
theorem isMarkedSurface_surface : surface.IsMarkedOnBoundary := by
  intro p hp
  rcases (mem_marked_iff p).1 hp with rfl | rfl | rfl <;> exact pt_mem_boundary_iff.2 le_rfl

/-- The near arc as a map of the interval `[0, 1]`, from `(0, -8)` to `(0, 9)`. -/
noncomputable def nearMap (t : Icc (0 : ℝ) 1) : EuclideanHalfSpace 2 :=
  nearParam t

/-- The far arc as a map of the interval `[0, 1]`, from `(0, -10)` to `(0, 9)`. -/
noncomputable def farMap (t : Icc (0 : ℝ) 1) : EuclideanHalfSpace 2 :=
  farParam t

/-- The near arc and the far arc together, as a map of the disjoint union of two intervals. -/
noncomputable def linkMap : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  Sum.elim nearMap farMap

/-! ### The two arcs are embedded arcs that meet at `(0, 9)` only -/

/-- The ribbon over the near arc is a boundary tangle with one rectangle. -/
theorem isTangleParam_near :
    IsTangleParam (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand nearParam (fun t => smoothAbs (param (-8) 9 t)) (1 / 4)) :=
  isTangleParam_graphRibbon (X := fun w => Real.exp (-smoothAbs w)) (H := fun w => smoothAbs w)
    (p := -8) (q := 9) (Real.contDiff_exp.comp contDiff_smoothAbs.neg) (fun _ => Real.exp_pos _)
    contDiff_smoothAbs (by norm_num) half_lt_abs_near ⟨pt_mem_marked.1, pt_mem_marked.2.1⟩

/-- The ribbon over the far arc is a boundary tangle with one rectangle. -/
theorem isTangleParam_far :
    IsTangleParam (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand farParam (fun t => -smoothAbs (param (-10) 9 t)) (1 / 4)) :=
  isTangleParam_graphRibbon (X := fun w => Real.exp (smoothAbs w)) (H := fun w => -smoothAbs w)
    (p := -10) (q := 9) (Real.contDiff_exp.comp contDiff_smoothAbs) (fun _ => Real.exp_pos _)
    contDiff_smoothAbs.neg (by norm_num) half_lt_abs_far
    ⟨pt_mem_marked.2.2.1, pt_mem_marked.2.2.2⟩

/-- The parametrisation of the near arc is smooth. -/
theorem contMDiff_nearParam : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ nearParam :=
  contMDiff_curve (Real.contDiff_exp.comp contDiff_smoothAbs.neg) (fun _ => (Real.exp_pos _).le)
    contDiff_id (-8) 9

/-- The parametrisation of the far arc is smooth. -/
theorem contMDiff_farParam : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ farParam :=
  contMDiff_curve (Real.contDiff_exp.comp contDiff_smoothAbs) (fun _ => (Real.exp_pos _).le)
    contDiff_id (-10) 9

/-- The near arc meets the boundary of the half-plane exactly at its two ends. -/
theorem nearParam_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nearParam t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 :=
  HalfPlaneCrossing.curve_mem_boundary_iff (fun _ => Real.exp_pos _) (by norm_num) ht

/-- The far arc meets the boundary of the half-plane exactly at its two ends. -/
theorem farParam_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    farParam t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 :=
  HalfPlaneCrossing.curve_mem_boundary_iff (fun _ => Real.exp_pos _) (by norm_num) ht

/-- The near arc and the far arc meet at their common end `(0, 9)` only. -/
theorem eq_one_of_nearParam_eq_farParam {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : nearParam t = farParam t') : t = 1 ∧ t' = 1 := by
  have h9 : farParam t' = pt 0 9 := by
    by_contra hne
    have hpos := cross_near_far_pos ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩ hne (by rw [h])
    rw [h, cross] at hpos
    linarith
  exact ⟨injOn_nearParam ht (right_mem_Icc.2 zero_le_one) ((h.trans h9).trans nearParam_one.symm),
    injOn_farParam ht' (right_mem_Icc.2 zero_le_one) (h9.trans farParam_one.symm)⟩

/-- The marked points are the connected components of the set of marked points. -/
theorem connectedComponentIn_marked_ne {y y' : ℝ} (h : y ≠ y')
    (hy : pt 0 y ∈ (surface.marked : Set (EuclideanHalfSpace 2)))
    (hy' : pt 0 y' ∈ (surface.marked : Set (EuclideanHalfSpace 2))) :
    connectedComponentIn (surface.marked : Set (EuclideanHalfSpace 2)) (pt 0 y) ≠
      connectedComponentIn (surface.marked : Set (EuclideanHalfSpace 2)) (pt 0 y') := by
  rw [connectedComponentIn_pt_eq_singleton countable_marked val_zero_of_mem_marked hy,
    connectedComponentIn_pt_eq_singleton countable_marked val_zero_of_mem_marked hy']
  exact fun e => pt_zero_ne h (singleton_injective e)

/-- A nonzero continuous linear map of the real line is injective. -/
theorem injective_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : ℝ →L[ℝ] V) (h : L ≠ 0) : Function.Injective L := by
  intro a b hab
  by_contra hne
  refine h (ContinuousLinearMap.ext fun c => ?_)
  have h0 : L (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have hc : c = (c / (a - b)) • (a - b) := by
    rw [smul_eq_mul, div_mul_cancel₀ _ (sub_ne_zero.2 hne)]
  rw [hc, map_smul, h0, smul_zero]
  rfl

/-- The restriction to the interval `[0, 1]` of a curve of a manifold has injective differential
at a point where the curve is differentiable within `[0, 1]` with nonzero velocity. -/
theorem injective_mfderiv_comp_val {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {γ : ℝ → M} (t : Icc (0 : ℝ) 1)
    (hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc 0 1) t)
    (h : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t ≠ 0) :
    Function.Injective (mfderiv (𝓡∂ 1) I (fun s : Icc (0 : ℝ) 1 => γ s) t) := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := 1) t).mdifferentiableAt one_ne_zero
  have hcomp : mfderivWithin (𝓡∂ 1) I (γ ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) univ t =
      (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) (t : ℝ)).comp
        (mfderivWithin (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) univ t) :=
    mfderivWithin_comp t hd hval.mdifferentiableWithinAt (fun w _ => w.2)
      (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ, mfderivWithin_univ] at hcomp
  have hfun : (fun s : Icc (0 : ℝ) 1 => γ s) = γ ∘ Subtype.val := rfl
  rw [hfun, hcomp]
  have hL : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) (t : ℝ)) :=
    injective_of_ne_zero (V := TangentSpace I (γ t)) _ h
  intro v w hvw
  exact Manifold.injective_mfderiv_subtypeVal_Icc t (hL hvw)

/-- The near arc is a smooth map of the interval. -/
theorem contMDiff_nearMap : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ nearMap :=
  contMDiff_nearParam.comp contMDiff_subtypeVal_Icc

/-- The far arc is a smooth map of the interval. -/
theorem contMDiff_farMap : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ farMap :=
  contMDiff_farParam.comp contMDiff_subtypeVal_Icc

/-- The near arc is an immersion of the interval. -/
theorem injective_mfderiv_nearMap (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) nearMap t) :=
  injective_mfderiv_comp_val t
    ((contMDiff_nearParam _).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (VerticalArcTangle.mfderivWithin_curve_ne_zero isTangleParam_near t.2)

/-- The far arc is an immersion of the interval. -/
theorem injective_mfderiv_farMap (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) farMap t) :=
  injective_mfderiv_comp_val t
    ((contMDiff_farParam _).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (VerticalArcTangle.mfderivWithin_curve_ne_zero isTangleParam_far t.2)

/-- The near arc is injective. -/
theorem injective_nearMap : Function.Injective nearMap := fun s t h =>
  Subtype.ext (injOn_nearParam s.2 t.2 h)

/-- The far arc is injective. -/
theorem injective_farMap : Function.Injective farMap := fun s t h =>
  Subtype.ext (injOn_farParam s.2 t.2 h)

/-- The ends of the near arc. -/
theorem nearMap_bot : nearMap ⊥ = pt 0 (-8) := nearParam_zero

/-- The ends of the near arc. -/
theorem nearMap_top : nearMap ⊤ = pt 0 9 := nearParam_one

/-- The ends of the far arc. -/
theorem farMap_bot : farMap ⊥ = pt 0 (-10) := farParam_zero

/-- The ends of the far arc. -/
theorem farMap_top : farMap ⊤ = pt 0 9 := farParam_one

/-- An interior point of the interval is sent by the near arc to an interior point of the
half-plane, so to no marked point. -/
theorem nearMap_notMem_marked {t : Icc (0 : ℝ) 1} (ht : t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1)) :
    nearMap t ∉ surface.marked := fun hm => by
  obtain ⟨h0, h1⟩ := (Manifold.mem_interior_Icc_iff t).1 ht
  rcases (nearParam_mem_boundary_iff t.2).1 (isMarkedSurface_surface _ hm) with h | h
  · exact h0.ne' h
  · exact h1.ne h

/-- An interior point of the interval is sent by the far arc to an interior point of the
half-plane, so to no marked point. -/
theorem farMap_notMem_marked {t : Icc (0 : ℝ) 1} (ht : t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1)) :
    farMap t ∉ surface.marked := fun hm => by
  obtain ⟨h0, h1⟩ := (Manifold.mem_interior_Icc_iff t).1 ht
  rcases (farParam_mem_boundary_iff t.2).1 (isMarkedSurface_surface _ hm) with h | h
  · exact h0.ne' h
  · exact h1.ne h

/-- An interior point of the interval is sent by the near arc to an interior point of the
half-plane. -/
theorem nearMap_mem_interior {t : Icc (0 : ℝ) 1} (ht : t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1)) :
    nearMap t ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
  obtain ⟨h0, h1⟩ := (Manifold.mem_interior_Icc_iff t).1 ht
  by_contra hc
  rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hc
  rcases (nearParam_mem_boundary_iff t.2).1 hc with h | h
  · exact h0.ne' h
  · exact h1.ne h

/-- An interior point of the interval is sent by the far arc to an interior point of the
half-plane. -/
theorem farMap_mem_interior {t : Icc (0 : ℝ) 1} (ht : t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1)) :
    farMap t ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
  obtain ⟨h0, h1⟩ := (Manifold.mem_interior_Icc_iff t).1 ht
  by_contra hc
  rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hc
  rcases (farParam_mem_boundary_iff t.2).1 hc with h | h
  · exact h0.ne' h
  · exact h1.ne h

/-- The near arc and the far arc together send the interior points of the two intervals to
interior points of the half-plane. -/
theorem linkMap_mem_interior {c : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1}
    (hc : c ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)) :
    linkMap c ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
  rw [ModelWithCorners.interior_disjointUnion] at hc
  rcases hc with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact nearMap_mem_interior ht
  · exact farMap_mem_interior ht

/-- **The near arc is a `P`-link** of the half-plane with the three marked points: a `P`-arc
from `(0, -8)` to `(0, 9)`. -/
theorem isPLink_nearMap : surface.IsPLink (𝓡∂ 1) nearMap := by
  refine ⟨by simp, contMDiff_nearMap, injective_mfderiv_nearMap, ?_,
    fun t ht => nearMap_notMem_marked ht, fun t ht => ?_⟩
  · exact Topology.isEmbedding_restrict_of_injOn contMDiff_nearMap.continuous
      injective_nearMap.injOn fun x _ u _ h => absurd (injective_nearMap h) (by
        rintro rfl
        contradiction)
  · rw [boundary_Icc] at ht
    rcases ht with rfl | rfl
    · rw [nearMap_bot, mem_marked_iff]
      exact Or.inr (Or.inl rfl)
    · rw [nearMap_top, mem_marked_iff]
      exact Or.inr (Or.inr rfl)

/-- **The near arc and the far arc together are a `P`-link** of the half-plane with the three
marked points, with two components, which meet at the marked point `(0, 9)`. -/
theorem isPLink_linkMap : surface.IsPLink (𝓡∂ 1) linkMap := by
  have hsm : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ linkMap := contMDiff_nearMap.sumElim contMDiff_farMap
  have hinj : InjOn linkMap ((𝓡∂ 1).interior (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)) := by
    rw [ModelWithCorners.interior_disjointUnion]
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hst
    · rw [injective_nearMap hst]
    · have h1 := (eq_one_of_nearParam_eq_farParam s.2 t.2 hst).1
      exact absurd h1 ((Manifold.mem_interior_Icc_iff s).1 hs).2.ne
    · have h1 := (eq_one_of_nearParam_eq_farParam t.2 s.2 hst.symm).1
      exact absurd h1 ((Manifold.mem_interior_Icc_iff t).1 ht).2.ne
    · rw [injective_farMap hst]
  have hoff : ∀ c ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1),
      linkMap c ∉ surface.marked := by
    rw [ModelWithCorners.interior_disjointUnion]
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact nearMap_notMem_marked ht
    · exact farMap_notMem_marked ht
  have hbd : ∀ c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1),
      linkMap c ∈ surface.marked := by
    rw [ModelWithCorners.boundary_disjointUnion]
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact isPLink_nearMap.2.2.2.2.2 t ht
    · rw [boundary_Icc] at ht
      rcases ht with rfl | rfl
      · change farMap ⊥ ∈ _
        rw [farMap_bot, mem_marked_iff]
        exact Or.inl rfl
      · change farMap ⊤ ∈ _
        rw [farMap_top, mem_marked_iff]
        exact Or.inr (Or.inr rfl)
  refine ⟨by simp, hsm, ?_, ?_, hoff, hbd⟩
  · rintro (t | t)
    · exact Manifold.injective_mfderiv_sumElim_inl t ((hsm _).mdifferentiableAt (by simp))
        (injective_mfderiv_nearMap t)
    · exact Manifold.injective_mfderiv_sumElim_inr t ((hsm _).mdifferentiableAt (by simp))
        (injective_mfderiv_farMap t)
  · refine Topology.isEmbedding_restrict_of_injOn hsm.continuous hinj fun c hc u hu hcu => ?_
    have hc' : c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) := by
      rwa [← ModelWithCorners.compl_interior]
    exact hoff u hu (hcu ▸ hbd c hc')

/-! ### Vertical bands over the two arcs -/

/-- A smooth function on the interval, read on the real line through the projection to the
interval, is smooth on `[0, 1]`. -/
theorem contDiffOn_comp_projIcc {η : Icc (0 : ℝ) 1 → ℝ} (hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η) :
    ContDiffOn ℝ ∞ (fun t : ℝ => η (projIcc 0 1 zero_le_one t)) (Icc 0 1) :=
  contMDiffOn_iff_contDiffOn.1 (hη.comp_contMDiffOn contMDiffOn_projIcc)

/-- The vertical band over a curve of the interval, as a band over the parameters in
`[0, 1]`. -/
theorem band_eq {F : Type*} (γ : ℝ → F) (η : Icc (0 : ℝ) 1 → ℝ) (r : ℝ) :
    {p : F × ℝ | ∃ c : Icc (0 : ℝ) 1, p.1 = γ c ∧ |p.2 - η c| ≤ r} =
      {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧ |p.2 - η (projIcc 0 1 zero_le_one t)| ≤ r} := by
  ext p
  constructor
  · rintro ⟨c, h1, h2⟩
    exact ⟨c, c.2, h1, by rwa [projIcc_val]⟩
  · rintro ⟨t, ht, h1, h2⟩
    rw [projIcc_of_mem _ ht] at h2
    exact ⟨⟨t, ht⟩, h1, h2⟩

/-- **Every vertical band over an embedded arc has the class of the arc.**  Let `γ` be an arc of
a surface, smooth with nonzero velocity and injective on `[0, 1]`, that meets the boundary
exactly at its two ends, which lie over different connected components of the end locus `X`,
and let a vertical band over `γ` be a boundary tangle with one rectangle.  Then every tangle
whose points are the points `(γ c, h)` with `|h - η c| ≤ r`, for a smooth height `η` on the
interval and a half-width `r > 0`, has the class of this band in the skein module. -/
theorem mk_eq_of_band_arc {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    {X : Set M} (R : Type*) [CommRing R] (q : Rˣ) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1))
    (hγ' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t ≠ 0)
    (hinj : InjOn γ (Icc 0 1))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ I.boundary M ↔ t = 0 ∨ t = 1))
    (hX : γ 0 ∈ X ∧ γ 1 ∈ X)
    (hcomp : connectedComponentIn X (γ 0) ≠ connectedComponentIn X (γ 1))
    {η₀ : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h₀ : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η₀ r₀))
    {T : StatedTangle I X Unit} {η : Icc (0 : ℝ) 1 → ℝ} {r : ℝ} (hr : 0 < r)
    (hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η)
    (hT : T.1.1 = {p : M × ℝ | ∃ c : Icc (0 : ℝ) 1, p.1 = γ c ∧ |p.2 - η c| ≤ r}) :
    mk o X R q T = mk o X R q (arcTangle h₀ () ()) := by
  have h : IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ (fun t => η (projIcc 0 1 zero_le_one t)) r) :=
    isTangleParam_verticalArc _ hγ hγ' (contDiffOn_comp_projIcc hη) hr hinj hbd hX.1 hX.2
      (fun e => absurd e hcomp)
  have hT' : T = arcTangle h () () := by
    refine StatedTangle.ext_of_fst_eq ?_
    rw [hT, arcTangle_bands, image_verticalBand_bandRect _ _ hr]
    exact band_eq γ η r
  have hc := class_arcTangle_verticalBand_eq hr hr₀ h h₀ hinj hcomp () ()
  rw [hT']
  unfold MullerSkein.mk
  rw [hc]

/-- The union of the vertical bands over the two arcs, as bands over the parameters in
`[0, 1]`. -/
theorem bands_linkMap_eq (η : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → ℝ) (r : ℝ) :
    {p : EuclideanHalfSpace 2 × ℝ | ∃ c, p.1 = linkMap c ∧ |p.2 - η c| ≤ r} =
      {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = nearParam t ∧
          |p.2 - η (Sum.inl (projIcc 0 1 zero_le_one t))| ≤ r} ∪
        {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = farParam t ∧
          |p.2 - η (Sum.inr (projIcc 0 1 zero_le_one t))| ≤ r} := by
  rw [← band_eq nearParam (fun c => η (Sum.inl c)) r, ← band_eq farParam (fun c => η (Sum.inr c)) r]
  ext p
  simp only [mem_ofPred_eq, mem_union, Sum.exists]
  rfl

/-- The two ends of the near arc lie over different connected components of the marked
points. -/
theorem connectedComponentIn_nearParam_ne :
    connectedComponentIn (surface.marked : Set (EuclideanHalfSpace 2)) (nearParam 0) ≠
      connectedComponentIn (surface.marked : Set (EuclideanHalfSpace 2)) (nearParam 1) := by
  rw [nearParam_zero, nearParam_one]
  exact connectedComponentIn_marked_ne (by norm_num) pt_mem_marked.1 pt_mem_marked.2.1

/-- The two ends of the far arc lie over different connected components of the marked
points. -/
theorem connectedComponentIn_farParam_ne :
    connectedComponentIn (surface.marked : Set (EuclideanHalfSpace 2)) (farParam 0) ≠
      connectedComponentIn (surface.marked : Set (EuclideanHalfSpace 2)) (farParam 1) := by
  rw [farParam_zero, farParam_one]
  exact connectedComponentIn_marked_ne (by norm_num) pt_mem_marked.2.2.1 pt_mem_marked.2.1

variable (R : Type*) [CommRing R] (q : Rˣ)

/-- Every vertical band over the near arc that is a boundary tangle with one rectangle has the
class of the near arc. -/
theorem mk_arcTangle_near {η : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : IsTangleParam (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand nearParam η r)) :
    mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
        (arcTangle h () ()) =
      mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
        (nearArc pt_mem_marked) := by
  have hc := class_arcTangle_verticalBand_eq hr (by norm_num) h isTangleParam_near
    injOn_nearParam connectedComponentIn_nearParam_ne () ()
  unfold MullerSkein.mk
  rw [hc]
  rfl

/-- Every vertical band over the far arc that is a boundary tangle with one rectangle has the
class of the far arc. -/
theorem mk_arcTangle_far {η : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : IsTangleParam (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand farParam η r)) :
    mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
        (arcTangle h () ()) =
      mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
        (farArc pt_mem_marked) := by
  have hc := class_arcTangle_verticalBand_eq hr (by norm_num) h isTangleParam_far
    injOn_farParam connectedComponentIn_farParam_ne () ()
  unfold MullerSkein.mk
  rw [hc]
  rfl

/-- **Every vertical band over the near arc has the class of the near arc.**  A tangle of the
half-plane with the three marked points whose points are the points `(nearMap c, h)` with
`|h - η c| ≤ r`, for a smooth height `η` and a half-width `r > 0`, has the class of the near
arc in the skein module. -/
theorem mk_eq_of_band_nearMap
    {T : StatedTangle (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2)) Unit}
    {η : Icc (0 : ℝ) 1 → ℝ} {r : ℝ} (hr : 0 < r) (hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η)
    (hT : T.1.1 = {p : EuclideanHalfSpace 2 × ℝ | ∃ c, p.1 = nearMap c ∧ |p.2 - η c| ≤ r}) :
    mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q T =
      mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
        (nearArc pt_mem_marked) := by
  exact mk_eq_of_band_arc surface.orientation R q contMDiff_nearParam.contMDiffOn
    (fun t ht => VerticalArcTangle.mfderivWithin_curve_ne_zero isTangleParam_near ht)
    injOn_nearParam (fun t ht => nearParam_mem_boundary_iff ht)
    (by rw [nearParam_zero, nearParam_one]; exact ⟨pt_mem_marked.1, pt_mem_marked.2.1⟩)
    connectedComponentIn_nearParam_ne (by norm_num) isTangleParam_near hr hη hT

/-- **The union of vertical bands over the two arcs is a product.**  Let a tangle of the
half-plane with the three marked points be the set of the points `(linkMap c, h)` with
`|h - η c| ≤ r`, for a smooth height `η` on the two intervals and a half-width `r > 0`.  If the
band over the near arc ends above the band over the far arc at the marked point `(0, 9)`, the
class of the tangle is the class of the near arc times the class of the far arc; if it ends
below, the class of the tangle is the class of the far arc times the class of the near arc. -/
theorem mk_eq_of_bands_linkMap
    {T : StatedTangle (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2)) Unit}
    {η : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → ℝ} {r : ℝ} (hr : 0 < r)
    (hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η)
    (hT : T.1.1 = {p : EuclideanHalfSpace 2 × ℝ | ∃ c, p.1 = linkMap c ∧ |p.2 - η c| ≤ r}) :
    (η (Sum.inr ⊤) + r < η (Sum.inl ⊤) - r →
      mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q T =
        mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
            (nearArc pt_mem_marked) *
          mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
            (farArc pt_mem_marked)) ∧
    (η (Sum.inl ⊤) + r < η (Sum.inr ⊤) - r →
      mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q T =
        mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
            (farArc pt_mem_marked) *
          mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
            (nearArc pt_mem_marked)) := by
  have hη₁ : ContDiffOn ℝ ∞ (fun t : ℝ => η (Sum.inl (projIcc 0 1 zero_le_one t))) (Icc 0 1) :=
    contDiffOn_comp_projIcc (hη.comp ContMDiff.inl)
  have hη₂ : ContDiffOn ℝ ∞ (fun t : ℝ => η (Sum.inr (projIcc 0 1 zero_le_one t))) (Icc 0 1) :=
    contDiffOn_comp_projIcc (hη.comp ContMDiff.inr)
  have hn' := fun t ht => VerticalArcTangle.mfderivWithin_curve_ne_zero isTangleParam_near
    (t := t) ht
  have hf' := fun t ht => VerticalArcTangle.mfderivWithin_curve_ne_zero isTangleParam_far
    (t := t) ht
  have hXn : nearParam 0 ∈ (surface.marked : Set (EuclideanHalfSpace 2)) ∧
      nearParam 1 ∈ (surface.marked : Set (EuclideanHalfSpace 2)) := by
    rw [nearParam_zero, nearParam_one]
    exact ⟨pt_mem_marked.1, pt_mem_marked.2.1⟩
  have hXf : farParam 0 ∈ (surface.marked : Set (EuclideanHalfSpace 2)) ∧
      farParam 1 ∈ (surface.marked : Set (EuclideanHalfSpace 2)) := by
    rw [farParam_zero, farParam_one]
    exact ⟨pt_mem_marked.2.2.1, pt_mem_marked.2.1⟩
  have h01 : ∀ t : ℝ, t = 1 → t ∈ ({0, 1} : Set ℝ) := fun t ht => Or.inr ht
  have hc8 := connectedComponentIn_marked_ne (y := -8) (y' := -10) (by norm_num) pt_mem_marked.1
    pt_mem_marked.2.2.1
  have hc9 := connectedComponentIn_marked_ne (y := -8) (y' := 9) (by norm_num) pt_mem_marked.1
    pt_mem_marked.2.1
  have hc10 := connectedComponentIn_marked_ne (y := 9) (y' := -10) (by norm_num) pt_mem_marked.2.1
    pt_mem_marked.2.2.1
  have htop : projIcc (0 : ℝ) 1 zero_le_one 1 = ⊤ := projIcc_right _
  rw [bands_linkMap_eq] at hT
  constructor
  · intro hlt
    obtain ⟨h₁, h₂, e⟩ := mk_eq_mul_of_two_verticalArcs surface.orientation R q
      contMDiff_nearParam.contMDiffOn contMDiff_farParam.contMDiffOn hn' hf' injOn_nearParam
      injOn_farParam (fun t ht => nearParam_mem_boundary_iff ht)
      (fun t ht => farParam_mem_boundary_iff ht) hXn hXf connectedComponentIn_nearParam_ne
      connectedComponentIn_farParam_ne
      (fun t ht t' ht' e => ⟨h01 t (eq_one_of_nearParam_eq_farParam ht ht' e).1,
        h01 t' (eq_one_of_nearParam_eq_farParam ht ht' e).2⟩) hη₁ hη₂ hr
      (by
        rintro t (rfl | rfl) t' (rfl | rfl) e
        · rw [nearParam_zero, farParam_zero] at e
          exact absurd e hc8
        · rw [nearParam_zero, farParam_one] at e
          exact absurd e hc9
        · rw [nearParam_one, farParam_zero] at e
          exact absurd e hc10
        · rw [htop]
          exact hlt) hT
    rw [e, mk_arcTangle_near R q one_pos h₁, mk_arcTangle_far R q one_pos h₂]
  · intro hlt
    rw [union_comm] at hT
    obtain ⟨h₁, h₂, e⟩ := mk_eq_mul_of_two_verticalArcs surface.orientation R q
      contMDiff_farParam.contMDiffOn contMDiff_nearParam.contMDiffOn hf' hn' injOn_farParam
      injOn_nearParam (fun t ht => farParam_mem_boundary_iff ht)
      (fun t ht => nearParam_mem_boundary_iff ht) hXf hXn connectedComponentIn_farParam_ne
      connectedComponentIn_nearParam_ne
      (fun t ht t' ht' e => ⟨h01 t (eq_one_of_nearParam_eq_farParam ht' ht e.symm).2,
        h01 t' (eq_one_of_nearParam_eq_farParam ht' ht e.symm).1⟩) hη₂ hη₁ hr
      (by
        rintro t (rfl | rfl) t' (rfl | rfl) e
        · rw [nearParam_zero, farParam_zero] at e
          exact absurd e.symm hc8
        · rw [nearParam_one, farParam_zero] at e
          exact absurd e.symm hc10
        · rw [nearParam_zero, farParam_one] at e
          exact absurd e.symm hc9
        · rw [htop]
          exact hlt) hT
    rw [e, mk_arcTangle_far R q one_pos h₁, mk_arcTangle_near R q one_pos h₂]

/-- **Unions of vertical bands over the two arcs exist**, for both orders of the heights: for
constant heights `a` over the near arc and `b` over the far arc and a half-width `r > 0` such
that the two bands do not meet over the marked point `(0, 9)`, there is a tangle of the
half-plane with the three marked points whose points are the points of the two bands. -/
theorem exists_bands_linkMap (a b : ℝ) {r : ℝ} (hr : 0 < r)
    (hab : b + r < a - r ∨ a + r < b - r) :
    ∃ T : StatedTangle (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2)) Unit,
      T.1.1 = {p : EuclideanHalfSpace 2 × ℝ | ∃ c, p.1 = linkMap c ∧
        |p.2 - Sum.elim (fun _ => a) (fun _ => b) c| ≤ r} := by
  have hn' := fun t ht => VerticalArcTangle.mfderivWithin_curve_ne_zero isTangleParam_near
    (t := t) ht
  have hf' := fun t ht => VerticalArcTangle.mfderivWithin_curve_ne_zero isTangleParam_far
    (t := t) ht
  have hXn : nearParam 0 ∈ (surface.marked : Set (EuclideanHalfSpace 2)) ∧
      nearParam 1 ∈ (surface.marked : Set (EuclideanHalfSpace 2)) := by
    rw [nearParam_zero, nearParam_one]
    exact ⟨pt_mem_marked.1, pt_mem_marked.2.1⟩
  have hXf : farParam 0 ∈ (surface.marked : Set (EuclideanHalfSpace 2)) ∧
      farParam 1 ∈ (surface.marked : Set (EuclideanHalfSpace 2)) := by
    rw [farParam_zero, farParam_one]
    exact ⟨pt_mem_marked.2.2.1, pt_mem_marked.2.1⟩
  have h01 : ∀ t : ℝ, t = 1 → t ∈ ({0, 1} : Set ℝ) := fun t ht => Or.inr ht
  have hc8 := connectedComponentIn_marked_ne (y := -8) (y' := -10) (by norm_num) pt_mem_marked.1
    pt_mem_marked.2.2.1
  have hc9 := connectedComponentIn_marked_ne (y := -8) (y' := 9) (by norm_num) pt_mem_marked.1
    pt_mem_marked.2.1
  have hc10 := connectedComponentIn_marked_ne (y := 9) (y' := -10) (by norm_num) pt_mem_marked.2.1
    pt_mem_marked.2.2.1
  rw [bands_linkMap_eq]
  rcases hab with hab | hab
  · exact exists_tangle_two_verticalArcs
      contMDiff_nearParam.contMDiffOn contMDiff_farParam.contMDiffOn hn' hf' injOn_nearParam
      injOn_farParam (fun t ht => nearParam_mem_boundary_iff ht)
      (fun t ht => farParam_mem_boundary_iff ht) hXn hXf connectedComponentIn_nearParam_ne
      connectedComponentIn_farParam_ne
      (fun t ht t' ht' e => ⟨h01 t (eq_one_of_nearParam_eq_farParam ht ht' e).1,
        h01 t' (eq_one_of_nearParam_eq_farParam ht ht' e).2⟩) contDiffOn_const contDiffOn_const hr
      (by
        rintro t (rfl | rfl) t' (rfl | rfl) e
        · rw [nearParam_zero, farParam_zero] at e
          exact absurd e hc8
        · rw [nearParam_zero, farParam_one] at e
          exact absurd e hc9
        · rw [nearParam_one, farParam_zero] at e
          exact absurd e hc10
        · exact hab)
  · rw [union_comm]
    exact exists_tangle_two_verticalArcs
      contMDiff_farParam.contMDiffOn contMDiff_nearParam.contMDiffOn hf' hn' injOn_farParam
      injOn_nearParam (fun t ht => farParam_mem_boundary_iff ht)
      (fun t ht => nearParam_mem_boundary_iff ht) hXf hXn connectedComponentIn_farParam_ne
      connectedComponentIn_nearParam_ne
      (fun t ht t' ht' e => ⟨h01 t (eq_one_of_nearParam_eq_farParam ht' ht e.symm).2,
        h01 t' (eq_one_of_nearParam_eq_farParam ht' ht e.symm).1⟩) contDiffOn_const
      contDiffOn_const hr
      (by
        rintro t (rfl | rfl) t' (rfl | rfl) e
        · rw [nearParam_zero, farParam_zero] at e
          exact absurd e.symm hc8
        · rw [nearParam_one, farParam_zero] at e
          exact absurd e.symm hc10
        · rw [nearParam_zero, farParam_one] at e
          exact absurd e.symm hc9
        · exact hab)

/-! ### The ends of the two arcs -/

/-- The boundary points of the disjoint union of two intervals are the four end points. -/
theorem boundary_sum_eq :
    (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) =
      {Sum.inl ⊥, Sum.inl ⊤, Sum.inr ⊥, Sum.inr ⊤} := by
  rw [ModelWithCorners.boundary_disjointUnion, boundary_Icc]
  ext c
  simp only [image_insert_eq, image_singleton, mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

/-- The values of the two arcs at the four end points. -/
theorem linkMap_ends :
    linkMap (Sum.inl ⊥) = pt 0 (-8) ∧ linkMap (Sum.inl ⊤) = pt 0 9 ∧
      linkMap (Sum.inr ⊥) = pt 0 (-10) ∧ linkMap (Sum.inr ⊤) = pt 0 9 :=
  ⟨nearMap_bot, nearMap_top, farMap_bot, farMap_top⟩

/-- The boundary points of the two intervals that are sent to the marked point `(0, 9)` are the
two upper ends. -/
theorem ends_nine :
    {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) ∧ linkMap c = pt 0 9} =
      {Sum.inl ⊤, Sum.inr ⊤} := by
  obtain ⟨h1, h2, h3, h4⟩ := linkMap_ends
  rw [boundary_sum_eq]
  ext c
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩
    · rw [h1] at h
      exact absurd h (pt_zero_ne (by norm_num))
    · exact Or.inl rfl
    · rw [h3] at h
      exact absurd h (pt_zero_ne (by norm_num))
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), h2⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h4⟩

/-- The boundary point of the two intervals that is sent to the marked point `(0, -8)` is the
lower end of the near arc. -/
theorem ends_eight :
    {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) ∧ linkMap c = pt 0 (-8)} =
      {Sum.inl ⊥} := by
  obtain ⟨h1, h2, h3, h4⟩ := linkMap_ends
  rw [boundary_sum_eq]
  ext c
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩
    · rfl
    · rw [h2] at h
      exact absurd h (pt_zero_ne (by norm_num))
    · rw [h3] at h
      exact absurd h (pt_zero_ne (by norm_num))
    · rw [h4] at h
      exact absurd h (pt_zero_ne (by norm_num))
  · rintro rfl
    exact ⟨Or.inl rfl, h1⟩

/-- The boundary point of the two intervals that is sent to the marked point `(0, -10)` is the
lower end of the far arc. -/
theorem ends_ten :
    {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) ∧ linkMap c = pt 0 (-10)} =
      {Sum.inr ⊥} := by
  obtain ⟨h1, h2, h3, h4⟩ := linkMap_ends
  rw [boundary_sum_eq]
  ext c
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩
    · rw [h1] at h
      exact absurd h (pt_zero_ne (by norm_num))
    · rw [h2] at h
      exact absurd h (pt_zero_ne (by norm_num))
    · rfl
    · rw [h4] at h
      exact absurd h (pt_zero_ne (by norm_num))
  · rintro rfl
    exact ⟨Or.inr (Or.inr (Or.inl rfl)), h3⟩

/-- **The numbers of ends of the two arcs** at the three marked points: one end at `(0, -10)`,
one end at `(0, -8)`, and two ends at `(0, 9)`. -/
theorem ncard_ends_linkMap :
    {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) ∧
        linkMap c = pt 0 (-10)}.ncard = 1 ∧
      {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) ∧
        linkMap c = pt 0 (-8)}.ncard = 1 ∧
      {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) ∧
        linkMap c = pt 0 9}.ncard = 2 := by
  rw [ends_ten, ends_eight, ends_nine]
  exact ⟨ncard_singleton _, ncard_singleton _, ncard_pair Sum.inl_ne_inr⟩

/-- **The numbers of ends of the near arc** at the three marked points: no end at `(0, -10)`,
one end at `(0, -8)`, and one end at `(0, 9)`. -/
theorem ncard_ends_nearMap :
    {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∧ nearMap c = pt 0 (-10)}.ncard = 0 ∧
      {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∧ nearMap c = pt 0 (-8)}.ncard = 1 ∧
      {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∧ nearMap c = pt 0 9}.ncard = 1 := by
  have h10 : {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∧ nearMap c = pt 0 (-10)} = ∅ := by
    rw [boundary_Icc]
    ext c
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, h⟩
    · rw [nearMap_bot] at h
      exact absurd h (pt_zero_ne (by norm_num))
    · rw [nearMap_top] at h
      exact absurd h (pt_zero_ne (by norm_num))
  have h8 : {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∧ nearMap c = pt 0 (-8)} = {⊥} := by
    rw [boundary_Icc]
    ext c
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · rw [nearMap_top] at h
        exact absurd h (pt_zero_ne (by norm_num))
    · rintro rfl
      exact ⟨Or.inl rfl, nearMap_bot⟩
  have h9 : {c | c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∧ nearMap c = pt 0 9} = {⊤} := by
    rw [boundary_Icc]
    ext c
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rw [nearMap_bot] at h
        exact absurd h (pt_zero_ne (by norm_num))
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, nearMap_top⟩
  rw [h10, h8, h9]
  exact ⟨ncard_empty _, ncard_singleton _, ncard_singleton _⟩

/-! ### The near arc lies clockwise of the far arc at `(0, 9)` -/

/-- In the half-plane with the three marked points, the vectors from `p` to `x` and from `p` to
`y`, read in the chart at `p`, form a positively oriented pair exactly when their determinant
`Skein.EndOrder.cross p x y` is positive. -/
theorem isPositivePair_iff (p x y : EuclideanHalfSpace 2) :
    IsQuantumBracelet.IsPositivePair (surface.orientation.toFun p)
        (extChartAt (𝓡∂ 2) p x - extChartAt (𝓡∂ 2) p p)
        (extChartAt (𝓡∂ 2) p y - extChartAt (𝓡∂ 2) p p) ↔ 0 < cross p x y :=
  exists_basis_extChartAt_iff p x y

/-- The vector from `p` to a point does not form a positively oriented pair with itself. -/
theorem not_isPositivePair_self (p x : EuclideanHalfSpace 2) :
    ¬ IsQuantumBracelet.IsPositivePair (surface.orientation.toFun p)
        (extChartAt (𝓡∂ 2) p x - extChartAt (𝓡∂ 2) p p)
        (extChartAt (𝓡∂ 2) p x - extChartAt (𝓡∂ 2) p p) := by
  rw [isPositivePair_iff, cross]
  intro h
  linarith

/-- A point of the near arc and a point of the far arc at the same distance from `(0, 9)`, not
`(0, 9)` itself: the determinant of the vectors from `(0, 9)` to the first and to the second is
positive. -/
theorem cross_nearMap_farMap_pos {t t' : Icc (0 : ℝ) 1} (ht : nearMap t ≠ pt 0 9)
    (hd : sqDist (pt 0 9) (nearMap t) = sqDist (pt 0 9) (farMap t')) :
    0 < cross (pt 0 9) (nearMap t) (farMap t') :=
  cross_near_far_pos ⟨t, t.2, rfl⟩ ⟨t', t'.2, rfl⟩
    (fun e => ht (sqDist_eq_zero_iff.1 (hd.trans (sqDist_eq_zero_iff.2 e)))) hd

/-- **The near arc lies clockwise of the far arc**: for a point of the near arc and a point of
the far arc at the same distance from the marked point `p = (0, 9)`, other than `p`, the vectors
from `p` to the point of the near arc and to the point of the far arc form, in this order, a
positively oriented pair. -/
theorem isPositivePair_near_far {p : EuclideanHalfSpace 2} (hp : p = pt 0 9)
    {t t' : Icc (0 : ℝ) 1} (ht : nearMap t ≠ p)
    (hd : ‖extChartAt (𝓡∂ 2) p (nearMap t) - extChartAt (𝓡∂ 2) p p‖ =
      ‖extChartAt (𝓡∂ 2) p (farMap t') - extChartAt (𝓡∂ 2) p p‖) :
    IsQuantumBracelet.IsPositivePair (surface.orientation.toFun p)
      (extChartAt (𝓡∂ 2) p (nearMap t) - extChartAt (𝓡∂ 2) p p)
      (extChartAt (𝓡∂ 2) p (farMap t') - extChartAt (𝓡∂ 2) p p) := by
  subst hp
  exact (isPositivePair_iff _ _ _).2
    (cross_nearMap_farMap_pos ht ((norm_extChartAt_sub_eq_iff _ _ _).1 hd))

/-- The far arc does not lie clockwise of the near arc: for a point of the near arc and a point
of the far arc at the same distance from the marked point `p = (0, 9)`, other than `p`, the
vectors from `p` to the point of the far arc and to the point of the near arc do not form, in
this order, a positively oriented pair. -/
theorem not_isPositivePair_far_near {p : EuclideanHalfSpace 2} (hp : p = pt 0 9)
    {t t' : Icc (0 : ℝ) 1} (ht : nearMap t ≠ p)
    (hd : sqDist p (nearMap t) = sqDist p (farMap t')) :
    ¬ IsQuantumBracelet.IsPositivePair (surface.orientation.toFun p)
      (extChartAt (𝓡∂ 2) p (farMap t') - extChartAt (𝓡∂ 2) p p)
      (extChartAt (𝓡∂ 2) p (nearMap t) - extChartAt (𝓡∂ 2) p p) := by
  subst hp
  rw [isPositivePair_iff, cross_swap]
  have := cross_nearMap_farMap_pos ht hd
  intro h
  linarith

/-- **Points of the two arcs at the same distance from `(0, 9)`**: every neighbourhood of the
upper end of the near arc and every neighbourhood of the upper end of the far arc contain a
point of the near arc, other than `(0, 9)`, and a point of the far arc at the same distance
from `(0, 9)`. -/
theorem exists_near_far_sqDist_eq {U U' : Set (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)}
    (hU : U ∈ 𝓝 (Sum.inl ⊤)) (hU' : U' ∈ 𝓝 (Sum.inr ⊤)) :
    ∃ t t' : Icc (0 : ℝ) 1, Sum.inl t ∈ U ∧ Sum.inr t' ∈ U' ∧ nearMap t ≠ pt 0 9 ∧
      sqDist (pt 0 9) (nearMap t) = sqDist (pt 0 9) (farMap t') := by
  have h1 : Sum.inl ⁻¹' U ∈ 𝓝 (⊤ : Icc (0 : ℝ) 1) := continuous_inl.continuousAt hU
  have h2 : Sum.inr ⁻¹' U' ∈ 𝓝 (⊤ : Icc (0 : ℝ) 1) := continuous_inr.continuousAt hU'
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.1 h2
  by_contra hno
  push Not at hno
  have key : ∀ ε : ℝ, 0 < ε → ∀ s ∈ Ioo (0 : ℝ) (min (min ε₁ ε₂) 1),
      ∃ t : Icc (0 : ℝ) 1, (t : ℝ) = 1 - s ∧ (min (min ε₁ ε₂) 1 ≤ ε → t ∈ Metric.ball ⊤ ε) := by
    intro ε _ s hs
    have hs1 : s < 1 := lt_of_lt_of_le hs.2 (min_le_right _ _)
    refine ⟨⟨1 - s, by linarith, by linarith [hs.1]⟩, rfl, fun hε => ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |1 - s - 1| < ε
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  refine not_clockwise_farParam_nearParam ⟨min (min ε₁ ε₂) 1,
    lt_min (lt_min hε₁ hε₂) one_pos, fun s hs s' hs' hd => ?_⟩
  obtain ⟨t', ht', hb'⟩ := key ε₂ hε₂ s hs
  obtain ⟨t, ht, hb⟩ := key ε₁ hε₁ s' hs'
  have hs1 : s' < 1 := lt_of_lt_of_le hs'.2 (min_le_right _ _)
  refine absurd ?_ (hno t t' (hb₁ (hb ((min_le_left _ _).trans (min_le_left _ _))))
    (hb₂ (hb' ((min_le_left _ _).trans (min_le_right _ _)))) ?_)
  · change sqDist (pt 0 9) (nearParam t) = sqDist (pt 0 9) (farParam t')
    rw [ht, ht']
    exact hd.symm
  · change nearParam t ≠ pt 0 9
    rw [ht]
    exact (nearParam_one_sub_mem ⟨hs'.1, hs1⟩).2

/-- Every neighbourhood of a point of the two intervals contains a point with a different
image: the two arcs are injective. -/
theorem exists_linkMap_ne (c : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)
    {W : Set (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)} (hW : W ∈ 𝓝 c) : ∃ d ∈ W, linkMap d ≠ linkMap c := by
  rcases c with t₀ | t₀
  · have h1 : Sum.inl ⁻¹' W ∈ 𝓝 t₀ := continuous_inl.continuousAt hW
    obtain ⟨t, htne, ht⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {t₀}ᶜ h1)
    exact ⟨Sum.inl t, ht, fun e => htne (injective_nearMap e)⟩
  · have h1 : Sum.inr ⁻¹' W ∈ 𝓝 t₀ := continuous_inr.continuousAt hW
    obtain ⟨t, htne, ht⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {t₀}ᶜ h1)
    exact ⟨Sum.inr t, ht, fun e => htne (injective_farMap e)⟩

/-- **The strand of the near arc at `(0, 9)` lies clockwise of the strand of the far arc**: for
the points `d` of the first interval and `d'` of the second interval whose images are at the
same distance from `(0, 9)`, the image of `d` not being `(0, 9)`, the vectors from `(0, 9)` to
the image of `d` and to the image of `d'` form, in this order, a positively oriented pair. -/
theorem clockwise_inl_inr :
    ∃ U ∈ 𝓝 (Sum.inl ⊤ : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1),
      ∃ U' ∈ 𝓝 (Sum.inr ⊤ : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1), ∀ d ∈ U, ∀ d' ∈ U',
        linkMap d ≠ linkMap (Sum.inl ⊤) →
        ‖extChartAt (𝓡∂ 2) (linkMap (Sum.inl ⊤)) (linkMap d) -
            extChartAt (𝓡∂ 2) (linkMap (Sum.inl ⊤)) (linkMap (Sum.inl ⊤))‖ =
          ‖extChartAt (𝓡∂ 2) (linkMap (Sum.inl ⊤)) (linkMap d') -
            extChartAt (𝓡∂ 2) (linkMap (Sum.inl ⊤)) (linkMap (Sum.inl ⊤))‖ →
        IsQuantumBracelet.IsPositivePair (surface.orientation.toFun (linkMap (Sum.inl ⊤)))
          (extChartAt (𝓡∂ 2) (linkMap (Sum.inl ⊤)) (linkMap d) -
            extChartAt (𝓡∂ 2) (linkMap (Sum.inl ⊤)) (linkMap (Sum.inl ⊤)))
          (extChartAt (𝓡∂ 2) (linkMap (Sum.inl ⊤)) (linkMap d') -
            extChartAt (𝓡∂ 2) (linkMap (Sum.inl ⊤)) (linkMap (Sum.inl ⊤))) := by
  refine ⟨range Sum.inl, isOpen_range_inl.mem_nhds ⟨_, rfl⟩, range Sum.inr,
    isOpen_range_inr.mem_nhds ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ hne hd
  exact isPositivePair_near_far nearMap_top hne hd

/-- **The only pair of ends in clockwise order**: if two boundary points `c` and `c'` of the two
intervals have one image and the strand at `c'` lies clockwise of the strand at `c`, then `c'`
is the upper end of the near arc and `c` is the upper end of the far arc.  Here the strand at
`c'` lies clockwise of the strand at `c` when, for the points `d` near `c'` and `d'` near `c`
whose images are at the same distance from the image `p` of `c'`, the image of `d` not being
`p`, the vectors from `p` to the image of `d` and to the image of `d'` form, in this order, a
positively oriented pair. -/
theorem eq_of_clockwise {c c' : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1}
    (hc : c ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1))
    (hc' : c' ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1))
    (hcc : linkMap c = linkMap c')
    (h : ∃ U ∈ 𝓝 c', ∃ U' ∈ 𝓝 c, ∀ d ∈ U, ∀ d' ∈ U', linkMap d ≠ linkMap c' →
      ‖extChartAt (𝓡∂ 2) (linkMap c') (linkMap d) -
          extChartAt (𝓡∂ 2) (linkMap c') (linkMap c')‖ =
        ‖extChartAt (𝓡∂ 2) (linkMap c') (linkMap d') -
          extChartAt (𝓡∂ 2) (linkMap c') (linkMap c')‖ →
      IsQuantumBracelet.IsPositivePair (surface.orientation.toFun (linkMap c'))
        (extChartAt (𝓡∂ 2) (linkMap c') (linkMap d) -
          extChartAt (𝓡∂ 2) (linkMap c') (linkMap c'))
        (extChartAt (𝓡∂ 2) (linkMap c') (linkMap d') -
          extChartAt (𝓡∂ 2) (linkMap c') (linkMap c'))) :
    c' = Sum.inl ⊤ ∧ c = Sum.inr ⊤ := by
  obtain ⟨U, hU, U', hU', hcw⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := linkMap_ends
  by_cases hself : c = c'
  · subst hself
    obtain ⟨d, hd, hne⟩ := exists_linkMap_ne c (Filter.inter_mem hU hU')
    exact absurd (hcw d hd.1 d hd.2 hne rfl) (not_isPositivePair_self _ _)
  have hval : linkMap c = pt 0 9 ∨ linkMap c = pt 0 (-8) ∨ linkMap c = pt 0 (-10) := by
    have hc0 := hc
    rw [boundary_sum_eq] at hc0
    rcases hc0 with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3)
    · exact Or.inl h4
  rcases hval with h9 | h8 | h10
  · have m : c ∈ ({Sum.inl ⊤, Sum.inr ⊤} : Set (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)) := by
      rw [← ends_nine]
      exact ⟨hc, h9⟩
    have m' : c' ∈ ({Sum.inl ⊤, Sum.inr ⊤} : Set (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)) := by
      rw [← ends_nine]
      exact ⟨hc', hcc ▸ h9⟩
    rcases m with rfl | rfl <;> rcases m' with rfl | rfl
    · exact absurd rfl hself
    · exfalso
      obtain ⟨t, t', htU, htU', hne, hd⟩ := exists_near_far_sqDist_eq hU' hU
      have hfar : linkMap (Sum.inr t') ≠ linkMap (Sum.inr ⊤) := fun e =>
        hne (sqDist_eq_zero_iff.1 (hd.trans (sqDist_eq_zero_iff.2 (e.trans h4))))
      refine not_isPositivePair_far_near (p := linkMap (Sum.inr ⊤)) h4 (t := t) (t' := t')
        (by rw [h4]; exact hne) (by rw [h4]; exact hd)
        (hcw (Sum.inr t') htU' (Sum.inl t) htU hfar ?_)
      refine (norm_extChartAt_sub_eq_iff _ _ _).2 ?_
      rw [h4]
      exact hd.symm
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl hself
  · have m : c ∈ ({Sum.inl ⊥} : Set (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)) := by
      rw [← ends_eight]
      exact ⟨hc, h8⟩
    have m' : c' ∈ ({Sum.inl ⊥} : Set (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)) := by
      rw [← ends_eight]
      exact ⟨hc', hcc ▸ h8⟩
    exact absurd (m.trans m'.symm) hself
  · have m : c ∈ ({Sum.inr ⊥} : Set (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)) := by
      rw [← ends_ten]
      exact ⟨hc, h10⟩
    have m' : c' ∈ ({Sum.inr ⊥} : Set (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1)) := by
      rw [← ends_ten]
      exact ⟨hc', hcc ▸ h10⟩
    exact absurd (m.trans m'.symm) hself

/-! ### The near arc alone -/

/-- A vertical band over the near arc exists: the near arc itself. -/
theorem exists_band_nearMap :
    ∃ (T : StatedTangle (𝓡∂ 2) (surface.marked : Set (EuclideanHalfSpace 2)) Unit)
      (η : Icc (0 : ℝ) 1 → ℝ) (r : ℝ), 0 < r ∧ ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η ∧
        T.1.1 = {p : EuclideanHalfSpace 2 × ℝ | ∃ c, p.1 = nearMap c ∧ |p.2 - η c| ≤ r} := by
  refine ⟨nearArc pt_mem_marked, fun c => smoothAbs (param (-8) 9 c), 1 / 4, by norm_num,
    Manifold.contMDiff_comp_subtypeVal_Icc (contDiff_smoothAbs.comp (contDiff_param _ _)), ?_⟩
  have h1 : (nearArc pt_mem_marked).1.1 =
      verticalBand nearParam (fun t => smoothAbs (param (-8) 9 t)) (1 / 4) '' bandRect :=
    arcTangle_bands isTangleParam_near () ()
  rw [h1, image_verticalBand_bandRect _ _ (by norm_num)]
  ext p
  constructor
  · rintro ⟨t, ht, h2, h3⟩
    exact ⟨⟨t, ht⟩, h2, h3⟩
  · rintro ⟨c, h2, h3⟩
    exact ⟨c, c.2, h2, h3⟩

/-- No strand of the near arc lies clockwise of another strand with the same end point: the
near arc is injective, and a strand does not lie clockwise of itself. -/
theorem not_clockwise_nearMap {c c' : Icc (0 : ℝ) 1} (hcc : nearMap c = nearMap c') :
    ¬ ∃ U ∈ 𝓝 c', ∃ U' ∈ 𝓝 c, ∀ d ∈ U, ∀ d' ∈ U', nearMap d ≠ nearMap c' →
      ‖extChartAt (𝓡∂ 2) (nearMap c') (nearMap d) -
          extChartAt (𝓡∂ 2) (nearMap c') (nearMap c')‖ =
        ‖extChartAt (𝓡∂ 2) (nearMap c') (nearMap d') -
          extChartAt (𝓡∂ 2) (nearMap c') (nearMap c')‖ →
      IsQuantumBracelet.IsPositivePair (surface.orientation.toFun (nearMap c'))
        (extChartAt (𝓡∂ 2) (nearMap c') (nearMap d) -
          extChartAt (𝓡∂ 2) (nearMap c') (nearMap c'))
        (extChartAt (𝓡∂ 2) (nearMap c') (nearMap d') -
          extChartAt (𝓡∂ 2) (nearMap c') (nearMap c')) := by
  rintro ⟨U, hU, U', hU', hcw⟩
  obtain rfl : c = c' := injective_nearMap hcc
  obtain ⟨d, htne, hd⟩ := Filter.nonempty_of_mem
    (inter_mem_nhdsWithin {c}ᶜ (Filter.inter_mem hU hU'))
  exact absurd (hcw d hd.1 d hd.2 (fun e => htne (injective_nearMap e)) rfl)
    (not_isPositivePair_self _ _)

/-! ### A ring over which the two products of the two arcs are different -/

/-- The near arc times the far arc is `q` times the far arc times the near arc. -/
theorem mk_nearArc_mul_mk_farArc_eq :
    mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
          (nearArc pt_mem_marked) *
        mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
          (farArc pt_mem_marked) =
      (q : R) • (mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
          (farArc pt_mem_marked) *
        mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2)) R q
          (nearArc pt_mem_marked)) :=
  mk_nearArc_mul_mk_farArc pt_mem_marked countable_marked R q

/-- The unit `1 - i` of the ring `(ℤ/3)[i]`: its square is `i` and its fourth power is `-1`. -/
def fourthRoot : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ :=
  ⟨⟨1, -1⟩, ⟨-1, -1⟩, by decide, by decide⟩

/-- The fourth power of the unit `1 - i` of `(ℤ/3)[i]` is `-1`. -/
theorem val_fourthRoot_pow_four :
    ((fourthRoot ^ 4 : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ) :
      QuadraticAlgebra (ZMod 3) (-1) 0) = -1 := by
  decide

/-- The ring `(ℤ/3)[i]` is a field: every nonzero element has an inverse. -/
theorem exists_mul_eq_one {u : QuadraticAlgebra (ZMod 3) (-1) 0} (hu : u ≠ 0) :
    ∃ z, z * u = 1 := by
  have key : ∀ a b : ZMod 3, (⟨a, b⟩ : QuadraticAlgebra (ZMod 3) (-1) 0) ≠ 0 →
      ∃ c d : ZMod 3, (⟨c, d⟩ : QuadraticAlgebra (ZMod 3) (-1) 0) * ⟨a, b⟩ = 1 := by
    decide
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d, h⟩ := key a b hu
  exact ⟨_, h⟩

/-- Over the field `(ℤ/3)[i]`, different multiples of a nonzero vector are different. -/
theorem smul_ne_smul {M : Type*} [AddCommGroup M] [Module (QuadraticAlgebra (ZMod 3) (-1) 0) M]
    {x : M} (hx : x ≠ 0) {u v : QuadraticAlgebra (ZMod 3) (-1) 0} (huv : u ≠ v) :
    u • x ≠ v • x := by
  intro e
  obtain ⟨z, hz⟩ := exists_mul_eq_one (sub_ne_zero.2 huv)
  have h0 : (u - v) • x = 0 := by
    rw [sub_smul, e, sub_self]
  refine hx ?_
  calc x = (z * (u - v)) • x := by rw [hz, one_smul]
    _ = 0 := by rw [mul_smul, h0, smul_zero]

/-- **The two products of the two arcs are different** over the ring `(ℤ/3)[i]` at the
parameter `q = (1 - i) ^ 4 = -1`. -/
theorem mk_nearArc_mul_mk_farArc_ne :
    mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
          (QuadraticAlgebra (ZMod 3) (-1) 0) (fourthRoot ^ 4) (nearArc pt_mem_marked) *
        mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
          (QuadraticAlgebra (ZMod 3) (-1) 0) (fourthRoot ^ 4) (farArc pt_mem_marked) ≠
      mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
          (QuadraticAlgebra (ZMod 3) (-1) 0) (fourthRoot ^ 4) (farArc pt_mem_marked) *
        mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
          (QuadraticAlgebra (ZMod 3) (-1) 0) (fourthRoot ^ 4) (nearArc pt_mem_marked) := by
  have hne := mk_stack_nearArc_farArc_ne pt_mem_marked countable_marked val_zero_of_mem_marked
    surface.orientation (R := QuadraticAlgebra (ZMod 3) (-1) 0) (q := fourthRoot ^ 4)
    val_fourthRoot_pow_four (by decide)
  rwa [← mk_mul_mk, ← mk_mul_mk] at hne

/-- Over `(ℤ/3)[i]` at `q = -1` the product of the far arc and the near arc is not zero. -/
theorem mk_farArc_mul_mk_nearArc_ne_zero :
    mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
          (QuadraticAlgebra (ZMod 3) (-1) 0) (fourthRoot ^ 4) (farArc pt_mem_marked) *
        mk surface.orientation (surface.marked : Set (EuclideanHalfSpace 2))
          (QuadraticAlgebra (ZMod 3) (-1) 0) (fourthRoot ^ 4) (nearArc pt_mem_marked) ≠ 0 := by
  intro e
  refine mk_nearArc_mul_mk_farArc_ne ?_
  rw [mk_nearArc_mul_mk_farArc_eq, e, smul_zero]

end Skein.TwoArcsLift
