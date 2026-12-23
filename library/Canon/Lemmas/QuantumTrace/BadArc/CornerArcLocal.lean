/-
Vertical arcs in the half-square of a chart at a boundary puncture have one class.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Skein.LocalArcClass
import Canon.Lemmas.Skein.TwoPunctures

/-!
# Vertical arcs near a boundary puncture

Let `ψ` be a chart of the oriented surface `S` at a boundary puncture: a map from the half-plane
which, away from the origin, is smooth, preserves the orientation and sends exactly the boundary
points to boundary points, and which is injective on the open half-square `|x₀|, |x₁| < 3`
without the origin.  These are the first four conditions of `Skein.IsOrientedCorner`; the
condition that the corner curve cuts off no half-disc is not used.

The image of the open half-square without the origin is an open part of `S`, and `ψ` gives it
global plane coordinates (`Skein.IsPlaneCoordinates`), by the inverse function theorem at the
boundary.  The interior region is the open half-square, a convex region, and the two boundary
rays are the two halves of a segment of the line `x₀ = 0`.  So the local classification of
vertical arcs (`Skein.IsPlaneCoordinates.class_eq_of_isVerticalArc_opens`) applies: two vertical
arcs of `S` over the image of the half-square, which go from the ray leaving the puncture to the
ray arriving at it, with the same states, are isotopic stated tangles of `S`, provided that
their ends have the same order of heights when the two rays lie on one boundary component of
`S`.  In particular a corner arc and any deeper copy of it have the same class.

## Main definitions and statements

* `Skein.cornerSquare`: the open half-square without the origin.
* `Skein.exists_isPlaneCoordinates_cornerSquare`: the plane coordinates of the image of the
  half-square under a chart at a boundary puncture.
* `Skein.StatedTangle.class_eq_of_isVerticalArc_cornerSquare`: the classification of the vertical
  arcs between the two rays.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open HalfPlaneOpens

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The open half-square without the origin: the points of the half-plane other than the origin
both of whose coordinates have absolute value less than `3`.  It is the interior of the standard
half-disc, without the origin. -/
def cornerSquare : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{x | x ≠ 0 ∧ ∀ k, |x.1 k| < 3}, by
    have h1 : IsOpen {x : EuclideanHalfSpace 2 | x ≠ 0} := isOpen_compl_zero
    have h2 : IsOpen {x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| < 3} := by
      have e : {x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| < 3} = ⋂ k, {x | |x.1 k| < 3} := by
        ext x
        simp
      rw [e]
      refine isOpen_iInter_of_finite fun k => isOpen_lt ?_ continuous_const
      exact continuous_abs.comp ((continuous_apply k).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
    exact h1.inter h2⟩

/-- The point of the half-plane with given coordinates, in its two forms. -/
theorem halfPlanePt_eq_halfPlaneBand_pt (a b : ℝ) : halfPlanePt a b = HalfPlaneBand.pt a b :=
  Subtype.ext (HalfPlaneBand.pt_val a b).symm

/-- The point of the half-plane whose coordinates are those of a point of the plane with
nonnegative first coordinate, other than the origin, both of absolute value less than `3`, lies
in the open half-square without the origin. -/
theorem halfPlanePt_mem_cornerSquare {x : EuclideanSpace ℝ (Fin 2)} (h0 : 0 ≤ x 0) (hx : x ≠ 0)
    (h3 : ∀ k, |x k| < 3) : halfPlanePt (x 0) (x 1) ∈ cornerSquare := by
  have hval : (halfPlanePt (x 0) (x 1)).1 = x := by
    ext k
    fin_cases k
    · exact max_eq_left h0
    · rfl
  refine ⟨fun h => hx ?_, fun k => by rw [hval]; exact h3 k⟩
  rw [← hval, h]
  rfl

/-- **The plane coordinates of a chart at a boundary puncture.**  Let `ψ` be a map from the
half-plane to the oriented surface `S` which, away from the origin, is smooth, preserves the
orientation and sends exactly the boundary points to boundary points, and which is injective on
the open half-square without the origin.  Then the image of the half-square is an open part of
`S` with global plane coordinates, whose interior region is the open half-square of the plane and
in which `ψ` is the parametrisation. -/
theorem exists_isPlaneCoordinates_cornerSquare {o : Manifold.Orientation (𝓡∂ 2) S}
    {ψ : EuclideanHalfSpace 2 → S} (h₁ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ {0}ᶜ)
    (h₂ : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt o ψ x) (h₃ : InjOn ψ cornerSquare)
    (h₄ : ∀ x ≠ 0, (ψ x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0)) :
    ∃ (V : TopologicalSpace.Opens S) (par : EuclideanSpace ℝ (Fin 2) → V)
      (pl : V → EuclideanSpace ℝ (Fin 2)),
      (V : Set S) = ψ '' cornerSquare ∧
      IsPlaneCoordinates {x | 0 < x 0 ∧ ∀ k, |x k| < 3}
        {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ∀ k, |x k| < 3} par pl ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 → x ≠ 0 → (∀ k, |x k| < 3) →
        (par x : S) = ψ (halfPlanePt (x 0) (x 1)) := by
  classical
  -- the chart on the open half-square is a local diffeomorphism
  have hjs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (fun w : cornerSquare => ψ w) :=
    h₁.comp_contMDiff contMDiff_subtype_val fun w => w.2.1
  have hψd : ∀ w : cornerSquare, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ w := fun w =>
    ((h₁ w w.2.1).contMDiffAt (isOpen_compl_zero.mem_nhds w.2.1)).mdifferentiableAt (by simp)
  have hjb : ∀ w : cornerSquare,
      Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun w : cornerSquare => ψ w) w) := fun w => by
    obtain ⟨A, hA, -⟩ := Manifold.Orientation.PreservesAt.comp (h₂ w w.2.1)
      (halfPlaneOrientation.restrictOpens_preserves cornerSquare w) (hψd w)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    have e : ⇑(mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun w : cornerSquare => ψ w) w) = ⇑A :=
      funext fun v => (hA v).symm
    rw [e]
    exact A.bijective
  have hjl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (fun w : cornerSquare => ψ w) := fun w =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hjs (hjb w)
      (Filter.Eventually.of_forall fun y hy =>
        (h₄ y y.2.1).2 ((mem_boundary_opens_iff y).1 hy))
  have himg : ψ '' cornerSquare = range fun w : cornerSquare => ψ w := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.2, rfl⟩
  have hopen : IsOpen (ψ '' cornerSquare) := by
    rw [himg]
    exact hjl.isOpen_range
  -- the diffeomorphism from the half-square onto its image
  set V : TopologicalSpace.Opens S := ⟨ψ '' cornerSquare, hopen⟩ with hV
  set r : cornerSquare → V := fun w => ⟨ψ w, w, w.2, rfl⟩ with hr_def
  have hr : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ r := fun w =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val V (r w)) (hjl w)
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hjl w).contMDiffAt.continuousAt)
  have hbij : Function.Bijective r := by
    refine ⟨fun w w' h => Subtype.ext (h₃ w.2 w'.2 (congrArg Subtype.val h)), fun v => ?_⟩
    obtain ⟨x, hx, hxv⟩ := v.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxv⟩
  set Φ := hr.diffeomorphOfBijective hbij with hΦ
  have hΦval : ∀ w : cornerSquare, (Φ w : S) = ψ w := fun w => rfl
  -- a point of the half-square
  have hw₀ : halfPlanePt 1 0 ∈ cornerSquare := by
    refine ⟨fun h => ?_, fun k => ?_⟩
    · have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) h
      have h1 : (halfPlanePt 1 0).1 0 = 1 := max_eq_left zero_le_one
      have h2 : (0 : EuclideanHalfSpace 2).1 0 = 0 := rfl
      simp only [h1, h2] at h0
      exact one_ne_zero h0
    · fin_cases k
      · have h1 : (halfPlanePt 1 0).1 0 = 1 := max_eq_left zero_le_one
        change |(halfPlanePt 1 0).1 0| < 3
        rw [h1]
        norm_num
      · change |(0 : ℝ)| < 3
        norm_num
  set w₀ : cornerSquare := ⟨halfPlanePt 1 0, hw₀⟩ with hw₀_def
  refine ⟨V, fun x => Φ (toOpens cornerSquare w₀ (halfPlanePt (x 0) (x 1))),
    fun v => (Φ.symm v : EuclideanHalfSpace 2).1, rfl, ?_, fun x h0 hx h3 => ?_⟩
  · have hD : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 ∧ x ≠ 0 ∧ (∀ k, |x k| < 3) →
        (toOpens cornerSquare w₀ (halfPlanePt (x 0) (x 1)) : EuclideanHalfSpace 2).1 = x := by
      rintro x ⟨h0, hx, h3⟩
      rw [coe_toOpens (halfPlanePt_mem_cornerSquare h0 hx h3)]
      ext k
      fin_cases k
      · exact max_eq_left h0
      · rfl
    refine ⟨?_, fun x hx => ⟨hx.1.le, fun h => ?_, hx.2⟩, ?_, ?_, fun x hx => ?_, fun y => ?_,
      fun y => ?_, fun y => ?_⟩
    · have e : {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ∀ k, |x k| < 3} =
          {x | 0 < x 0} ∩ ⋂ k, {x | |x k| < 3} := by
        ext x
        simp
      rw [e]
      exact (isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const)
    · rw [h] at hx
      exact lt_irrefl _ hx.1
    · refine Φ.contMDiff.comp_contMDiffOn (contMDiffOn_toOpens.comp ?_ fun x hx => ?_)
      · have e : (fun x : EuclideanSpace ℝ (Fin 2) => halfPlanePt (x 0) (x 1)) =
            fun x => HalfPlaneBand.pt (x 0) (x 1) :=
          funext fun x => halfPlanePt_eq_halfPlaneBand_pt _ _
        rw [e]
        exact HalfPlaneBand.contMDiffOn_pt (by fun_prop) (by fun_prop) fun x hx => hx.1
      · exact halfPlanePt_mem_cornerSquare hx.1 hx.2.1 hx.2.2
    · exact ((𝓡∂ 2).contMDiff.comp contMDiff_subtype_val).comp Φ.symm.contMDiff
    · rw [Φ.symm_apply_apply]
      exact hD x hx
    · rw [halfPlanePt_eq_halfPlaneBand_pt, HalfPlaneArc.pt_val_self, toOpens_coe,
        Φ.apply_symm_apply]
    · exact ⟨(Φ.symm y : EuclideanHalfSpace 2).2, fun h => (Φ.symm y).2.1 (Subtype.ext h),
        (Φ.symm y).2.2⟩
    · have hy : (y : S) = ψ (Φ.symm y) := by
        rw [← hΦval, Φ.apply_symm_apply]
      have hb : y ∈ (𝓡∂ 2).boundary V ↔ (y : S) ∈ (𝓡∂ 2).boundary S := by
        change (𝓡∂ 2).IsBoundaryPoint y ↔ (𝓡∂ 2).IsBoundaryPoint (y : S)
        rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
        rfl
      rw [hb, hy, h₄ _ (Φ.symm y).2.1]
      constructor
      · intro h hK
        exact (ne_of_gt hK.1) h
      · intro h
        by_contra hne
        exact h ⟨lt_of_le_of_ne (Φ.symm y : EuclideanHalfSpace 2).2 (Ne.symm hne),
          (Φ.symm y).2.2⟩
  · change (Φ (toOpens cornerSquare w₀ (halfPlanePt (x 0) (x 1))) : S) = _
    rw [hΦval, coe_toOpens (halfPlanePt_mem_cornerSquare h0 hx h3)]

/-- **Vertical arcs between the two rays of a chart at a boundary puncture are isotopic.**  Let
`ψ` be a map from the half-plane to the oriented surface `S` which, away from the origin, is
smooth, preserves the orientation and sends exactly the boundary points to boundary points, and
which is injective on the open half-square without the origin.  Two vertical arcs of `S` whose
bands lie over the image of the half-square, which start on one of the two boundary rays, at
`ψ (0, a)` and at `ψ (0, a')`, and finish on the other one, at `ψ (0, b)` and at `ψ (0, b')`,
with the same states at their ends, are isotopic stated tangles of `S`, provided that, when the
two ends of the first arc lie over one component of the boundary of `S`, the ends of the two
arcs have the same order of heights.  The numbers `a`, `a'` have one sign and `b`, `b'` the
other; all four have absolute value less than `3`. -/
theorem StatedTangle.class_eq_of_isVerticalArc_cornerSquare
    {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
    (h₁ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ {0}ᶜ)
    (h₂ : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt o ψ x) (h₃ : InjOn ψ cornerSquare)
    (h₄ : ∀ x ≠ 0, (ψ x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0))
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} {p₁ p₂ q₁ q₂ : S × ℝ} {ε ε' : ℤˣ}
    (hT : T.IsVerticalArc p₁ p₂ ε ε') (hT' : T'.IsVerticalArc q₁ q₂ ε ε')
    (hTV : ∀ p ∈ T.1.1, p.1 ∈ ψ '' cornerSquare) (hTV' : ∀ p ∈ T'.1.1, p.1 ∈ ψ '' cornerSquare)
    {a b a' b' : ℝ} (ha : |a| < 3) (hb : |b| < 3) (ha' : |a'| < 3) (hb' : |b'| < 3)
    (hab : a * b < 0) (haa' : 0 < a * a') (hbb' : 0 < b * b')
    (hp₁ : p₁.1 = ψ (halfPlanePt 0 a)) (hp₂ : p₂.1 = ψ (halfPlanePt 0 b))
    (hq₁ : q₁.1 = ψ (halfPlanePt 0 a')) (hq₂ : q₂.1 = ψ (halfPlanePt 0 b'))
    (hord : connectedComponentIn ((𝓡∂ 2).boundary S) p₁.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) p₂.1 → 0 < (p₁.2 - p₂.2) * (q₁.2 - q₂.2)) :
    (Quot.mk _ T : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) = Quot.mk _ T' := by
  obtain ⟨V, par, pl, hV, hc, hpar⟩ := exists_isPlaneCoordinates_cornerSquare h₁ h₂ h₃ h₄
  have hmemV : ∀ y : S, y ∈ ψ '' cornerSquare → y ∈ V := fun y hy => by
    have : y ∈ (V : Set S) := by rwa [hV]
    exact this
  -- the two boundary rays, in the plane
  set A : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∧ 0 < a * x 1 ∧ |x 1| < 3} with hA_def
  set B : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∧ 0 < b * x 1 ∧ |x 1| < 3} with hB_def
  have hlin : ∀ k : Fin 2, IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x k) := fun k =>
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have habs : ∀ k : Fin 2, Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | |x k| < 3} := fun k => by
    have e : {x : EuclideanSpace ℝ (Fin 2) | |x k| < 3} = {x | -3 < x k} ∩ {x | x k < 3} := by
      ext x
      exact (abs_lt : |x k| < 3 ↔ -3 < x k ∧ x k < 3)
    rw [e]
    exact (convex_halfSpace_gt (hlin k) (-3 : ℝ)).inter (convex_halfSpace_lt (hlin k) (3 : ℝ))
  have hray : ∀ c : ℝ, Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < c * x 1 ∧
      |x 1| < 3} := by
    intro c
    have hc : IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin 2) => c * x 1) :=
      ⟨fun x y => by simp [mul_add], fun s x => by simp [mul_left_comm]⟩
    have e : {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < c * x 1 ∧ |x 1| < 3} =
        {x | x 0 = 0} ∩ ({x | 0 < c * x 1} ∩ {x | |x 1| < 3}) := by
      ext x
      rfl
    rw [e]
    exact (convex_hyperplane (hlin 0) (0 : ℝ)).inter
      ((convex_halfSpace_gt hc (0 : ℝ)).inter (habs 1))
  have hsub : ∀ c : ℝ, {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < c * x 1 ∧ |x 1| < 3} ⊆
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ∀ k, |x k| < 3} \ {x | 0 < x 0 ∧ ∀ k, |x k| < 3} := by
    intro c x hx
    refine ⟨⟨hx.1.ge, fun h => ?_, fun k => ?_⟩, fun hK => (ne_of_gt hK.1) hx.1⟩
    · have h1 := hx.2.1
      rw [h] at h1
      simp at h1
    · fin_cases k
      · change |x 0| < 3
        rw [hx.1]
        norm_num
      · exact hx.2.2
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    nlinarith [mul_pos hxA.2.1 hxB.2.1, sq_nonneg (x 1)]
  -- the region is convex, in the open half-plane, and the rays lie in its closure
  have hKc : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ∀ k, |x k| < 3} := by
    have e : {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ∀ k, |x k| < 3} =
        {x | 0 < x 0} ∩ ⋂ k, {x | |x k| < 3} := by
      ext x
      simp
    rw [e]
    exact (convex_halfSpace_gt (hlin 0) (0 : ℝ)).inter (convex_iInter habs)
  have hDK : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ∀ k, |x k| < 3},
      x ∉ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ∀ k, |x k| < 3} →
      x 0 = 0 ∧ x ∈ closure {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ∀ k, |x k| < 3} := by
    intro x hx hxK
    have h0 : x 0 = 0 := by
      by_contra hne
      exact hxK ⟨lt_of_le_of_ne hx.1 (Ne.symm hne), hx.2.2⟩
    refine ⟨h0, ?_⟩
    have htend : Filter.Tendsto
        (fun t : ℝ => x + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)))
        (𝓝[>] 0) (𝓝 x) := by
      have hcont : Continuous
          (fun t : ℝ => x + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) := by
        fun_prop
      have h := hcont.tendsto 0
      rw [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have e0 : (x + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0 = t := by
      simp [h0]
    have e1 : (x + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 1 = x 1 := by
      simp
    refine ⟨by rw [e0]; exact ht.1, fun k => ?_⟩
    fin_cases k
    · change |(x + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0| < 3
      rw [e0, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · change |(x + t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 1| < 3
      rw [e1]
      exact hx.2.2 1
  -- the end points
  have hend : ∀ {c : ℝ} {d : ℝ}, |d| < 3 → 0 < c * d →
      ∀ {y : S}, y = ψ (halfPlanePt 0 d) →
      ∃ x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < c * x 1 ∧ |x 1| < 3},
        (par x : S) = y := by
    intro c d hd hcd y hy
    have hx : (!₂[0, d] : EuclideanSpace ℝ (Fin 2)) ∈
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < c * x 1 ∧ |x 1| < 3} :=
      ⟨rfl, hcd, hd⟩
    refine ⟨!₂[0, d], hx, ?_⟩
    have hxD := (hsub c hx).1
    rw [hpar _ hxD.1 hxD.2.1 hxD.2.2, hy]
    rfl
  have hsq : ∀ c : ℝ, 0 < c * c ↔ c ≠ 0 := fun c => mul_self_pos
  have ha0 : a ≠ 0 := fun h => by simp [h] at hab
  have hb0 : b ≠ 0 := fun h => by simp [h] at hab
  exact hc.class_eq_of_isVerticalArc_opens o hKc (fun x hx => hx.1) hDK (hray a) (hray b)
    (hsub a) (hsub b) hdisj hT hT' (fun p hp => hmemV _ (hTV p hp))
    (fun p hp => hmemV _ (hTV' p hp)) (hend ha ((hsq a).2 ha0) hp₁)
    (hend hb ((hsq b).2 hb0) hp₂) (hend ha' haa' hq₁) (hend hb' hbb' hq₂) hord

end Skein
