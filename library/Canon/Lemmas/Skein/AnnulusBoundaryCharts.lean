/-
Oriented boundary charts and boundary arcs of the closed annulus.
-/
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Skein.BigonCharts
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Surface.CutExamples
import Canon.Lemmas.Surface.TorusOrientation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.UnitInterval

/-!
# Oriented boundary charts of the closed annulus

The closed annulus `circle × [0, 1]` of `Canon.Lemmas.Surface.CutExamples` is a compact surface
with boundary charted over the closed half-plane.  This file orients it, gives
orientation-preserving charts at its boundary circle `circle × {0}` (`Skein.IsOrientedHalfDisc`)
and studies the arcs of this circle: the images of closed intervals of angles.

## Main definitions and statements

* `Surface.CutExamples.annulusOrientation`: the standard orientation of the annulus, the product
  of the counterclockwise orientation of the circle and of the orientation of the interval.
* `Surface.CutExamples.annulusPt`: the point of the boundary circle at a given angle; it is
  continuous, and injective on `[0, 6]`.
* `Surface.CutExamples.annulusChart a b`: the map
  `(x₀, x₁) ↦ (exp (i (b - a x₁)), x₀ / (1 + x₀))` from the half-plane to the annulus; for
  `0 < a ≤ 1` it is an orientation-preserving chart of the annulus at its boundary
  (`Surface.CutExamples.isOrientedHalfDisc_annulusChart`).
* `Surface.CutExamples.annulusEdge t₀ t₁`: the arc with the angles between `t₀` and `t₁`, and
  `Surface.CutExamples.annulusEdgeParam t₀ t₁`: its parametrisation by the unit interval, affine
  in the angle, which for `t₀ < t₁ ≤ t₀ + 1` is the restriction `t ↦ ψ (0, -t)` of an
  orientation-preserving chart `ψ`.
* `Surface.CutExamples.annulusEdgeSeq`: a sequence of pairwise disjoint arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.CutExamples

open Skein Skein.Bigon Skein.HalfPlaneBoundary

/-- The standard orientation of the closed annulus: the product of the counterclockwise
orientation of the circle and of the orientation of the interval. -/
def annulusOrientation : Manifold.Orientation (𝓡∂ 2) Annulus :=
  Manifold.EuclideanProdOverHalfSpace.orientation annulusCoords annulusCoords_inr
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1))

/-- The point at the angle `t` of the boundary circle `circle × {0}` of the closed annulus. -/
def annulusPt (t : ℝ) : Annulus :=
  Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _ (Circle.exp t, ⊥)

/-- The points `annulusPt t` are boundary points of the annulus. -/
theorem annulusPt_mem_boundary (t : ℝ) : annulusPt t ∈ (𝓡∂ 2).boundary Annulus := by
  rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
    ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  exact ⟨(Circle.exp t, (⊥ : Set.Icc (0 : ℝ) 1)), ⟨mem_univ _, Or.inl rfl⟩, rfl⟩

/-- The parametrisation of the boundary circle by the angle is continuous. -/
theorem continuous_annulusPt : Continuous annulusPt :=
  (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).continuous.comp
    (Circle.exp.continuous.prodMk continuous_const)

/-- Two angles that differ by less than `2 π` and give the same point of the circle are
equal. -/
theorem eq_of_circleExp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) (hst : |s - t| ≤ 6) :
    s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := Real.pi_gt_three
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [(abs_le.1 hst).1, (abs_le.1 hst).2]
    · have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hgt
      nlinarith [(abs_le.1 hst).1, (abs_le.1 hst).2]
  rw [hm0] at hm
  simpa using hm

/-- The parametrisation of the boundary circle by the angle is injective on `[0, 6]`, an
interval shorter than `2 π`. -/
theorem injOn_annulusPt : InjOn annulusPt (Icc 0 6) := by
  intro t ht t' ht' h
  have h1 : Circle.exp t = Circle.exp t' :=
    congrArg Prod.fst ((Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _).injective h)
  exact eq_of_circleExp_eq h1 (abs_le.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩)

/-! ### Charts at the boundary circle -/

/-- The map `(x₀, x₁) ↦ (exp (i (b - a x₁)), x₀ / (1 + x₀))` from the closed half-plane to the
product `circle × [0, 1]`. -/
def annulusChartCore (a b : ℝ) (x : EuclideanHalfSpace 2) : Circle × Icc (0 : ℝ) 1 :=
  (Circle.exp (b - a * x.1 1), projIcc 0 1 zero_le_one (x.1 0 / (1 + x.1 0)))

/-- The second coordinate of the image of a point of the half-plane. -/
theorem annulusChartCore_snd_coe (a b : ℝ) (x : EuclideanHalfSpace 2) :
    ((annulusChartCore a b x).2 : ℝ) = x.1 0 / (1 + x.1 0) :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (div_one_add_mem_Icc x.2))

/-- The map from the half-plane to the product `circle × [0, 1]` is smooth. -/
theorem contMDiff_annulusChartCore (a b : ℝ) :
    ContMDiff (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 1)) ∞ (annulusChartCore a b) := by
  have hs : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (stripMap (fun t => t / (1 + t)) fun y => b - a * y) := by
    refine contMDiff_stripMap ?_ (fun t ht => div_one_add_mem_Icc ht) (by fun_prop)
    refine contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun t ht => ?_
    have h0 : (0 : ℝ) ≤ t := ht
    have h1 : (0 : ℝ) < 1 + t := by linarith
    exact h1.ne'
  exact ((contMDiff_circleExp.comp contMDiff_snd).comp hs).prodMk (contMDiff_fst.comp hs)

/-- For `a > 0` the map from the half-plane to the product `circle × [0, 1]` preserves
orientation: the direction of decreasing `x₁`, that of the boundary of the half-plane, goes to
the counterclockwise direction of the circle. -/
theorem preserves_annulusChartCore {a : ℝ} (ha : 0 < a) (b : ℝ) :
    halfPlaneOrientation.Preserves
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) (annulusChartCore a b) := by
  intro x
  have hpos : 0 < 1 + x.1 0 := by
    have := x.2
    linarith
  set f : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun p =>
    projIcc (0 : ℝ) 1 zero_le_one (Manifold.halfLineCoord p / (1 + Manifold.halfLineCoord p))
  have hf : ∀ p, (f p : ℝ) = (fun t : ℝ => t / (1 + t)) (Manifold.halfLineCoord p) := fun p =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (div_one_add_mem_Icc p.2))
  have hφ : HasDerivAt (fun t : ℝ => t / (1 + t))
      ((1 * (1 + x.1 0) - x.1 0 * 1) / (1 + x.1 0) ^ 2)
      (Manifold.halfLineCoord (halfPlaneSplit x).1) :=
    (hasDerivAt_id _).div ((hasDerivAt_id _).const_add 1) hpos.ne'
  have hd : 0 < (1 * (1 + x.1 0) - x.1 0 * 1) / (1 + x.1 0) ^ 2 := by
    have : (1 * (1 + x.1 0) - x.1 0 * 1) = 1 := by ring
    rw [this]
    exact div_pos one_pos (pow_pos hpos 2)
  have h1 : (Manifold.Orientation.ofModel (𝓡∂ 1) Manifold.Orientation.line).PreservesAt
      (Manifold.Orientation.icc 0 1) f (halfPlaneSplit x).1 :=
    Manifold.Orientation.preservesAt_icc_of_hasDerivAt_pos hf hφ hd
  have hfd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) f (halfPlaneSplit x).1 :=
    Manifold.mdifferentiableAt_halfLine_icc hf hφ
  have hg : HasDerivAt (fun y : ℝ => b - a * y) (-a) (halfPlaneSplit x).2 := by
    simpa using ((hasDerivAt_id ((halfPlaneSplit x).2 : ℝ)).const_mul a).const_sub b
  have h2a : Manifold3.realLine.PreservesAt (-Manifold3.realLine) (fun y : ℝ => b - a * y)
      (halfPlaneSplit x).2 :=
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hg (by linarith) _
  have h2b : (-Manifold3.realLine).PreservesAt (-Surface.circleOrientation) Circle.exp
      (b - a * (halfPlaneSplit x).2) :=
    (Surface.preserves_circleExp _).neg_neg
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => b - a * y) (halfPlaneSplit x).2 :=
    hg.differentiableAt.mdifferentiableAt
  have hed : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (b - a * (halfPlaneSplit x).2) :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero _
  have h2 : Manifold3.realLine.PreservesAt (-Surface.circleOrientation)
      (Circle.exp ∘ fun y : ℝ => b - a * y) (halfPlaneSplit x).2 :=
    Manifold.Orientation.PreservesAt.comp (f := fun y : ℝ => b - a * y) (g := Circle.exp) h2b h2a
      hed hgd
  have h2d : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ fun y : ℝ => b - a * y)
      (halfPlaneSplit x).2 :=
    MDifferentiableAt.comp (f := fun y : ℝ => b - a * y) (g := Circle.exp) _ hed hgd
  have h3 := Manifold.Orientation.PreservesAt.prodMap h1 h2 hfd h2d
  rw [Manifold.Orientation.prod_neg] at h3
  have hodd : Odd (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) *
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) := by
    rw [finrank_euclideanSpace_fin]
    decide
  have h4 : (-((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation)).PreservesAt
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) Prod.swap
      (Prod.map f (Circle.exp ∘ fun y : ℝ => b - a * y) (halfPlaneSplit x)) :=
    (Manifold.Orientation.reverses_prod_swap_of_odd _ _ hodd _).of_neg_right
  have hswd : MDifferentiable ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡∂ 1))
      (Prod.swap : Icc (0 : ℝ) 1 × Circle → Circle × Icc (0 : ℝ) 1) :=
    (contMDiff_snd.prodMk contMDiff_fst : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡∂ 1)) 1
      (Prod.swap : Icc (0 : ℝ) 1 × Circle → Circle × Icc (0 : ℝ) 1)).mdifferentiable one_ne_zero
  have hsd : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) halfPlaneSplit x :=
    (hasMFDerivAt_halfPlaneSplit x).mdifferentiableAt
  have h34 := Manifold.Orientation.PreservesAt.comp (f := halfPlaneSplit)
    (g := Prod.map f (Circle.exp ∘ fun y : ℝ => b - a * y)) h3 (preserves_halfPlaneSplit x)
    (hfd.prodMap h2d) hsd
  exact Manifold.Orientation.PreservesAt.comp
    (f := Prod.map f (Circle.exp ∘ fun y : ℝ => b - a * y) ∘ halfPlaneSplit) (g := Prod.swap)
    h4 h34 (hswd _) ((hfd.prodMap h2d).comp x hsd)

/-- The chart of the annulus at its boundary circle `circle × {0}`:
`(x₀, x₁) ↦ (exp (i (b - a x₁)), x₀ / (1 + x₀))`. -/
def annulusChart (a b : ℝ) (x : EuclideanHalfSpace 2) : Annulus :=
  Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _ (annulusChartCore a b x)

/-- The chart sends the boundary point `(0, u)` of the half-plane to the point of the boundary
circle at the angle `b - a u`. -/
theorem annulusChart_bpt (a b u : ℝ) : annulusChart a b (bpt u) = annulusPt (b - a * u) := by
  have h0 : (bpt u).1 0 = 0 := bpt_val_zero u
  have h1 : (bpt u).1 1 = u := bpt_val_one u
  unfold annulusChart annulusPt annulusChartCore
  rw [h0, h1, zero_div, projIcc_left]
  rfl

/-- For `0 < a ≤ 1` the map `(x₀, x₁) ↦ (exp (i (b - a x₁)), x₀ / (1 + x₀))` is an
orientation-preserving chart of the annulus at its boundary circle `circle × {0}`. -/
theorem isOrientedHalfDisc_annulusChart {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (b : ℝ) :
    IsOrientedHalfDisc annulusOrientation (annulusChart a b) := by
  have hpos : ∀ x : EuclideanHalfSpace 2, 0 < 1 + x.1 0 := fun x => by
    have := x.2
    linarith
  refine ⟨?_, ?_, ?_, fun x => ?_⟩
  · exact (Manifold.EuclideanProdOverHalfSpace.diffeomorph annulusCoords annulusCoords_inr
      (Circle × Icc (0 : ℝ) 1) ∞).contMDiff.comp (contMDiff_annulusChartCore a b)
  · exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((contMDiff_annulusChartCore a b).mdifferentiable (by simp))).2
      (preserves_annulusChartCore ha b)
  · intro x hx y hy h
    have hc : annulusChartCore a b x = annulusChartCore a b y :=
      (Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _).injective h
    have h0 : x.1 0 / (1 + x.1 0) = y.1 0 / (1 + y.1 0) := by
      rw [← annulusChartCore_snd_coe a b x, ← annulusChartCore_snd_coe a b y, hc]
    have h0' : x.1 0 = y.1 0 := by
      rw [div_eq_div_iff (hpos x).ne' (hpos y).ne'] at h0
      linarith
    have hx1 := abs_le.1 (hx 1)
    have hy1 := abs_le.1 (hy 1)
    have h1 : b - a * x.1 1 = b - a * y.1 1 := by
      refine eq_of_circleExp_eq (congrArg Prod.fst hc) (abs_le.2 ⟨?_, ?_⟩)
      · nlinarith [hx1.1, hx1.2, hy1.1, hy1.2]
      · nlinarith [hx1.1, hx1.2, hy1.1, hy1.2]
    have h1' : x.1 1 = y.1 1 := mul_left_cancel₀ ha.ne' (sub_right_injective h1)
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0'
    · exact h1'
  · rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
      ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    have hiff : annulusChart a b x ∈ Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _ ''
        (univ : Set Circle).prod ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ↔
          (annulusChartCore a b x).2 = ⊥ ∨ (annulusChartCore a b x).2 = ⊤ := by
      constructor
      · rintro ⟨p, hp, e⟩
        have := (Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _).injective e
        rw [← this]
        exact hp.2
      · intro h
        exact ⟨annulusChartCore a b x, ⟨mem_univ _, h⟩, rfl⟩
    rw [hiff]
    constructor
    · rintro (h | h)
      · have h2 := congrArg Subtype.val h
        rw [annulusChartCore_snd_coe] at h2
        rcases div_eq_zero_iff.1 h2 with h3 | h3
        · exact h3
        · exact absurd h3 (hpos x).ne'
      · have h2 := congrArg Subtype.val h
        rw [annulusChartCore_snd_coe] at h2
        have h3 : x.1 0 / (1 + x.1 0) = 1 := h2
        rw [div_eq_one_iff_eq (hpos x).ne'] at h3
        linarith
    · intro h
      left
      apply Subtype.ext
      rw [annulusChartCore_snd_coe, h]
      simp

/-! ### Arcs of the boundary circle -/

/-- The arc of the boundary circle `circle × {0}` of the annulus with the angles between `t₀`
and `t₁`. -/
def annulusEdge (t₀ t₁ : ℝ) : Set Annulus :=
  annulusPt '' Icc t₀ t₁

/-- The arcs of the boundary circle lie in the boundary of the annulus. -/
theorem annulusEdge_subset_boundary (t₀ t₁ : ℝ) :
    annulusEdge t₀ t₁ ⊆ (𝓡∂ 2).boundary Annulus := by
  rintro _ ⟨t, -, rfl⟩
  exact annulusPt_mem_boundary t

/-- The arcs of the boundary circle are closed. -/
theorem isClosed_annulusEdge (t₀ t₁ : ℝ) : IsClosed (annulusEdge t₀ t₁) :=
  (isCompact_Icc.image continuous_annulusPt).isClosed

/-- Two arcs of the boundary circle whose intervals of angles are disjoint and lie in `[0, 6]`
are disjoint. -/
theorem disjoint_annulusEdge {t₀ t₁ t₂ t₃ : ℝ} (h0 : 0 ≤ t₀) (h : t₁ < t₂) (h3 : t₃ ≤ 6) :
    Disjoint (annulusEdge t₀ t₁) (annulusEdge t₂ t₃) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', e⟩
  have h2 := injOn_annulusPt (show u' ∈ Icc (0 : ℝ) 6 from
      ⟨by linarith [hu.1, hu.2, hu'.1], by linarith [hu'.2]⟩)
    (show u ∈ Icc (0 : ℝ) 6 from ⟨by linarith [hu.1], by linarith [hu.2, hu'.1, hu'.2]⟩) e
  linarith [hu.2, hu'.1]

/-- The parametrisation of the arc `annulusEdge t₀ t₁` by the closed unit interval, affine in
the angle: it runs from `annulusPt t₀` to `annulusPt t₁`. -/
def annulusEdgeParam (t₀ t₁ : ℝ) (t : unitInterval) : Annulus :=
  annulusPt (t₀ + t * (t₁ - t₀))

/-- The parametrisation `annulusEdgeParam t₀ t₁` is onto the arc `annulusEdge t₀ t₁`. -/
theorem range_annulusEdgeParam {t₀ t₁ : ℝ} (h : t₀ < t₁) :
    range (annulusEdgeParam t₀ t₁) = annulusEdge t₀ t₁ := by
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.2 h.ne'
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    have h0 := t.2.1
    have h1 := t.2.2
    exact ⟨_, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨(u - t₀) / (t₁ - t₀), div_nonneg (by linarith [hu.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hu.2])⟩, ?_⟩
    change annulusPt (t₀ + (u - t₀) / (t₁ - t₀) * (t₁ - t₀)) = annulusPt u
    rw [div_mul_cancel₀ _ hne, add_sub_cancel]

/-- For `t₀ < t₁ ≤ t₀ + 1` the parametrisation `annulusEdgeParam t₀ t₁`, by increasing angle, is
the restriction `t ↦ ψ (0, -t)` of an orientation-preserving chart `ψ` of the annulus at its
boundary. -/
theorem exists_isOrientedHalfDisc_annulusEdgeParam {t₀ t₁ : ℝ} (h : t₀ < t₁)
    (h1 : t₁ ≤ t₀ + 1) :
    ∃ ψ : EuclideanHalfSpace 2 → Annulus, IsOrientedHalfDisc annulusOrientation ψ ∧
      ∀ t : unitInterval, annulusEdgeParam t₀ t₁ t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩ := by
  refine ⟨annulusChart (t₁ - t₀) t₀,
    isOrientedHalfDisc_annulusChart (sub_pos.2 h) (by linarith) t₀, fun t => ?_⟩
  change annulusPt (t₀ + t * (t₁ - t₀)) = annulusChart (t₁ - t₀) t₀ (bpt (-(t : ℝ)))
  rw [annulusChart_bpt]
  congr 1
  ring

/-- The `k`-th of a sequence of pairwise disjoint arcs of the boundary circle: the arc with the
angles between `1 / (2 k + 2)` and `1 / (2 k + 1)`. -/
def annulusEdgeSeq (k : ℕ) : Set Annulus :=
  annulusEdge (1 / (2 * k + 2)) (1 / (2 * k + 1))

/-- The end angles of the arcs `annulusEdgeSeq k` are increasing and lie in `(0, 1]`. -/
theorem annulusEdgeSeq_lt (k : ℕ) :
    (0 : ℝ) < 1 / (2 * k + 2) ∧ (1 : ℝ) / (2 * k + 2) < 1 / (2 * k + 1) ∧
      (1 : ℝ) / (2 * k + 1) ≤ 1 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) (by linarith), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The arcs `annulusEdgeSeq k` are pairwise disjoint. -/
theorem disjoint_annulusEdgeSeq {k l : ℕ} (h : k ≠ l) :
    Disjoint (annulusEdgeSeq k) (annulusEdgeSeq l) := by
  have key : ∀ {k l : ℕ}, k < l → Disjoint (annulusEdgeSeq l) (annulusEdgeSeq k) := by
    intro k l hkl
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hl : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    refine disjoint_annulusEdge (by positivity)
      (one_div_lt_one_div_of_lt (by positivity) (by linarith)) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  rcases lt_or_gt_of_ne h with h | h
  · exact (key h).symm
  · exact key h

/-- The arcs `annulusEdgeSeq k` are different for different `k`. -/
theorem injective_annulusEdgeSeq : Function.Injective annulusEdgeSeq := by
  intro k l h
  by_contra hkl
  have hd := disjoint_annulusEdgeSeq hkl
  rw [h, disjoint_self] at hd
  have hm : annulusPt (1 / (2 * l + 1)) ∈ annulusEdgeSeq l :=
    ⟨_, ⟨(annulusEdgeSeq_lt l).2.1.le, le_rfl⟩, rfl⟩
  rw [hd] at hm
  exact hm

end Surface.CutExamples
