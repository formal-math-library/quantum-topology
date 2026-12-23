/-
The second boundary circle of the closed annulus: oriented boundary charts, arcs, and the two
components of the boundary.
-/
import Canon.Lemmas.Skein.AnnulusBoundaryCharts

/-!
# The second boundary circle of the closed annulus

The closed annulus `circle × [0, 1]` has two boundary circles.  The file
`Canon.Lemmas.Skein.AnnulusBoundaryCharts` treats the circle `circle × {0}`; this file treats
the circle `circle × {1}` in the same way, and then both circles together: they are the two
components of the boundary.

## Main definitions and statements

* `Surface.CutExamples.annulusHeight`: the coordinate in `[0, 1]` of a point of the annulus; it
  is continuous and its value at a boundary point is `0` or `1`.
* `Surface.CutExamples.annulusTopPt`: the point of the circle `circle × {1}` at a given angle.
* `Surface.CutExamples.annulusTopChart a b`: the map
  `(x₀, x₁) ↦ (exp (i (b + a x₁)), 1 / (1 + x₀))` from the half-plane to the annulus; for
  `0 < a ≤ 1` it is an orientation-preserving chart of the annulus at its boundary
  (`Surface.CutExamples.isOrientedHalfDisc_annulusTopChart`).
* `Surface.CutExamples.annulusTopEdge t₀ t₁`: the arc of the circle `circle × {1}` with the
  angles between `t₀` and `t₁`, and `Surface.CutExamples.annulusTopEdgeParam t₀ t₁`: its
  parametrisation by the unit interval from the angle `t₁` down to the angle `t₀`, which for
  `t₀ < t₁ ≤ t₀ + 1` is the restriction `t ↦ ψ (0, -t)` of an orientation-preserving chart `ψ`:
  the boundary orientation runs clockwise along this circle.
* `Surface.CutExamples.connectedComponentIn_boundary_annulusPt` and
  `Surface.CutExamples.connectedComponentIn_boundary_annulusTopPt`: the components of the
  boundary of the annulus are its two boundary circles, and
  `Surface.CutExamples.not_isPreconnected_boundary_annulus`: the boundary is not connected.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.CutExamples

open Skein Skein.Bigon Skein.HalfPlaneBoundary

/-! ### The height of a point of the annulus -/

/-- The coordinate in `[0, 1]` of a point of the closed annulus `circle × [0, 1]`. -/
def annulusHeight (p : Annulus) : ℝ :=
  (((Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _).symm p).2 : ℝ)

/-- The height of the point with coordinates `(z, s)` is `s`. -/
theorem annulusHeight_equiv (q : Circle × Set.Icc (0 : ℝ) 1) :
    annulusHeight (Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _ q) = q.2 := by
  unfold annulusHeight
  rw [Equiv.symm_apply_apply]

/-- The height is a continuous function on the annulus. -/
theorem continuous_annulusHeight : Continuous annulusHeight :=
  continuous_subtype_val.comp (continuous_snd.comp
    (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).symm.continuous)

/-- The height of a boundary point of the annulus is `0` or `1`. -/
theorem annulusHeight_eq_of_mem_boundary {z : Annulus} (hz : z ∈ (𝓡∂ 2).boundary Annulus) :
    annulusHeight z = 0 ∨ annulusHeight z = 1 := by
  rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
    ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc] at hz
  obtain ⟨⟨c, s⟩, ⟨-, hs⟩, rfl⟩ := hz
  rw [annulusHeight_equiv]
  rcases hs with hs | hs
  · exact Or.inl (congrArg Subtype.val hs)
  · exact Or.inr (congrArg Subtype.val hs)

/-- The points of the circle `circle × {0}` have height `0`. -/
theorem annulusHeight_annulusPt (t : ℝ) : annulusHeight (annulusPt t) = 0 :=
  annulusHeight_equiv _

/-! ### The circle `circle × {1}` -/

/-- The point at the angle `t` of the boundary circle `circle × {1}` of the closed annulus. -/
def annulusTopPt (t : ℝ) : Annulus :=
  Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _ (Circle.exp t, ⊤)

/-- The points of the circle `circle × {1}` have height `1`. -/
theorem annulusHeight_annulusTopPt (t : ℝ) : annulusHeight (annulusTopPt t) = 1 :=
  annulusHeight_equiv _

/-- The points `annulusTopPt t` are boundary points of the annulus. -/
theorem annulusTopPt_mem_boundary (t : ℝ) : annulusTopPt t ∈ (𝓡∂ 2).boundary Annulus := by
  rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
    ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  exact ⟨(Circle.exp t, (⊤ : Set.Icc (0 : ℝ) 1)), ⟨mem_univ _, Or.inr rfl⟩, rfl⟩

/-- The parametrisation of the circle `circle × {1}` by the angle is continuous. -/
theorem continuous_annulusTopPt : Continuous annulusTopPt :=
  (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).continuous.comp
    (Circle.exp.continuous.prodMk continuous_const)

/-- The parametrisation of the circle `circle × {1}` by the angle is injective on `[0, 6]`, an
interval shorter than `2 π`. -/
theorem injOn_annulusTopPt : InjOn annulusTopPt (Icc 0 6) := by
  intro t ht t' ht' h
  have h1 : Circle.exp t = Circle.exp t' :=
    congrArg Prod.fst ((Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _).injective h)
  exact eq_of_circleExp_eq h1 (abs_le.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩)

/-- The two boundary circles are disjoint: no point of `circle × {1}` is a point of
`circle × {0}`. -/
theorem annulusTopPt_ne_annulusPt (s t : ℝ) : annulusTopPt s ≠ annulusPt t := by
  intro h
  have h1 := congrArg annulusHeight h
  rw [annulusHeight_annulusTopPt, annulusHeight_annulusPt] at h1
  exact one_ne_zero h1

/-- A point of the annulus of height `0` is a point `annulusPt t`. -/
theorem exists_eq_annulusPt {z : Annulus} (hz : annulusHeight z = 0) :
    ∃ t : ℝ, z = annulusPt t := by
  obtain ⟨⟨c, s⟩, rfl⟩ := (Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _).surjective z
  rw [annulusHeight_equiv] at hz
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  have hs : s = ⊥ := Subtype.ext hz
  exact ⟨t, by rw [hs]; rfl⟩

/-- A point of the annulus of height `1` is a point `annulusTopPt t`. -/
theorem exists_eq_annulusTopPt {z : Annulus} (hz : annulusHeight z = 1) :
    ∃ t : ℝ, z = annulusTopPt t := by
  obtain ⟨⟨c, s⟩, rfl⟩ := (Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _).surjective z
  rw [annulusHeight_equiv] at hz
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  have hs : s = ⊤ := Subtype.ext hz
  exact ⟨t, by rw [hs]; rfl⟩

/-! ### Charts at the circle `circle × {1}` -/

/-- The map `(x₀, x₁) ↦ (exp (i (b + a x₁)), 1 / (1 + x₀))` from the closed half-plane to the
product `circle × [0, 1]`. -/
def annulusTopChartCore (a b : ℝ) (x : EuclideanHalfSpace 2) : Circle × Icc (0 : ℝ) 1 :=
  (Circle.exp (b + a * x.1 1), projIcc 0 1 zero_le_one (1 / (1 + x.1 0)))

/-- The second coordinate of the image of a point of the half-plane. -/
theorem annulusTopChartCore_snd_coe (a b : ℝ) (x : EuclideanHalfSpace 2) :
    ((annulusTopChartCore a b x).2 : ℝ) = 1 / (1 + x.1 0) :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (one_div_one_add_mem_Icc x.2))

/-- The map from the half-plane to the product `circle × [0, 1]` is smooth. -/
theorem contMDiff_annulusTopChartCore (a b : ℝ) :
    ContMDiff (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 1)) ∞ (annulusTopChartCore a b) := by
  have hs : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (stripMap (fun t => 1 / (1 + t)) fun y => b + a * y) := by
    refine contMDiff_stripMap ?_ (fun t ht => one_div_one_add_mem_Icc ht) (by fun_prop)
    refine contDiffOn_const.div (contDiffOn_const.add contDiffOn_id) fun t ht => ?_
    have h0 : (0 : ℝ) ≤ t := ht
    have h1 : (0 : ℝ) < 1 + t := by linarith
    exact h1.ne'
  exact ((contMDiff_circleExp.comp contMDiff_snd).comp hs).prodMk (contMDiff_fst.comp hs)

/-- For `a > 0` the map from the half-plane to the product `circle × [0, 1]` preserves
orientation: the direction of decreasing `x₁`, that of the boundary of the half-plane, goes to
the clockwise direction of the circle, and the inward direction of increasing `x₀` to the
direction of decreasing height. -/
theorem preserves_annulusTopChartCore {a : ℝ} (ha : 0 < a) (b : ℝ) :
    halfPlaneOrientation.Preserves
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1))
      (annulusTopChartCore a b) := by
  intro x
  have hpos : 0 < 1 + x.1 0 := by
    have := x.2
    linarith
  set f : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun p =>
    projIcc (0 : ℝ) 1 zero_le_one (1 / (1 + Manifold.halfLineCoord p))
  have hf : ∀ p, (f p : ℝ) = (fun t : ℝ => 1 / (1 + t)) (Manifold.halfLineCoord p) := fun p =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (one_div_one_add_mem_Icc p.2))
  have hφ : HasDerivAt (fun t : ℝ => 1 / (1 + t))
      ((0 * (1 + x.1 0) - 1 * 1) / (1 + x.1 0) ^ 2)
      (Manifold.halfLineCoord (halfPlaneSplit x).1) :=
    (hasDerivAt_const _ _).div ((hasDerivAt_id _).const_add 1) hpos.ne'
  have hd : (0 * (1 + x.1 0) - 1 * 1) / (1 + x.1 0) ^ 2 < 0 := by
    have : (0 * (1 + x.1 0) - 1 * 1) = -1 := by ring
    rw [this]
    exact div_neg_of_neg_of_pos (by norm_num) (pow_pos hpos 2)
  have h1 : (Manifold.Orientation.ofModel (𝓡∂ 1) Manifold.Orientation.line).PreservesAt
      (-Manifold.Orientation.icc 0 1) f (halfPlaneSplit x).1 :=
    Manifold.Orientation.preservesAt_neg_icc_of_hasDerivAt_neg hf hφ hd
  have hfd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) f (halfPlaneSplit x).1 :=
    Manifold.mdifferentiableAt_halfLine_icc hf hφ
  have hg : HasDerivAt (fun y : ℝ => b + a * y) a (halfPlaneSplit x).2 := by
    simpa using ((hasDerivAt_id ((halfPlaneSplit x).2 : ℝ)).const_mul a).const_add b
  have h2a : Manifold3.realLine.PreservesAt Manifold3.realLine (fun y : ℝ => b + a * y)
      (halfPlaneSplit x).2 :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hg ha _
  have h2b : Manifold3.realLine.PreservesAt Surface.circleOrientation Circle.exp
      (b + a * (halfPlaneSplit x).2) :=
    Surface.preserves_circleExp _
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => b + a * y) (halfPlaneSplit x).2 :=
    hg.differentiableAt.mdifferentiableAt
  have hed : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (b + a * (halfPlaneSplit x).2) :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero _
  have h2 : Manifold3.realLine.PreservesAt Surface.circleOrientation
      (Circle.exp ∘ fun y : ℝ => b + a * y) (halfPlaneSplit x).2 :=
    Manifold.Orientation.PreservesAt.comp (f := fun y : ℝ => b + a * y) (g := Circle.exp) h2b h2a
      hed hgd
  have h2d : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ fun y : ℝ => b + a * y)
      (halfPlaneSplit x).2 :=
    MDifferentiableAt.comp (f := fun y : ℝ => b + a * y) (g := Circle.exp) _ hed hgd
  have h3 := Manifold.Orientation.PreservesAt.prodMap h1 h2 hfd h2d
  rw [Manifold.Orientation.neg_prod] at h3
  have hodd : Odd (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) *
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) := by
    rw [finrank_euclideanSpace_fin]
    decide
  have h4 : (-((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation)).PreservesAt
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) Prod.swap
      (Prod.map f (Circle.exp ∘ fun y : ℝ => b + a * y) (halfPlaneSplit x)) :=
    (Manifold.Orientation.reverses_prod_swap_of_odd _ _ hodd _).of_neg_right
  have hswd : MDifferentiable ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡∂ 1))
      (Prod.swap : Icc (0 : ℝ) 1 × Circle → Circle × Icc (0 : ℝ) 1) :=
    (contMDiff_snd.prodMk contMDiff_fst : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡∂ 1)) 1
      (Prod.swap : Icc (0 : ℝ) 1 × Circle → Circle × Icc (0 : ℝ) 1)).mdifferentiable one_ne_zero
  have hsd : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) halfPlaneSplit x :=
    (hasMFDerivAt_halfPlaneSplit x).mdifferentiableAt
  have h34 := Manifold.Orientation.PreservesAt.comp (f := halfPlaneSplit)
    (g := Prod.map f (Circle.exp ∘ fun y : ℝ => b + a * y)) h3 (preserves_halfPlaneSplit x)
    (hfd.prodMap h2d) hsd
  exact Manifold.Orientation.PreservesAt.comp
    (f := Prod.map f (Circle.exp ∘ fun y : ℝ => b + a * y) ∘ halfPlaneSplit) (g := Prod.swap)
    h4 h34 (hswd _) ((hfd.prodMap h2d).comp x hsd)

/-- The chart of the annulus at its boundary circle `circle × {1}`:
`(x₀, x₁) ↦ (exp (i (b + a x₁)), 1 / (1 + x₀))`. -/
def annulusTopChart (a b : ℝ) (x : EuclideanHalfSpace 2) : Annulus :=
  Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _ (annulusTopChartCore a b x)

/-- The chart sends the boundary point `(0, u)` of the half-plane to the point of the circle
`circle × {1}` at the angle `b + a u`. -/
theorem annulusTopChart_bpt (a b u : ℝ) :
    annulusTopChart a b (bpt u) = annulusTopPt (b + a * u) := by
  have h0 : (bpt u).1 0 = 0 := bpt_val_zero u
  have h1 : (bpt u).1 1 = u := bpt_val_one u
  unfold annulusTopChart annulusTopPt annulusTopChartCore
  rw [h0, h1, add_zero, div_one, projIcc_right]
  rfl

/-- For `0 < a ≤ 1` the map `(x₀, x₁) ↦ (exp (i (b + a x₁)), 1 / (1 + x₀))` is an
orientation-preserving chart of the annulus at its boundary circle `circle × {1}`. -/
theorem isOrientedHalfDisc_annulusTopChart {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (b : ℝ) :
    IsOrientedHalfDisc annulusOrientation (annulusTopChart a b) := by
  have hpos : ∀ x : EuclideanHalfSpace 2, 0 < 1 + x.1 0 := fun x => by
    have := x.2
    linarith
  refine ⟨?_, ?_, ?_, fun x => ?_⟩
  · exact (Manifold.EuclideanProdOverHalfSpace.diffeomorph annulusCoords annulusCoords_inr
      (Circle × Icc (0 : ℝ) 1) ∞).contMDiff.comp (contMDiff_annulusTopChartCore a b)
  · exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((contMDiff_annulusTopChartCore a b).mdifferentiable (by simp))).2
      (preserves_annulusTopChartCore ha b)
  · intro x hx y hy h
    have hc : annulusTopChartCore a b x = annulusTopChartCore a b y :=
      (Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _).injective h
    have h0 : 1 / (1 + x.1 0) = 1 / (1 + y.1 0) := by
      rw [← annulusTopChartCore_snd_coe a b x, ← annulusTopChartCore_snd_coe a b y, hc]
    have h0' : x.1 0 = y.1 0 := by
      rw [div_eq_div_iff (hpos x).ne' (hpos y).ne'] at h0
      linarith
    have hx1 := abs_le.1 (hx 1)
    have hy1 := abs_le.1 (hy 1)
    have h1 : b + a * x.1 1 = b + a * y.1 1 := by
      refine eq_of_circleExp_eq (congrArg Prod.fst hc) (abs_le.2 ⟨?_, ?_⟩)
      · nlinarith [hx1.1, hx1.2, hy1.1, hy1.2]
      · nlinarith [hx1.1, hx1.2, hy1.1, hy1.2]
    have h1' : x.1 1 = y.1 1 := mul_left_cancel₀ ha.ne' (add_right_injective b h1)
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0'
    · exact h1'
  · constructor
    · intro h
      rcases annulusHeight_eq_of_mem_boundary h with h2 | h2
      · rw [annulusTopChart, annulusHeight_equiv, annulusTopChartCore_snd_coe] at h2
        rcases div_eq_zero_iff.1 h2 with h3 | h3
        · exact absurd h3 one_ne_zero
        · exact absurd h3 (hpos x).ne'
      · rw [annulusTopChart, annulusHeight_equiv, annulusTopChartCore_snd_coe,
          div_eq_one_iff_eq (hpos x).ne'] at h2
        linarith
    · intro h
      have hx : x = bpt (x.1 1) := by
        apply Subtype.ext
        ext i
        fin_cases i
        · exact h.trans (bpt_val_zero _).symm
        · exact (bpt_val_one _).symm
      rw [hx, annulusTopChart_bpt]
      exact annulusTopPt_mem_boundary _

/-! ### Arcs of the circle `circle × {1}` -/

/-- The arc of the boundary circle `circle × {1}` of the annulus with the angles between `t₀`
and `t₁`. -/
def annulusTopEdge (t₀ t₁ : ℝ) : Set Annulus :=
  annulusTopPt '' Icc t₀ t₁

/-- The arcs of the circle `circle × {1}` lie in the boundary of the annulus. -/
theorem annulusTopEdge_subset_boundary (t₀ t₁ : ℝ) :
    annulusTopEdge t₀ t₁ ⊆ (𝓡∂ 2).boundary Annulus := by
  rintro _ ⟨t, -, rfl⟩
  exact annulusTopPt_mem_boundary t

/-- The arcs of the circle `circle × {1}` are closed. -/
theorem isClosed_annulusTopEdge (t₀ t₁ : ℝ) : IsClosed (annulusTopEdge t₀ t₁) :=
  (isCompact_Icc.image continuous_annulusTopPt).isClosed

/-- Two arcs of the circle `circle × {1}` whose intervals of angles are disjoint and lie in
`[0, 6]` are disjoint. -/
theorem disjoint_annulusTopEdge {t₀ t₁ t₂ t₃ : ℝ} (h0 : 0 ≤ t₀) (h : t₁ < t₂) (h3 : t₃ ≤ 6) :
    Disjoint (annulusTopEdge t₀ t₁) (annulusTopEdge t₂ t₃) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', e⟩
  have h2 := injOn_annulusTopPt (show u' ∈ Icc (0 : ℝ) 6 from
      ⟨by linarith [hu.1, hu.2, hu'.1], by linarith [hu'.2]⟩)
    (show u ∈ Icc (0 : ℝ) 6 from ⟨by linarith [hu.1], by linarith [hu.2, hu'.1, hu'.2]⟩) e
  linarith [hu.2, hu'.1]

/-- An arc of the circle `circle × {0}` and an arc of the circle `circle × {1}` are disjoint. -/
theorem disjoint_annulusEdge_annulusTopEdge (t₀ t₁ t₂ t₃ : ℝ) :
    Disjoint (annulusEdge t₀ t₁) (annulusTopEdge t₂ t₃) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, -, rfl⟩ ⟨u', -, e⟩
  exact annulusTopPt_ne_annulusPt u' u e

/-- The parametrisation of the arc `annulusTopEdge t₀ t₁` by the closed unit interval, affine in
the angle: it runs from `annulusTopPt t₁` to `annulusTopPt t₀`, by decreasing angle. -/
def annulusTopEdgeParam (t₀ t₁ : ℝ) (t : unitInterval) : Annulus :=
  annulusTopPt (t₁ - t * (t₁ - t₀))

/-- The parametrisation `annulusTopEdgeParam t₀ t₁` is onto the arc `annulusTopEdge t₀ t₁`. -/
theorem range_annulusTopEdgeParam {t₀ t₁ : ℝ} (h : t₀ < t₁) :
    range (annulusTopEdgeParam t₀ t₁) = annulusTopEdge t₀ t₁ := by
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.2 h.ne'
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    have h0 := t.2.1
    have h1 := t.2.2
    exact ⟨_, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨(t₁ - u) / (t₁ - t₀), div_nonneg (by linarith [hu.2]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hu.1])⟩, ?_⟩
    change annulusTopPt (t₁ - (t₁ - u) / (t₁ - t₀) * (t₁ - t₀)) = annulusTopPt u
    rw [div_mul_cancel₀ _ hne, sub_sub_cancel]

/-- For `t₀ < t₁ ≤ t₀ + 1` the parametrisation `annulusTopEdgeParam t₀ t₁`, by decreasing angle,
is the restriction `t ↦ ψ (0, -t)` of an orientation-preserving chart `ψ` of the annulus at its
boundary: along the circle `circle × {1}` the boundary orientation is clockwise. -/
theorem exists_isOrientedHalfDisc_annulusTopEdgeParam {t₀ t₁ : ℝ} (h : t₀ < t₁)
    (h1 : t₁ ≤ t₀ + 1) :
    ∃ ψ : EuclideanHalfSpace 2 → Annulus, IsOrientedHalfDisc annulusOrientation ψ ∧
      ∀ t : unitInterval, annulusTopEdgeParam t₀ t₁ t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩ := by
  refine ⟨annulusTopChart (t₁ - t₀) t₁,
    isOrientedHalfDisc_annulusTopChart (sub_pos.2 h) (by linarith) t₁, fun t => ?_⟩
  change annulusTopPt (t₁ - t * (t₁ - t₀)) = annulusTopChart (t₁ - t₀) t₁ (bpt (-(t : ℝ)))
  rw [annulusTopChart_bpt]
  congr 1
  ring

/-! ### The two components of the boundary -/

/-- The boundary of the annulus is the union of its two boundary circles. -/
theorem boundary_annulus_eq :
    (𝓡∂ 2).boundary Annulus = range annulusPt ∪ range annulusTopPt := by
  ext z
  constructor
  · intro hz
    rcases annulusHeight_eq_of_mem_boundary hz with h | h
    · obtain ⟨t, rfl⟩ := exists_eq_annulusPt h
      exact Or.inl (mem_range_self t)
    · obtain ⟨t, rfl⟩ := exists_eq_annulusTopPt h
      exact Or.inr (mem_range_self t)
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact annulusPt_mem_boundary t
    · exact annulusTopPt_mem_boundary t

/-- The height is constant on each component of the boundary of the annulus: its values on the
boundary are `0` and `1` only. -/
theorem annulusHeight_eq_of_mem_connectedComponentIn {x z : Annulus}
    (hx : x ∈ (𝓡∂ 2).boundary Annulus)
    (hz : z ∈ connectedComponentIn ((𝓡∂ 2).boundary Annulus) x) :
    annulusHeight z = annulusHeight x := by
  have hC := isPreconnected_connectedComponentIn (F := (𝓡∂ 2).boundary Annulus) (x := x)
  have hxC := mem_connectedComponentIn hx
  have hsub := connectedComponentIn_subset ((𝓡∂ 2).boundary Annulus) x
  have key : ∀ p ∈ connectedComponentIn ((𝓡∂ 2).boundary Annulus) x,
      ∀ q ∈ connectedComponentIn ((𝓡∂ 2).boundary Annulus) x,
        annulusHeight p = 0 → annulusHeight q = 1 → False := by
    intro p hp q hq hp0 hq1
    obtain ⟨w, hw, hw2⟩ := hC.intermediate_value hp hq continuous_annulusHeight.continuousOn
      (show (1 / 2 : ℝ) ∈ Icc (annulusHeight p) (annulusHeight q) from
        ⟨by rw [hp0]; norm_num, by rw [hq1]; norm_num⟩)
    rcases annulusHeight_eq_of_mem_boundary (hsub hw) with h0 | h1
    · rw [h0] at hw2
      norm_num at hw2
    · rw [h1] at hw2
      norm_num at hw2
  rcases annulusHeight_eq_of_mem_boundary (hsub hz) with h | h <;>
    rcases annulusHeight_eq_of_mem_boundary hx with h' | h'
  · rw [h, h']
  · exact (key z hz x hxC h h').elim
  · exact (key x hxC z hz h' h).elim
  · rw [h, h']

/-- The component of a point of the circle `circle × {0}` in the boundary of the annulus is this
circle. -/
theorem connectedComponentIn_boundary_annulusPt (t : ℝ) :
    connectedComponentIn ((𝓡∂ 2).boundary Annulus) (annulusPt t) = range annulusPt := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · have h := annulusHeight_eq_of_mem_connectedComponentIn (annulusPt_mem_boundary t) hz
    rw [annulusHeight_annulusPt] at h
    obtain ⟨u, rfl⟩ := exists_eq_annulusPt h
    exact mem_range_self u
  · exact (isPreconnected_range continuous_annulusPt).subset_connectedComponentIn
      (mem_range_self t) (boundary_annulus_eq ▸ subset_union_left)

/-- The component of a point of the circle `circle × {1}` in the boundary of the annulus is this
circle. -/
theorem connectedComponentIn_boundary_annulusTopPt (t : ℝ) :
    connectedComponentIn ((𝓡∂ 2).boundary Annulus) (annulusTopPt t) = range annulusTopPt := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · have h := annulusHeight_eq_of_mem_connectedComponentIn (annulusTopPt_mem_boundary t) hz
    rw [annulusHeight_annulusTopPt] at h
    obtain ⟨u, rfl⟩ := exists_eq_annulusTopPt h
    exact mem_range_self u
  · exact (isPreconnected_range continuous_annulusTopPt).subset_connectedComponentIn
      (mem_range_self t) (boundary_annulus_eq ▸ subset_union_right)

/-- The boundary of the annulus is not connected: its two boundary circles are different
components. -/
theorem not_isPreconnected_boundary_annulus : ¬ IsPreconnected ((𝓡∂ 2).boundary Annulus) := by
  intro h
  have h1 : annulusTopPt 0 ∈ connectedComponentIn ((𝓡∂ 2).boundary Annulus) (annulusPt 0) := by
    rw [h.connectedComponentIn (annulusPt_mem_boundary 0)]
    exact annulusTopPt_mem_boundary 0
  have h2 := annulusHeight_eq_of_mem_connectedComponentIn (annulusPt_mem_boundary 0) h1
  rw [annulusHeight_annulusTopPt, annulusHeight_annulusPt] at h2
  exact one_ne_zero h2

end Surface.CutExamples
