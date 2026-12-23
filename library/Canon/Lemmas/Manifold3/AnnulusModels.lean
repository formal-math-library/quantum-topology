/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.CircleLoop
import Mathlib.Analysis.Convex.Contractible

/-!
# Three annuli and a torus

Model surfaces in model 3-manifolds, for testing notions of incompressible surface that are
stated for maps between charted spaces:

* the vertical annulus `(u, r) ↦ ((u, 1), r)` of the thickened torus `(S¹ × S¹) × [0, 1]`;
* its open part, the same map on `S¹ × (0, 1)`, which is not closed;
* the annulus `(u, r) ↦ (u, r)` of the slab `ℂ × [0, 1]`, which is compressible;
* the level torus `x ↦ (x, 1/2)` of the thickened torus.

For each of them the file gives the facts that such notions ask for: the spaces are manifolds
with the expected boundary for every atlas, the maps have bicollars, and the induced maps of
fundamental groups are injective or not.

## Main results

* `nonempty_chartedSpace_annulus`, `nonempty_chartedSpace_openAnnulus`,
  `nonempty_chartedSpace_torus`, `nonempty_chartedSpace_thickenedTorus`,
  `nonempty_chartedSpace_slab`: atlases exist.
* `boundary_annulus`, `boundary_openAnnulus`, `boundary_torus`, `boundary_thickenedTorus`,
  `boundary_slab`: the boundaries, for every atlas.
* `isEmbedding_torusCollar`, `isEmbedding_openTorusCollar`, `isEmbedding_slabCollar`,
  `isEmbedding_levelTorusCollar`: the bicollars.
* `injective_map_verticalAnnulus`, `injective_map_openAnnulus`, `injective_map_levelTorus`: the
  vertical annulus, its open part and the level torus are injective on fundamental groups.
* `not_isClosed_range_openAnnulus`: the open annulus is not closed in the thickened torus.
* `not_subsingleton_fundamentalGroup_annulus`, `simplyConnectedSpace_slab`: the annulus has a
  non-trivial fundamental group at every base point, and the slab is simply connected.
-/

open Set Topology unitInterval
open scoped Manifold

namespace FundamentalGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f` out of a product `X × Y` with `Y` simply connected is injective on fundamental
groups as soon as some map `g` turns it into the first projection: `g ∘ f = fst`. -/
theorem injective_map_of_comp_eq_fst [SimplyConnectedSpace Y] (f : C(X × Y, Z)) (g : C(Z, X))
    (h : g.comp f = ContinuousMap.fst) (p : X × Y) : Function.Injective (map f p) := by
  obtain ⟨x, y⟩ := p
  intro a b hab
  have key : ∀ k : C(X × Y, X), k = g.comp f → map k (x, y) a = map k (x, y) b := by
    rintro k rfl
    rw [map_comp_apply, map_comp_apply, hab]
  apply (fstMulEquiv x y).injective
  rw [fstMulEquiv_apply, fstMulEquiv_apply]
  exact key _ h.symm

end FundamentalGroup

namespace Manifold3.AnnulusModels

/-! ### The spaces -/

/-- The annulus `S¹ × [0, 1]` admits an atlas of charts in the half-plane. -/
theorem nonempty_chartedSpace_annulus :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) (Circle × unitInterval)) :=
  (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    (TopManifold.isTopologicalManifold_circle.prod_one
      TopManifold.isTopologicalManifold_unitInterval)).2.2

/-- The boundary of the annulus `S¹ × [0, 1]`, for every atlas, consists of its two boundary
circles. -/
theorem boundary_annulus [ChartedSpace (EuclideanHalfSpace 2) (Circle × unitInterval)] :
    (𝓡∂ 2).boundary (Circle × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} := by
  rw [← TopManifold.boundary_eq_modelBoundary, TopManifold.boundary_circle_prod_unitInterval]

/-- The thickened torus `(S¹ × S¹) × [0, 1]` admits an atlas of charts in the half-space. -/
theorem nonempty_chartedSpace_thickenedTorus :
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) ((Circle × Circle) × unitInterval)) :=
  (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    (TopManifold.isTopologicalManifold_torus.prod_one
      TopManifold.isTopologicalManifold_unitInterval)).2.2

/-- The boundary of the thickened torus, for every atlas, consists of its two ends. -/
theorem boundary_thickenedTorus
    [ChartedSpace (EuclideanHalfSpace 3) ((Circle × Circle) × unitInterval)] :
    (𝓡∂ 3).boundary ((Circle × Circle) × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} := by
  rw [← TopManifold.boundary_eq_modelBoundary, TopManifold.boundary_torus_prod_unitInterval]

/-- The torus `S¹ × S¹` admits an atlas of charts in the half-plane. -/
theorem nonempty_chartedSpace_torus :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) (Circle × Circle)) :=
  (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    TopManifold.isTopologicalManifold_torus).2.2

/-- The torus `S¹ × S¹` has empty boundary, for every atlas. -/
theorem boundary_torus [ChartedSpace (EuclideanHalfSpace 2) (Circle × Circle)] :
    (𝓡∂ 2).boundary (Circle × Circle) = ∅ := by
  rw [← TopManifold.boundary_eq_modelBoundary]
  exact TopManifold.boundary_eq_empty_of_forall_exists_chart
    TopManifold.exists_chart_circle_prod_circle

/-- Every point of the open interval `(0, 1)` has a chart into the real line. -/
theorem exists_chart_Ioo (r : Ioo (0 : ℝ) 1) :
    ∃ φ : OpenPartialHomeomorph (Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 1)), r ∈ φ.source := by
  have e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have h : IsOpenEmbedding fun s : Ioo (0 : ℝ) 1 => e.symm s :=
    e.symm.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨r⟩
  exact ⟨h.toOpenPartialHomeomorph _, by simp⟩

/-- Every point of the open annulus `S¹ × (0, 1)` has a chart into the plane. -/
theorem exists_chart_openAnnulus (p : Circle × Ioo (0 : ℝ) 1) :
    ∃ φ : OpenPartialHomeomorph (Circle × Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)),
      p ∈ φ.source :=
  TopManifold.exists_chart_prod (k := 1) (m := 1) (TopManifold.exists_chart_circle p.1)
    (exists_chart_Ioo p.2)

/-- The open annulus `S¹ × (0, 1)` admits an atlas of charts in the half-plane. -/
theorem nonempty_chartedSpace_openAnnulus :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) (Circle × Ioo (0 : ℝ) 1)) :=
  (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    (TopManifold.isTopologicalManifold_circle.prod (k := 1) (m := 1) exists_chart_Ioo)).2.2

/-- The open annulus `S¹ × (0, 1)` has empty boundary, for every atlas. -/
theorem boundary_openAnnulus [ChartedSpace (EuclideanHalfSpace 2) (Circle × Ioo (0 : ℝ) 1)] :
    (𝓡∂ 2).boundary (Circle × Ioo (0 : ℝ) 1) = ∅ := by
  rw [← TopManifold.boundary_eq_modelBoundary]
  exact TopManifold.boundary_eq_empty_of_forall_exists_chart exists_chart_openAnnulus

/-- Every point of the complex plane has a chart into `ℝ²`. -/
theorem exists_chart_complex (z : ℂ) :
    ∃ φ : OpenPartialHomeomorph ℂ (EuclideanSpace ℝ (Fin 2)), z ∈ φ.source :=
  ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, mem_univ z⟩

/-- The slab `ℂ × [0, 1]` admits an atlas of charts in the half-space. -/
theorem nonempty_chartedSpace_slab :
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) (ℂ × unitInterval)) :=
  (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    ((TopManifold.isTopologicalManifold_euclideanSpace.of_homeomorph
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm).prod_one
        TopManifold.isTopologicalManifold_unitInterval)).2.2

/-- The boundary of the slab `ℂ × [0, 1]`, for every atlas, consists of its two faces. -/
theorem boundary_slab [ChartedSpace (EuclideanHalfSpace 3) (ℂ × unitInterval)] :
    (𝓡∂ 3).boundary (ℂ × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} := by
  rw [← TopManifold.boundary_eq_modelBoundary]
  ext ⟨z, t⟩
  have h := TopManifold.mem_boundary_prod_iff' (k := 1) (m := 2) (x := z) (y := t)
    (exists_chart_complex z) ⟨chartAt (EuclideanHalfSpace 1) t, mem_chart_source _ t⟩
  change (z, t) ∈ TopManifold.boundary 3 (ℂ × unitInterval) ↔ _ at h
  rw [h, TopManifold.boundary_unitInterval]
  rfl

/-! ### The bicollars -/

/-- The exponential map of the circle is injective on `[-1, 1]`. -/
theorem circleExp_injOn : InjOn Circle.exp (Icc (-1 : ℝ) 1) := by
  intro s hs s' hs' h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := Real.pi_gt_three
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hs.1, hs.2, hs'.1, hs'.2]
    · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hs.1, hs.2, hs'.1, hs'.2]
  simpa [hm0] using hm

/-- The band `(u, s) ↦ (u, exp s)` of the torus around the circle `S¹ × {1}` is embedded. -/
theorem isEmbedding_torusBand :
    IsEmbedding fun q : Circle × Icc (-1 : ℝ) 1 => (q.1, Circle.exp q.2) := by
  refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
  rintro ⟨u, s⟩ ⟨u', s'⟩ h
  have h1 : u = u' := congrArg Prod.fst h
  have h2 : Circle.exp s = Circle.exp s' := congrArg Prod.snd h
  exact Prod.ext h1 (Subtype.ext (circleExp_injOn s.2 s'.2 h2))

/-- A band `J : X × [-1, 1] → B` and an embedding `ι : T' → T` give the bicollar
`((x, r), s) ↦ (J (x, s), ι r)` of the surface `X × T'` in `B × T`. -/
theorem isEmbedding_prodCollar {X B T' T : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace T'] [TopologicalSpace T] {J : X × Icc (-1 : ℝ) 1 → B} (hJ : IsEmbedding J)
    {ι : T' → T} (hι : IsEmbedding ι) :
    IsEmbedding fun q : (X × T') × Icc (-1 : ℝ) 1 => (J (q.1.1, q.2), ι q.1.2) :=
  (hJ.prodMap hι).comp
    (((Homeomorph.prodAssoc X T' (Icc (-1 : ℝ) 1)).trans
      ((Homeomorph.refl X).prodCongr (Homeomorph.prodComm T' (Icc (-1 : ℝ) 1)))).trans
      (Homeomorph.prodAssoc X (Icc (-1 : ℝ) 1) T').symm).isEmbedding

/-- The bicollar `((u, r), s) ↦ ((u, exp s), r)` of the vertical annulus of the thickened
torus is an embedding. -/
theorem isEmbedding_torusCollar :
    IsEmbedding fun q : (Circle × unitInterval) × Icc (-1 : ℝ) 1 =>
      (((q.1.1, Circle.exp q.2), q.1.2) : (Circle × Circle) × unitInterval) :=
  isEmbedding_prodCollar isEmbedding_torusBand IsEmbedding.id

/-- The bicollar `((u, r), s) ↦ ((u, exp s), r)` of the open vertical annulus of the thickened
torus is an embedding. -/
theorem isEmbedding_openTorusCollar :
    IsEmbedding fun q : (Circle × Ioo (0 : ℝ) 1) × Icc (-1 : ℝ) 1 =>
      (((q.1.1, Circle.exp q.2), ⟨q.1.2, Ioo_subset_Icc_self q.1.2.2⟩) :
        (Circle × Circle) × unitInterval) :=
  isEmbedding_prodCollar isEmbedding_torusBand (.inclusion Ioo_subset_Icc_self)

/-- The band `(u, s) ↦ (1 + s / 2) u` of the plane around the unit circle is embedded. -/
theorem isEmbedding_planeBand :
    IsEmbedding fun q : Circle × Icc (-1 : ℝ) 1 => ((1 + (q.2 : ℝ) / 2 : ℝ) : ℂ) * (q.1 : ℂ) := by
  refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
  rintro ⟨u, s⟩ ⟨u', s'⟩ h
  have hs := s.2.1
  have hs' := s'.2.1
  have hpos : (0 : ℝ) < 1 + (s : ℝ) / 2 := by linarith
  have hpos' : (0 : ℝ) < 1 + (s' : ℝ) / 2 := by linarith
  have hnorm := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    Real.norm_of_nonneg hpos'.le, Circle.norm_coe, mul_one] at hnorm
  have hss : (s : ℝ) = s' := by linarith
  have hu : (u : ℂ) = u' := by
    have h0 : ((1 + (s : ℝ) / 2 : ℝ) : ℂ) * (u : ℂ) = ((1 + (s' : ℝ) / 2 : ℝ) : ℂ) * (u' : ℂ) := h
    have h' : ((1 + (s : ℝ) / 2 : ℝ) : ℂ) * (u : ℂ) = ((1 + (s : ℝ) / 2 : ℝ) : ℂ) * (u' : ℂ) := by
      rw [h0, hss]
    exact mul_left_cancel₀ (by exact_mod_cast hpos.ne') h'
  exact Prod.ext (Circle.ext hu) (Subtype.ext hss)

/-- The bicollar `((u, r), s) ↦ ((1 + s / 2) u, r)` of the unit annulus of the slab
`ℂ × [0, 1]` is an embedding. -/
theorem isEmbedding_slabCollar :
    IsEmbedding fun q : (Circle × unitInterval) × Icc (-1 : ℝ) 1 =>
      ((((1 + (q.2 : ℝ) / 2 : ℝ) : ℂ) * (q.1.1 : ℂ), q.1.2) : ℂ × unitInterval) :=
  isEmbedding_prodCollar isEmbedding_planeBand IsEmbedding.id

/-- The bicollar `(x, s) ↦ (x, 1/2 + s/4)` of the level torus of the thickened torus is an
embedding. -/
theorem isEmbedding_levelTorusCollar :
    IsEmbedding fun q : (Circle × Circle) × Icc (-1 : ℝ) 1 =>
      ((q.1, ⟨1 / 2 + (q.2 : ℝ) / 4, by
        constructor <;> linarith [q.2.2.1, q.2.2.2]⟩) : (Circle × Circle) × unitInterval) := by
  refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
  rintro ⟨x, s⟩ ⟨x', s'⟩ h
  have h1 : x = x' := congrArg Prod.fst h
  have h2 : (1 / 2 + (s : ℝ) / 4 : ℝ) = 1 / 2 + (s' : ℝ) / 4 :=
    congrArg (fun m : (Circle × Circle) × unitInterval => (m.2 : ℝ)) h
  exact Prod.ext h1 (Subtype.ext (by linarith))

/-! ### Fundamental groups -/

/-- A level torus of the thickened torus is injective on fundamental groups: the projection
`(x, t) ↦ x` retracts the thickened torus onto it. -/
theorem injective_map_levelTorus (f : C(Circle × Circle, (Circle × Circle) × unitInterval))
    (hf : ∀ x, (f x).1 = x) (x : Circle × Circle) :
    Function.Injective (FundamentalGroup.map f x) :=
  FundamentalGroup.map_injective_of_comp_eq_id f ⟨fun m => m.1, by fun_prop⟩
    (by ext p <;> simp [hf]) x

/-- The vertical annulus of the thickened torus is injective on fundamental groups: the
projection `((u, v), t) ↦ (u, t)` retracts the thickened torus onto it. -/
theorem injective_map_verticalAnnulus
    (f : C(Circle × unitInterval, (Circle × Circle) × unitInterval))
    (hf : ∀ p, f p = ((p.1, 1), p.2)) (x : Circle × unitInterval) :
    Function.Injective (FundamentalGroup.map f x) :=
  FundamentalGroup.map_injective_of_comp_eq_id f ⟨fun m => (m.1.1, m.2), by fun_prop⟩
    (by ext p <;> simp [hf]) x

/-- The open interval `(0, 1)` is simply connected. -/
theorem simplyConnectedSpace_Ioo : SimplyConnectedSpace (Ioo (0 : ℝ) 1) :=
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo 0 1).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩
  inferInstance

/-- The open vertical annulus of the thickened torus is injective on fundamental groups: the
projection `((u, v), t) ↦ u` restricts on it to the projection of `S¹ × (0, 1)` to the circle. -/
theorem injective_map_openAnnulus
    (f : C(Circle × Ioo (0 : ℝ) 1, (Circle × Circle) × unitInterval))
    (hf : ∀ p, (f p).1.1 = p.1) (x : Circle × Ioo (0 : ℝ) 1) :
    Function.Injective (FundamentalGroup.map f x) :=
  have := simplyConnectedSpace_Ioo
  FundamentalGroup.injective_map_of_comp_eq_fst f ⟨fun m => m.1.1, by fun_prop⟩
    (by ext p; simp [hf]) x

/-- The open vertical annulus is not closed in the thickened torus: it misses the point
`((1, 1), 0)` of its closure. -/
theorem not_isClosed_range_openAnnulus
    (f : Circle × Ioo (0 : ℝ) 1 → (Circle × Circle) × unitInterval)
    (hf : ∀ p, f p = ((p.1, 1), ⟨p.2, Ioo_subset_Icc_self p.2.2⟩)) : ¬ IsClosed (range f) := by
  intro hcl
  have hpre : IsClosed ((fun t : unitInterval => (((1 : Circle), (1 : Circle)), t)) ⁻¹' range f) :=
    hcl.preimage (by fun_prop)
  have hset : (fun t : unitInterval => (((1 : Circle), (1 : Circle)), t)) ⁻¹' range f =
      {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
    ext t
    constructor
    · rintro ⟨p, hp⟩
      rw [hf] at hp
      have h2 : (⟨p.2, Ioo_subset_Icc_self p.2.2⟩ : unitInterval) = t := congrArg Prod.snd hp
      rw [← h2]
      exact p.2.2
    · intro ht
      exact ⟨(1, ⟨t, ht⟩), by rw [hf]⟩
  rw [hset] at hpre
  have hopen : IsOpen {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1} :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  rcases isClopen_iff.1 ⟨hpre, hopen⟩ with h | h
  · have : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈
        {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
      constructor <;> norm_num
    rw [h] at this
    exact this
  · have : (0 : unitInterval) ∈ {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
      rw [h]
      exact mem_univ _
    exact lt_irrefl _ this.1

/-- The annulus `S¹ × [0, 1]` has a non-trivial fundamental group at every base point: the loop
that runs once around the circle factor is not null-homotopic. -/
theorem not_subsingleton_fundamentalGroup_annulus (x : Circle × unitInterval) :
    ¬ Subsingleton (FundamentalGroup (Circle × unitInterval) x) := by
  intro hsub
  obtain ⟨u₀, r₀⟩ := x
  let p : Path ((u₀, r₀) : Circle × unitInterval) (u₀, r₀) :=
    { toFun := fun t => (u₀ * Circle.exp (2 * Real.pi * t), r₀)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (u₀, r₀))) :=
    Subsingleton.elim _ _
  exact Path.not_homotopic_refl_of_circle_exp p ⟨fun y => u₀⁻¹ * y.1, by fun_prop⟩
    (fun t => by simp [p]) (Quotient.exact h)

/-- The slab `ℂ × [0, 1]` is simply connected. -/
theorem simplyConnectedSpace_slab : SimplyConnectedSpace (ℂ × unitInterval) :=
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num, by norm_num⟩
  SimplyConnectedSpace.prod

end Manifold3.AnnulusModels
