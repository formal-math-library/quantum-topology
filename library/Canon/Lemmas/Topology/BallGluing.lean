/-
Convex bodies, hemispheres, thick annuli, graph doubles and the gluing of two balls to a sphere.
-/
import Canon.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# Balls, hemispheres, thick annuli and the gluing of two balls

Point-set lemmas, over Mathlib alone, used to recognise the standard pieces of three-manifolds.

* Compact convex sets with nonempty interior of the same dimension are homeomorphic, frontier to
  frontier (`Convex.exists_homeomorph_of_finrank_eq`).
* Homeomorphisms between subsets restrict to corresponding subsets and are carried along
  embeddings (`exists_homeomorph_subset`, `exists_homeomorph_inter`,
  `exists_homeomorph_image_of_isEmbedding`).
* The double of a subset of a metric space as a union of two graphs
  (`exists_homeomorph_graphDouble_upper`, `exists_homeomorph_graphDouble_lower`).
* A closed hemisphere of a unit sphere is a closed ball (`exists_homeomorph_hemisphere`).
* A thickened round annulus is a solid torus (`exists_homeomorph_thickAnnulus_solidTorus`).
* A Hausdorff space which is the union of two closed balls meeting in their boundary spheres is a
  sphere (`exists_homeomorph_sphere_of_ballGluing`).
* The boundary of a product with an interval is the double of the base enlarged by an outer collar
  (`exists_homeomorph_collarDouble`).
-/

section ConvexBody

/-!
## Convex bodies of the same dimension are homeomorphic

A compact convex set with nonempty interior in a finite-dimensional real normed space is
homeomorphic to any other such set in a space of the same dimension, by a homeomorphism that
carries the frontier of one onto the frontier of the other. This is Mathlib's gauge rescaling
`exists_homeomorph_image_eq`, transported along a linear equivalence and restricted to the sets.
-/

open Set

/-- Two compact convex sets with nonempty interior, in finite-dimensional real normed spaces of
the same dimension, are homeomorphic by a homeomorphism that matches their frontiers. -/
theorem Convex.exists_homeomorph_of_finrank_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : Module.finrank ℝ E = Module.finrank ℝ F) {s : Set E} {t : Set F}
    (hs : Convex ℝ s) (hsc : IsCompact s) (hsi : (interior s).Nonempty)
    (ht : Convex ℝ t) (htc : IsCompact t) (hti : (interior t).Nonempty) :
    ∃ e : s ≃ₜ t, ∀ x : s, (x : E) ∈ frontier s ↔ (e x : F) ∈ frontier t := by
  let L : E ≃ₜ F := (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph
  have hLs : Convex ℝ (L '' s) :=
    hs.is_linear_image (ContinuousLinearEquiv.ofFinrankEq h).isLinear
  have hLi : (interior (L '' s)).Nonempty := by
    rw [← L.image_interior]
    exact hsi.image _
  have hLb : Bornology.IsVonNBounded ℝ (L '' s) :=
    NormedSpace.isVonNBounded_of_isBounded _ (hsc.image L.continuous).isBounded
  have htb : Bornology.IsVonNBounded ℝ t :=
    NormedSpace.isVonNBounded_of_isBounded _ htc.isBounded
  obtain ⟨e, -, h2, h3⟩ := exists_homeomorph_image_eq hLs hLi hLb ht hti htb
  rw [(hsc.image L.continuous).isClosed.closure_eq, htc.isClosed.closure_eq] at h2
  let φ : E ≃ₜ F := L.trans e
  have hφs : φ '' s = t := by
    rw [← h2, image_image]
    rfl
  have hφf : φ '' frontier s = frontier t := by
    rw [← h3, ← L.image_frontier, image_image]
    rfl
  refine ⟨(φ.image s).trans (Homeomorph.setCongr hφs), fun x => ?_⟩
  have hx : (((φ.image s).trans (Homeomorph.setCongr hφs)) x : F) = φ x := rfl
  rw [hx, ← hφf, φ.injective.mem_set_image]

end ConvexBody

section SubsetHomeomorph

/-!
## Homeomorphisms between subsets

Bookkeeping for charts of subsets: a homeomorphism between two subsets restricts to corresponding
smaller subsets, a chart of one subset that recognises the trace of another restricts to their
intersection, and a chart can be carried along an embedding of the ambient space.
-/

open Set Topology

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism between two subsets restricts to a homeomorphism between subsets of them that
correspond to each other. -/
theorem exists_homeomorph_subset {S D : Set X} {T D' : Set Y} (hD : D ⊆ S) (hD' : D' ⊆ T)
    (e : S ≃ₜ T) (he : ∀ x : S, (x : X) ∈ D ↔ (e x : Y) ∈ D') :
    ∃ e' : D ≃ₜ D', ∀ x : D, (e' x : Y) = e ⟨x, hD x.2⟩ := by
  have hm : ∀ y : D', (e.symm ⟨y, hD' y.2⟩ : X) ∈ D := fun y => by
    rw [he, e.apply_symm_apply]
    exact y.2
  refine ⟨
    { toFun := fun x => ⟨(e ⟨x, hD x.2⟩ : Y), (he ⟨x, hD x.2⟩).1 x.2⟩
      invFun := fun y => ⟨(e.symm ⟨y, hD' y.2⟩ : X), hm y⟩
      left_inv := fun x => by
        apply Subtype.ext
        simp only [Subtype.coe_eta, e.symm_apply_apply]
      right_inv := fun y => by
        apply Subtype.ext
        simp only [Subtype.coe_eta, e.apply_symm_apply]
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (e.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (e.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _ },
    fun x => rfl⟩

/-- A chart of a subset `H₁` in which the trace of a second subset `H₂` is recognised by a
predicate restricts to a homeomorphism from `H₁ ∩ H₂` onto the set cut out by the predicate. -/
theorem exists_homeomorph_inter {H₁ H₂ : Set X} {T D' : Set Y} (hD' : D' ⊆ T)
    (e : H₁ ≃ₜ T) (he : ∀ x : H₁, (x : X) ∈ H₂ ↔ (e x : Y) ∈ D') :
    ∃ e' : (H₁ ∩ H₂ : Set X) ≃ₜ D', ∀ x : (H₁ ∩ H₂ : Set X), (e' x : Y) = e ⟨x, x.2.1⟩ :=
  exists_homeomorph_subset inter_subset_left hD' e fun x =>
    ⟨fun h => (he x).1 h.2, fun h => ⟨x.2, (he x).2 h⟩⟩

/-- Transport of a chart along an embedding: if `e` identifies the subset `H₁` with a space `S` so
that the trace of `H₂` is recognised by a predicate `p`, then the image of `H₁` under an embedding
`f` is identified with `S` so that the trace of the image of `H₂` is recognised by `p`. -/
theorem exists_homeomorph_image_of_isEmbedding {S : Type*} [TopologicalSpace S] {f : X → Y}
    (hf : IsEmbedding f) {H₁ H₂ : Set X} {p : S → Prop} (e : H₁ ≃ₜ S)
    (he : ∀ x : H₁, (x : X) ∈ H₂ ↔ p (e x)) :
    ∃ e' : f '' H₁ ≃ₜ S, ∀ y : f '' H₁, (y : Y) ∈ f '' H₂ ↔ p (e' y) := by
  have hr : range (f ∘ (Subtype.val : H₁ → X)) = f '' H₁ := by
    rw [range_comp, Subtype.range_val]
  let φ : H₁ ≃ₜ f '' H₁ :=
    ((hf.comp IsEmbedding.subtypeVal).toHomeomorph).trans (Homeomorph.setCongr hr)
  have hφ : ∀ x : H₁, (φ x : Y) = f x := fun x => rfl
  refine ⟨φ.symm.trans e, fun y => ?_⟩
  rw [Homeomorph.trans_apply, ← he]
  have hy : (y : Y) = f (φ.symm y) := by rw [← hφ, φ.apply_symm_apply]
  rw [hy, hf.injective.mem_set_image]

end

end SubsetHomeomorph

section GraphDouble

/-!
## The double of a set as a union of two graphs

For a subset `S` of a metric space `X` whose frontier is nonempty, the set
`{q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)}` is the union of the graphs over `S`
of the distance to the frontier of `S` and of its negative. Each of the two sheets projects
homeomorphically onto `S`, and the two sheets meet exactly over the frontier of `S`. When `S` is a
compact manifold with boundary embedded with codimension zero, this is a model of its double.
-/

open Set Metric

variable {X : Type*} [MetricSpace X] {S : Set X}

/-- The upper sheet of the double of `S`: the graph over `S` of the distance to the frontier of
`S`, inside the union of the graphs of plus and minus that distance, projects homeomorphically
onto `S`; its points on the lower sheet are exactly those over the frontier of `S`. -/
theorem exists_homeomorph_graphDouble_upper (hne : (frontier S).Nonempty) :
    ∃ e : {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | 0 ≤ (q : X × ℝ).2} ≃ₜ S,
      ∀ q : {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | 0 ≤ (q : X × ℝ).2},
        ((q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)}) : X × ℝ).2 ≤ 0 ↔
          (e q : X) ∈ frontier S := by
  refine ⟨
    { toFun := fun q => ⟨(q.1 : X × ℝ).1, q.1.2.1⟩
      invFun := fun p => ⟨⟨((p : X), infDist (p : X) (frontier S)),
        ⟨p.2, abs_of_nonneg infDist_nonneg⟩⟩, infDist_nonneg⟩
      left_inv := fun q => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        have h1 : |(q.1 : X × ℝ).2| = infDist (q.1 : X × ℝ).1 (frontier S) := q.1.2.2
        have h2 : 0 ≤ (q.1 : X × ℝ).2 := q.2
        change infDist (q.1 : X × ℝ).1 (frontier S) = (q.1 : X × ℝ).2
        rw [← h1, abs_of_nonneg h2]
      right_inv := fun p => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_subtype_val.prodMk
          ((continuous_infDist_pt _).comp continuous_subtype_val) }, fun q => ?_⟩
  have h1 : |(q.1 : X × ℝ).2| = infDist (q.1 : X × ℝ).1 (frontier S) := q.1.2.2
  have h2 : 0 ≤ (q.1 : X × ℝ).2 := q.2
  have hm : (q.1 : X × ℝ).1 ∈ frontier S ↔ infDist (q.1 : X × ℝ).1 (frontier S) = 0 := by
    rw [← mem_closure_iff_infDist_zero hne, isClosed_frontier.closure_eq]
  change _ ↔ (q.1 : X × ℝ).1 ∈ frontier S
  rw [hm, ← h1, abs_of_nonneg h2]
  exact ⟨fun h => le_antisymm h h2, fun h => h.le⟩

/-- The lower sheet of the double of `S`: the graph over `S` of minus the distance to the frontier
of `S` projects homeomorphically onto `S`; its points on the upper sheet are exactly those over
the frontier of `S`. -/
theorem exists_homeomorph_graphDouble_lower (hne : (frontier S).Nonempty) :
    ∃ e : {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | (q : X × ℝ).2 ≤ 0} ≃ₜ S,
      ∀ q : {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | (q : X × ℝ).2 ≤ 0},
        0 ≤ ((q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)}) : X × ℝ).2 ↔
          (e q : X) ∈ frontier S := by
  refine ⟨
    { toFun := fun q => ⟨(q.1 : X × ℝ).1, q.1.2.1⟩
      invFun := fun p => ⟨⟨((p : X), -infDist (p : X) (frontier S)),
        ⟨p.2, by rw [abs_neg, abs_of_nonneg infDist_nonneg]⟩⟩, neg_nonpos.2 infDist_nonneg⟩
      left_inv := fun q => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        have h1 : |(q.1 : X × ℝ).2| = infDist (q.1 : X × ℝ).1 (frontier S) := q.1.2.2
        have h2 : (q.1 : X × ℝ).2 ≤ 0 := q.2
        change -infDist (q.1 : X × ℝ).1 (frontier S) = (q.1 : X × ℝ).2
        rw [← h1, abs_of_nonpos h2, neg_neg]
      right_inv := fun p => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_subtype_val.prodMk
          ((continuous_infDist_pt _).comp continuous_subtype_val).neg }, fun q => ?_⟩
  have h1 : |(q.1 : X × ℝ).2| = infDist (q.1 : X × ℝ).1 (frontier S) := q.1.2.2
  have h2 : (q.1 : X × ℝ).2 ≤ 0 := q.2
  have hm : (q.1 : X × ℝ).1 ∈ frontier S ↔ infDist (q.1 : X × ℝ).1 (frontier S) = 0 := by
    rw [← mem_closure_iff_infDist_zero hne, isClosed_frontier.closure_eq]
  change _ ↔ (q.1 : X × ℝ).1 ∈ frontier S
  rw [hm, ← h1, abs_of_nonpos h2, neg_eq_zero]
  exact ⟨fun h => le_antisymm h2 h, fun h => h.ge⟩

/-- The two sheets cover the double. -/
theorem graphDouble_union_eq_univ :
    {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | 0 ≤ (q : X × ℝ).2} ∪
      {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | (q : X × ℝ).2 ≤ 0} = univ :=
  eq_univ_of_forall fun q => le_total 0 (q : X × ℝ).2

end GraphDouble

section Hemisphere

/-!
## Hemispheres

For a unit vector `v` of a real inner product space, the closed hemisphere
`{x | 0 ≤ ⟪x, v⟫}` of the unit sphere projects homeomorphically onto the closed unit ball of the
hyperplane orthogonal to `v`, and the equator `{x | ⟪x, v⟫ = 0}` goes to the unit sphere of that
hyperplane. In finite dimension the hemisphere is therefore homeomorphic to every compact convex
set with nonempty interior in a space of one dimension less, the equator going to its frontier.
-/

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed hemisphere of the unit sphere on the side of a unit vector `v` is homeomorphic to
the closed unit ball of the hyperplane orthogonal to `v`; a point lies on the equator exactly
when its image has norm one. -/
theorem exists_homeomorph_hemisphere (v : E) (hv : ‖v‖ = 1) :
    ∃ e : {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} ≃ₜ closedBall (0 : (ℝ ∙ v)ᗮ) 1,
      ∀ x : {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫},
        ⟪((x : sphere (0 : E) 1) : E), v⟫ = 0 ↔ ‖(e x : (ℝ ∙ v)ᗮ)‖ = 1 := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hmem : ∀ x : E, x - ⟪x, v⟫ • v ∈ (ℝ ∙ v)ᗮ := fun x => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      hvv, mul_one, real_inner_comm, sub_self]
  have hnorm : ∀ x : E, ‖x‖ = 1 → ‖x - ⟪x, v⟫ • v‖ ^ 2 = 1 - ⟪x, v⟫ ^ 2 := fun x hx => by
    rw [norm_sub_sq_real, norm_smul, hv, mul_one, inner_smul_right, hx, Real.norm_eq_abs, sq_abs]
    ring
  have hperp : ∀ y : (ℝ ∙ v)ᗮ, ⟪(y : E), v⟫ = 0 := fun y =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2
  have hsq : ∀ y : (ℝ ∙ v)ᗮ, ∀ c : ℝ, ‖(y : E) + c • v‖ ^ 2 = ‖(y : E)‖ ^ 2 + c ^ 2 :=
    fun y c => by
      rw [norm_add_sq_real, inner_smul_right, hperp y, norm_smul, hv, mul_one, Real.norm_eq_abs,
        sq_abs]
      ring
  have hone : ∀ x : sphere (0 : E) 1, ‖(x : E)‖ = 1 := fun x => mem_sphere_zero_iff_norm.1 x.2
  have hle : ∀ y : closedBall (0 : (ℝ ∙ v)ᗮ) 1, ‖((y : (ℝ ∙ v)ᗮ) : E)‖ ^ 2 ≤ 1 := fun y => by
    have h1 : ‖(y : (ℝ ∙ v)ᗮ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    rw [← Submodule.coe_norm]
    exact pow_le_one₀ (norm_nonneg _) h1
  let f : {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} → closedBall (0 : (ℝ ∙ v)ᗮ) 1 := fun x =>
    ⟨⟨((x : sphere (0 : E) 1) : E) - ⟪((x : sphere (0 : E) 1) : E), v⟫ • v, hmem _⟩, by
      rw [mem_closedBall_zero_iff, Submodule.coe_norm, ← sq_le_one_iff₀ (norm_nonneg _)]
      simp only
      rw [hnorm _ (hone _)]
      nlinarith [sq_nonneg ⟪((x : sphere (0 : E) 1) : E), v⟫]⟩
  let g : closedBall (0 : (ℝ ∙ v)ᗮ) 1 → {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} := fun y =>
    ⟨⟨((y : (ℝ ∙ v)ᗮ) : E) + √(1 - ‖((y : (ℝ ∙ v)ᗮ) : E)‖ ^ 2) • v, by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hsq,
        Real.sq_sqrt (by linarith [hle y])]
      ring⟩, by
      change 0 ≤ ⟪((y : (ℝ ∙ v)ᗮ) : E) + √(1 - ‖((y : (ℝ ∙ v)ᗮ) : E)‖ ^ 2) • v, v⟫
      rw [inner_add_left, hperp, inner_smul_left, hvv]
      simp [Real.sqrt_nonneg]⟩
  have hfg : ∀ y, f (g y) = y := fun y => by
    apply Subtype.ext
    apply Subtype.ext
    simp only [f, g]
    rw [inner_add_left, hperp, inner_smul_left, hvv]
    simp
  have hgf : ∀ x, g (f x) = x := fun x => by
    apply Subtype.ext
    apply Subtype.ext
    simp only [f, g]
    rw [hnorm _ (hone _)]
    have hx : 0 ≤ ⟪((x : sphere (0 : E) 1) : E), v⟫ := x.2
    rw [show (1 : ℝ) - (1 - ⟪((x : sphere (0 : E) 1) : E), v⟫ ^ 2)
      = ⟪((x : sphere (0 : E) 1) : E), v⟫ ^ 2 by ring, Real.sqrt_sq hx]
    abel
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  have hg : Continuous g := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  refine ⟨⟨⟨f, g, hgf, hfg⟩, hf, hg⟩, fun x => ?_⟩
  change _ ↔ ‖((f x : closedBall (0 : (ℝ ∙ v)ᗮ) 1) : (ℝ ∙ v)ᗮ)‖ = 1
  rw [Submodule.coe_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simp only [f]
  rw [hnorm _ (hone _)]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    have h0 : ⟪((x : sphere (0 : E) 1) : E), v⟫ ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).1 h0

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- In finite dimension, the closed hemisphere `{x | 0 ≤ ⟪x, v⟫}` of the unit sphere is
homeomorphic to any compact convex set with nonempty interior in a space of one dimension less;
a point lies on the equator exactly when its image lies on the frontier of the convex set. -/
theorem exists_homeomorph_hemisphere_convexBody
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + 1) (v : E) (hv : ‖v‖ = 1) {t : Set F}
    (ht : Convex ℝ t) (htc : IsCompact t) (hti : (interior t).Nonempty) :
    ∃ e : {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} ≃ₜ t,
      ∀ x : {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫},
        ⟪((x : sphere (0 : E) 1) : E), v⟫ = 0 ↔ (e x : F) ∈ frontier t := by
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_hemisphere v hv
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have hK : Module.finrank ℝ (ℝ ∙ v)ᗮ = Module.finrank ℝ F :=
    haveI : Fact (Module.finrank ℝ E = Module.finrank ℝ F + 1) := ⟨hd⟩
    Submodule.finrank_orthogonal_span_singleton hv0
  obtain ⟨e₂, he₂⟩ := Convex.exists_homeomorph_of_finrank_eq hK
    (convex_closedBall (0 : (ℝ ∙ v)ᗮ) 1) (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩) ht htc hti
  refine ⟨e₁.trans e₂, fun x => ?_⟩
  rw [he₁ x, Homeomorph.trans_apply, ← he₂ (e₁ x), frontier_closedBall _ one_ne_zero,
    mem_sphere_zero_iff_norm]

/-- The opposite closed hemisphere `{x | ⟪x, v⟫ ≤ 0}` is likewise homeomorphic to any compact
convex set with nonempty interior in a space of one dimension less, the equator going to the
frontier. -/
theorem exists_homeomorph_hemisphere_convexBody'
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + 1) (v : E) (hv : ‖v‖ = 1) {t : Set F}
    (ht : Convex ℝ t) (htc : IsCompact t) (hti : (interior t).Nonempty) :
    ∃ e : {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0} ≃ₜ t,
      ∀ x : {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0},
        ⟪((x : sphere (0 : E) 1) : E), v⟫ = 0 ↔ (e x : F) ∈ frontier t := by
  obtain ⟨e, he⟩ := exists_homeomorph_hemisphere_convexBody hd (-v) (by rwa [norm_neg]) ht htc hti
  have hset : {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}
      = {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), -v⟫} := by
    ext x
    simp [inner_neg_right]
  refine ⟨(Homeomorph.setCongr hset).trans e, fun x => ?_⟩
  rw [Homeomorph.trans_apply, ← he]
  change _ ↔ ⟪((x : sphere (0 : E) 1) : E), -v⟫ = 0
  rw [inner_neg_right, neg_eq_zero]

end Hemisphere

section ThickAnnulus

/-!
## Thickened annuli are solid tori

A closed rectangle of the plane is homeomorphic to the closed unit disc, its four sides going to
the unit circle. In polar coordinates a thickened round annulus
`{z | a ≤ ‖z‖ ≤ b} × [0, 1]` is the product of such a rectangle with the circle, so it is
homeomorphic to the solid torus `closedBall (0 : ℂ) 1 × Circle`, its frontier going to the
boundary torus.
-/

open Set Metric

/-- A closed rectangle in the plane is homeomorphic to the closed unit disc of `ℂ`; a point lies
on one of the four sides exactly when its image has norm one. -/
theorem exists_homeomorph_rectangle_closedBall {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ e : (Icc a b ×ˢ Icc c d : Set (ℝ × ℝ)) ≃ₜ closedBall (0 : ℂ) 1,
      ∀ p : (Icc a b ×ˢ Icc c d : Set (ℝ × ℝ)),
        ((p : ℝ × ℝ).1 = a ∨ (p : ℝ × ℝ).1 = b ∨ (p : ℝ × ℝ).2 = c ∨ (p : ℝ × ℝ).2 = d) ↔
          ‖(e p : ℂ)‖ = 1 := by
  have hfr : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq hfr
    ((convex_Icc a b).prod (convex_Icc c d)) (isCompact_Icc.prod isCompact_Icc)
    (by
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      exact (nonempty_Ioo.2 hab).prod (nonempty_Ioo.2 hcd))
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  refine ⟨e, fun p => ?_⟩
  rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall _ one_ne_zero, ← he p, frontier_prod_eq,
    isClosed_Icc.closure_eq, isClosed_Icc.closure_eq, frontier_Icc hab.le, frontier_Icc hcd.le]
  have hp := p.2
  simp only [mem_prod, mem_Icc] at hp
  simp only [mem_union, mem_prod, mem_Icc, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inr ⟨Or.inl h, hp.2⟩
    · exact Or.inr ⟨Or.inr h, hp.2⟩
    · exact Or.inl ⟨hp.1, Or.inl h⟩
    · exact Or.inl ⟨hp.1, Or.inr h⟩
  · rintro (⟨-, h | h⟩ | ⟨h | h, -⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- A thickened annulus `{z | a ≤ ‖z‖ ≤ b} × [0, 1]` is homeomorphic to the solid torus
`closedBall (0 : ℂ) 1 × Circle` (polar coordinates, then the rectangle `[a, b] × [0, 1]` is
flattened onto the unit disc); a point lies on one of the two boundary cylinders or on one of the
two flat faces exactly when the disc coordinate of its image has norm one. -/
theorem exists_homeomorph_thickAnnulus_solidTorus {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ e : ({z : ℂ | ‖z‖ ≤ b ∧ a ≤ ‖z‖} ×ˢ Icc (0 : ℝ) 1 : Set (ℂ × ℝ)) ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      ∀ p : ({z : ℂ | ‖z‖ ≤ b ∧ a ≤ ‖z‖} ×ˢ Icc (0 : ℝ) 1 : Set (ℂ × ℝ)),
        (‖(p : ℂ × ℝ).1‖ = a ∨ ‖(p : ℂ × ℝ).1‖ = b ∨ (p : ℂ × ℝ).2 = 0 ∨ (p : ℂ × ℝ).2 = 1) ↔
          ‖((e p).1 : ℂ)‖ = 1 := by
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_rectangle_closedBall hab (zero_lt_one' ℝ)
  have hne : ∀ p : ({z : ℂ | ‖z‖ ≤ b ∧ a ≤ ‖z‖} ×ˢ Icc (0 : ℝ) 1 : Set (ℂ × ℝ)),
      ‖(p : ℂ × ℝ).1‖ ≠ 0 := fun p => (ha.trans_le p.2.1.2).ne'
  let f : ({z : ℂ | ‖z‖ ≤ b ∧ a ≤ ‖z‖} ×ˢ Icc (0 : ℝ) 1 : Set (ℂ × ℝ)) →
      Circle × (Icc a b ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) := fun p =>
    (⟨(p : ℂ × ℝ).1 / ‖(p : ℂ × ℝ).1‖, by
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
          norm_div, Complex.norm_real, norm_norm, div_self (hne p)]⟩,
      ⟨(‖(p : ℂ × ℝ).1‖, (p : ℂ × ℝ).2), ⟨⟨p.2.1.2, p.2.1.1⟩, p.2.2⟩⟩)
  let g : Circle × (Icc a b ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) →
      ({z : ℂ | ‖z‖ ≤ b ∧ a ≤ ‖z‖} ×ˢ Icc (0 : ℝ) 1 : Set (ℂ × ℝ)) := fun q =>
    ⟨((((q.2 : ℝ × ℝ).1 : ℝ) : ℂ) * (q.1 : ℂ), (q.2 : ℝ × ℝ).2), by
      have hr := q.2.2.1
      have h0 : (0 : ℝ) ≤ (q.2 : ℝ × ℝ).1 := ha.le.trans hr.1
      refine ⟨?_, q.2.2.2⟩
      change ‖(((q.2 : ℝ × ℝ).1 : ℝ) : ℂ) * (q.1 : ℂ)‖ ≤ b ∧
        a ≤ ‖(((q.2 : ℝ × ℝ).1 : ℝ) : ℂ) * (q.1 : ℂ)‖
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg h0]
      exact ⟨hr.2, hr.1⟩⟩
  have hfg : ∀ q, f (g q) = q := fun q => by
    have hr := q.2.2.1
    have h0 : (0 : ℝ) < (q.2 : ℝ × ℝ).1 := ha.trans_le hr.1
    have hn : ‖(((q.2 : ℝ × ℝ).1 : ℝ) : ℂ) * (q.1 : ℂ)‖ = (q.2 : ℝ × ℝ).1 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg h0.le]
    refine Prod.ext (Circle.ext ?_) (Subtype.ext (Prod.ext hn rfl))
    change (((q.2 : ℝ × ℝ).1 : ℝ) : ℂ) * (q.1 : ℂ) /
      ((‖(((q.2 : ℝ × ℝ).1 : ℝ) : ℂ) * (q.1 : ℂ)‖ : ℝ) : ℂ) = (q.1 : ℂ)
    rw [hn, mul_div_assoc, mul_comm, div_mul_cancel₀]
    exact_mod_cast h0.ne'
  have hgf : ∀ p, g (f p) = p := fun p => by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change ((‖(p : ℂ × ℝ).1‖ : ℝ) : ℂ) * ((p : ℂ × ℝ).1 / ((‖(p : ℂ × ℝ).1‖ : ℝ) : ℂ)) =
      (p : ℂ × ℝ).1
    rw [mul_div_cancel₀]
    exact_mod_cast hne p
  have hf : Continuous f := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (continuous_fst.comp continuous_subtype_val).div
        (Complex.continuous_ofReal.comp (continuous_norm.comp
          (continuous_fst.comp continuous_subtype_val)))
        (fun p => by exact_mod_cast hne p)
    · fun_prop
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · exact (Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_subtype_val.comp
        continuous_snd))).mul (continuous_subtype_val.comp continuous_fst)
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  let Φ : ({z : ℂ | ‖z‖ ≤ b ∧ a ≤ ‖z‖} ×ˢ Icc (0 : ℝ) 1 : Set (ℂ × ℝ)) ≃ₜ
      Circle × (Icc a b ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) := ⟨⟨f, g, hgf, hfg⟩, hf, hg⟩
  refine ⟨(Φ.trans ((Homeomorph.refl Circle).prodCongr ψ)).trans (Homeomorph.prodComm _ _),
    fun p => ?_⟩
  change _ ↔ ‖(ψ (f p).2 : ℂ)‖ = 1
  rw [← hψ]

end ThickAnnulus

section Gluing

/-!
## Two balls glued along their boundaries

Homeomorphisms defined on the two members of a closed cover paste to a homeomorphism when they
agree on the overlap. Together with the radial extension of a homeomorphism of the unit sphere
over the closed unit ball (Alexander's trick), this shows that a Hausdorff space which is the
union of two closed balls meeting exactly in their boundary spheres is determined up to
homeomorphism, and so is homeomorphic to the sphere of one dimension more, which is such a union
of its two closed hemispheres.
-/

open Set Metric

section ClosedCover

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Pasting homeomorphisms along a closed cover: if `M` is covered by the closed sets `A₁`, `A₂`
and `N` by the closed sets `B₁`, `B₂`, and the homeomorphisms `f₁ : A₁ ≃ₜ B₁`, `f₂ : A₂ ≃ₜ B₂`
agree on `A₁ ∩ A₂`, while `f₁` carries `A₁ ∩ A₂` exactly onto `B₁ ∩ B₂`, then they are the
restrictions of one homeomorphism `M ≃ₜ N`. -/
theorem exists_homeomorph_of_closedCover {A₁ A₂ : Set M} {B₁ B₂ : Set N}
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hA : A₁ ∪ A₂ = univ)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB : B₁ ∪ B₂ = univ)
    (f₁ : A₁ ≃ₜ B₁) (f₂ : A₂ ≃ₜ B₂)
    (h₁ : ∀ x : A₁, (x : M) ∈ A₂ ↔ (f₁ x : N) ∈ B₂)
    (h : ∀ (x : M) (h1 : x ∈ A₁) (h2 : x ∈ A₂), (f₁ ⟨x, h1⟩ : N) = f₂ ⟨x, h2⟩) :
    ∃ F : M ≃ₜ N, (∀ x : A₁, F x = f₁ x) ∧ ∀ x : A₂, F x = f₂ x := by
  classical
  have hA' : ∀ x, x ∉ A₁ → x ∈ A₂ := fun x hx => (eq_univ_iff_forall.1 hA x).resolve_left hx
  have hB' : ∀ y, y ∉ B₁ → y ∈ B₂ := fun y hy => (eq_univ_iff_forall.1 hB y).resolve_left hy
  let F : M → N := fun x => if hx : x ∈ A₁ then (f₁ ⟨x, hx⟩ : N) else f₂ ⟨x, hA' x hx⟩
  let G : N → M := fun y => if hy : y ∈ B₁ then (f₁.symm ⟨y, hy⟩ : M) else f₂.symm ⟨y, hB' y hy⟩
  have hF₁ : ∀ x : A₁, F x = f₁ x := fun x => by simp only [F, dif_pos x.2]
  have hF₂ : ∀ x : A₂, F x = f₂ x := fun x => by
    by_cases hx : (x : M) ∈ A₁
    · simp only [F, dif_pos hx]
      exact h x hx x.2
    · simp only [F, dif_neg hx]
  have hG₁ : ∀ y : B₁, G y = f₁.symm y := fun y => by simp only [G, dif_pos y.2]
  have hG₂ : ∀ y : B₂, G y = f₂.symm y := fun y => by
    by_cases hy : (y : N) ∈ B₁
    · simp only [G, dif_pos hy]
      have hx2 : (f₁.symm ⟨y, hy⟩ : M) ∈ A₂ := by
        rw [h₁, f₁.apply_symm_apply]
        exact y.2
      have h3 := h _ (f₁.symm ⟨y, hy⟩).2 hx2
      rw [Subtype.coe_eta, f₁.apply_symm_apply] at h3
      have h4 : f₂.symm y = ⟨_, hx2⟩ := by
        rw [f₂.symm_apply_eq]
        exact Subtype.ext h3
      rw [h4]
    · simp only [G, dif_neg hy]
  refine ⟨
    { toFun := F
      invFun := G
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, hF₁, hF₂⟩
  · intro x
    by_cases hx : x ∈ A₁
    · rw [hF₁ ⟨x, hx⟩, hG₁ (f₁ ⟨x, hx⟩), f₁.symm_apply_apply]
    · rw [hF₂ ⟨x, hA' x hx⟩, hG₂ (f₂ ⟨x, hA' x hx⟩), f₂.symm_apply_apply]
  · intro y
    by_cases hy : y ∈ B₁
    · rw [hG₁ ⟨y, hy⟩, hF₁ (f₁.symm ⟨y, hy⟩), f₁.apply_symm_apply]
    · rw [hG₂ ⟨y, hB' y hy⟩, hF₂ (f₂.symm ⟨y, hB' y hy⟩), f₂.apply_symm_apply]
  · have h1 : ContinuousOn F A₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : A₁.domRestrict F = fun x => (f₁ x : N) := funext hF₁
      rw [this]
      exact continuous_subtype_val.comp f₁.continuous
    have h2 : ContinuousOn F A₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : A₂.domRestrict F = fun x => (f₂ x : N) := funext hF₂
      rw [this]
      exact continuous_subtype_val.comp f₂.continuous
    have h3 := h1.union_of_isClosed h2 hA₁ hA₂
    rw [hA] at h3
    exact continuousOn_univ.1 h3
  · have h1 : ContinuousOn G B₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : B₁.domRestrict G = fun y => (f₁.symm y : M) := funext hG₁
      rw [this]
      exact continuous_subtype_val.comp f₁.symm.continuous
    have h2 : ContinuousOn G B₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : B₂.domRestrict G = fun y => (f₂.symm y : M) := funext hG₂
      rw [this]
      exact continuous_subtype_val.comp f₂.symm.continuous
    have h3 := h1.union_of_isClosed h2 hB₁ hB₂
    rw [hB] at h3
    exact continuousOn_univ.1 h3

end ClosedCover

/-- A subset of a Hausdorff space that is homeomorphic to a compact space is closed. -/
theorem isClosed_of_homeomorph_compactSpace {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] {S : Set X} (c : S ≃ₜ Y) : IsClosed S :=
  haveI : CompactSpace S := c.symm.compactSpace
  (isCompact_iff_compactSpace.2 ‹_›).isClosed

section BallGluing

variable {E : Type*} [NormedAddCommGroup E]

/-- The transition map of two ball charts. Let the subsets `H₁`, `H₂` of a space be identified
with the closed unit ball of `E` by homeomorphisms `a₁`, `a₂` under which `H₁ ∩ H₂` corresponds
to the unit sphere on both sides. Then `a₂ ∘ a₁⁻¹` is a homeomorphism of the unit sphere. -/
theorem exists_homeomorph_sphere_transition {M : Type*} [TopologicalSpace M] {H₁ H₂ : Set M}
    (a₁ : H₁ ≃ₜ closedBall (0 : E) 1) (ha₁ : ∀ x : H₁, (x : M) ∈ H₂ ↔ ‖(a₁ x : E)‖ = 1)
    (a₂ : H₂ ≃ₜ closedBall (0 : E) 1) (ha₂ : ∀ x : H₂, (x : M) ∈ H₁ ↔ ‖(a₂ x : E)‖ = 1) :
    ∃ τ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1,
      ∀ (x : M) (h1 : x ∈ H₁) (h2 : x ∈ H₂) (y : sphere (0 : E) 1),
        (y : E) = a₁ ⟨x, h1⟩ → (τ y : E) = a₂ ⟨x, h2⟩ := by
  have key : ∀ {K₁ K₂ : Set M} (c₁ : K₁ ≃ₜ closedBall (0 : E) 1)
      (_ : ∀ x : K₁, (x : M) ∈ K₂ ↔ ‖(c₁ x : E)‖ = 1) (c₂ : K₂ ≃ₜ closedBall (0 : E) 1)
      (_ : ∀ x : K₂, (x : M) ∈ K₁ ↔ ‖(c₂ x : E)‖ = 1),
      ∃ t : sphere (0 : E) 1 → sphere (0 : E) 1, Continuous t ∧
        ∀ (x : M) (h1 : x ∈ K₁) (h2 : x ∈ K₂) (y : sphere (0 : E) 1),
          (y : E) = c₁ ⟨x, h1⟩ → (t y : E) = c₂ ⟨x, h2⟩ := by
    intro K₁ K₂ c₁ hc₁ c₂ hc₂
    have hm : ∀ y : sphere (0 : E) 1,
        (c₁.symm ⟨y, sphere_subset_closedBall y.2⟩ : M) ∈ K₂ := fun y => by
      rw [hc₁, c₁.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 y.2
    refine ⟨fun y => ⟨(c₂ ⟨(c₁.symm ⟨y, sphere_subset_closedBall y.2⟩ : M), hm y⟩ : E),
      mem_sphere_zero_iff_norm.2
        ((hc₂ ⟨_, hm y⟩).1 (c₁.symm ⟨y, sphere_subset_closedBall y.2⟩).2)⟩, ?_, ?_⟩
    · exact Continuous.subtype_mk (continuous_subtype_val.comp (c₂.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp (c₁.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _))) _))) _
    · intro x h1 h2 y hy
      have h3 : c₁.symm ⟨y, sphere_subset_closedBall y.2⟩ = ⟨x, h1⟩ := by
        rw [c₁.symm_apply_eq]
        exact Subtype.ext hy
      simp only [h3]
  obtain ⟨t, ht, ht'⟩ := key a₁ ha₁ a₂ ha₂
  obtain ⟨s, hs, hs'⟩ := key a₂ ha₂ a₁ ha₁
  refine ⟨
    { toFun := t
      invFun := s
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ht
      continuous_invFun := hs }, ht'⟩
  · intro y
    have hx2 : (a₁.symm ⟨y, sphere_subset_closedBall y.2⟩ : M) ∈ H₂ := by
      rw [ha₁, a₁.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 y.2
    have e1 := ht' _ (a₁.symm ⟨y, sphere_subset_closedBall y.2⟩).2 hx2 y
      (by rw [Subtype.coe_eta, a₁.apply_symm_apply])
    have e2 := hs' _ hx2 (a₁.symm ⟨y, sphere_subset_closedBall y.2⟩).2 (t y) e1
    apply Subtype.ext
    rw [e2, Subtype.coe_eta, a₁.apply_symm_apply]
  · intro y
    have hx1 : (a₂.symm ⟨y, sphere_subset_closedBall y.2⟩ : M) ∈ H₁ := by
      rw [ha₂, a₂.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 y.2
    have e1 := hs' _ (a₂.symm ⟨y, sphere_subset_closedBall y.2⟩).2 hx1 y
      (by rw [Subtype.coe_eta, a₂.apply_symm_apply])
    have e2 := ht' _ hx1 (a₂.symm ⟨y, sphere_subset_closedBall y.2⟩).2 (s y) e1
    apply Subtype.ext
    rw [e2, Subtype.coe_eta, a₂.apply_symm_apply]

/-- Two closed balls glued along their whole boundary spheres give one space up to
homeomorphism, whatever the gluing. If the Hausdorff spaces `M` and `N` are each the union of two
subsets identified with the closed unit ball of a finite-dimensional normed space `E`, the
intersection of the two corresponding in each chart to the unit sphere, then `M` and `N` are
homeomorphic; the homeomorphism can be taken to carry the first piece of `M` onto the first piece
of `N` and the second onto the second. The proof extends the mismatch of the two gluing maps
radially over the second ball (Alexander's trick). -/
theorem exists_homeomorph_of_ballGluing [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
    {H₁ H₂ : Set M} {K₁ K₂ : Set N} (hH : H₁ ∪ H₂ = univ) (hK : K₁ ∪ K₂ = univ)
    (a₁ : H₁ ≃ₜ closedBall (0 : E) 1) (ha₁ : ∀ x : H₁, (x : M) ∈ H₂ ↔ ‖(a₁ x : E)‖ = 1)
    (a₂ : H₂ ≃ₜ closedBall (0 : E) 1) (ha₂ : ∀ x : H₂, (x : M) ∈ H₁ ↔ ‖(a₂ x : E)‖ = 1)
    (b₁ : K₁ ≃ₜ closedBall (0 : E) 1) (hb₁ : ∀ x : K₁, (x : N) ∈ K₂ ↔ ‖(b₁ x : E)‖ = 1)
    (b₂ : K₂ ≃ₜ closedBall (0 : E) 1) (hb₂ : ∀ x : K₂, (x : N) ∈ K₁ ↔ ‖(b₂ x : E)‖ = 1) :
    ∃ F : M ≃ₜ N, F '' H₁ = K₁ ∧ F '' H₂ = K₂ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨τM, hτM⟩ := exists_homeomorph_sphere_transition a₁ ha₁ a₂ ha₂
  obtain ⟨τN, hτN⟩ := exists_homeomorph_sphere_transition b₁ hb₁ b₂ hb₂
  let Φ : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 :=
    Homeomorph.radialExtensionClosedBall (τM.symm.trans τN)
  have h₁ : ∀ x : H₁, (x : M) ∈ H₂ ↔ ((a₁.trans b₁.symm) x : N) ∈ K₂ := fun x => by
    rw [ha₁, hb₁, Homeomorph.trans_apply, b₁.apply_symm_apply]
  have hagree : ∀ (x : M) (h1 : x ∈ H₁) (h2 : x ∈ H₂),
      ((a₁.trans b₁.symm) ⟨x, h1⟩ : N) = ((a₂.trans Φ).trans b₂.symm) ⟨x, h2⟩ := by
    intro x h1 h2
    have hn : ‖(a₁ ⟨x, h1⟩ : E)‖ = 1 := (ha₁ ⟨x, h1⟩).1 h2
    have hn2 : ‖(a₂ ⟨x, h2⟩ : E)‖ = 1 := (ha₂ ⟨x, h2⟩).1 h1
    have hp2 : ((b₁.symm (a₁ ⟨x, h1⟩) : K₁) : N) ∈ K₂ := by
      rw [hb₁, b₁.apply_symm_apply]
      exact hn
    have e1 := hτM x h1 h2 ⟨a₁ ⟨x, h1⟩, mem_sphere_zero_iff_norm.2 hn⟩ rfl
    have e2 := hτN _ (b₁.symm (a₁ ⟨x, h1⟩)).2 hp2 ⟨a₁ ⟨x, h1⟩, mem_sphere_zero_iff_norm.2 hn⟩
      (by rw [Subtype.coe_eta, b₁.apply_symm_apply])
    have e3 : τM.symm ⟨a₂ ⟨x, h2⟩, mem_sphere_zero_iff_norm.2 hn2⟩ =
        ⟨a₁ ⟨x, h1⟩, mem_sphere_zero_iff_norm.2 hn⟩ := by
      rw [τM.symm_apply_eq]
      exact Subtype.ext e1.symm
    have e4 : Φ (a₂ ⟨x, h2⟩) = b₂ ⟨_, hp2⟩ := by
      apply Subtype.ext
      rw [Homeomorph.coe_radialExtensionClosedBall]
      have := Homeomorph.radialExtension_of_mem_sphere (τM.symm.trans τN)
        ⟨a₂ ⟨x, h2⟩, mem_sphere_zero_iff_norm.2 hn2⟩
      rw [this, Homeomorph.trans_apply, e3, e2]
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply, e4,
      b₂.symm_apply_apply]
  obtain ⟨F, hF₁, hF₂⟩ := exists_homeomorph_of_closedCover
    (isClosed_of_homeomorph_compactSpace a₁) (isClosed_of_homeomorph_compactSpace a₂) hH
    (isClosed_of_homeomorph_compactSpace b₁) (isClosed_of_homeomorph_compactSpace b₂) hK
    (a₁.trans b₁.symm) ((a₂.trans Φ).trans b₂.symm) h₁ hagree
  refine ⟨F, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hF₁ ⟨x, hx⟩]
      exact Subtype.coe_prop _
    · intro hy
      refine ⟨((a₁.trans b₁.symm).symm ⟨y, hy⟩ : M), Subtype.coe_prop _, ?_⟩
      rw [hF₁, Homeomorph.apply_symm_apply]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hF₂ ⟨x, hx⟩]
      exact Subtype.coe_prop _
    · intro hy
      refine ⟨(((a₂.trans Φ).trans b₂.symm).symm ⟨y, hy⟩ : M), Subtype.coe_prop _, ?_⟩
      rw [hF₂, Homeomorph.apply_symm_apply]

end BallGluing

section Sphere

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The unit sphere as two balls: for a unit vector `v`, the two closed hemispheres
`{x | 0 ≤ ⟪x, v⟫}` and `{x | ⟪x, v⟫ ≤ 0}` of the unit sphere of `E` are identified with the closed
unit ball of any normed space of one dimension less, and in both charts the other hemisphere
corresponds to the unit sphere. -/
theorem exists_homeomorph_hemispheres_closedBall
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + 1) (v : E) (hv : ‖v‖ = 1) :
    (∃ b : {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} ≃ₜ closedBall (0 : F) 1,
      ∀ x : {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫},
        (x : sphere (0 : E) 1) ∈ {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0} ↔ ‖(b x : F)‖ = 1) ∧
    ∃ b : {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0} ≃ₜ closedBall (0 : F) 1,
      ∀ x : {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0},
        (x : sphere (0 : E) 1) ∈ {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} ↔ ‖(b x : F)‖ = 1 := by
  have hi : (interior (closedBall (0 : F) 1)).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩
  have : ProperSpace F := FiniteDimensional.proper_real F
  obtain ⟨b₁, hb₁⟩ := exists_homeomorph_hemisphere_convexBody hd v hv
    (convex_closedBall (0 : F) 1) (isCompact_closedBall _ _) hi
  obtain ⟨b₂, hb₂⟩ := exists_homeomorph_hemisphere_convexBody' hd v hv
    (convex_closedBall (0 : F) 1) (isCompact_closedBall _ _) hi
  refine ⟨⟨b₁, fun x => ?_⟩, ⟨b₂, fun x => ?_⟩⟩
  · rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall (0 : F) one_ne_zero, ← hb₁]
    have hx : 0 ≤ ⟪((x : sphere (0 : E) 1) : E), v⟫ := x.2
    exact ⟨fun h => le_antisymm h hx, fun h => h.le⟩
  · rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall (0 : F) one_ne_zero, ← hb₂]
    have hx : ⟪((x : sphere (0 : E) 1) : E), v⟫ ≤ 0 := x.2
    exact ⟨fun h => le_antisymm hx h, fun h => h.ge⟩

/-- A Hausdorff space which is the union of two closed balls glued along their whole boundary
spheres is a sphere: if `M` is the union of two subsets identified with the closed unit ball of
`F`, their intersection corresponding in each chart to the unit sphere, then `M` is homeomorphic
to the unit sphere of any inner product space `E` of one dimension more, the two pieces going to
the two closed hemispheres cut out by a given unit vector. -/
theorem exists_homeomorph_sphere_of_ballGluing
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + 1) (v : E) (hv : ‖v‖ = 1)
    {M : Type*} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M} (hH : H₁ ∪ H₂ = univ)
    (a₁ : H₁ ≃ₜ closedBall (0 : F) 1) (ha₁ : ∀ x : H₁, (x : M) ∈ H₂ ↔ ‖(a₁ x : F)‖ = 1)
    (a₂ : H₂ ≃ₜ closedBall (0 : F) 1) (ha₂ : ∀ x : H₂, (x : M) ∈ H₁ ↔ ‖(a₂ x : F)‖ = 1) :
    ∃ G : M ≃ₜ sphere (0 : E) 1, G '' H₁ = {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} ∧
      G '' H₂ = {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0} := by
  obtain ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := exists_homeomorph_hemispheres_closedBall (F := F) hd v hv
  have hK : {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} ∪
      {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0} = univ :=
    eq_univ_of_forall fun x => le_total 0 ⟪(x : E), v⟫
  exact exists_homeomorph_of_ballGluing hH hK a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂

end Sphere

end Gluing

section CollarDouble

/-!
## The boundary of a product with an interval as a double

The boundary of `P × [0, 1]` consists of the top, the bottom and the wall over the boundary of
`P`. Folding the wall out over an outer collar of `P` turns it into the double of the enlarged
base: two sheets `s = ± √F` glued along the zero set of `F`.
-/

open Set Topology

/-- **The boundary of a product with an interval is a double.** Let `P` be a subset of a Hausdorff
space `X` with a distinguished subset `dP` (its boundary), and consider the boundary of
`P × [0, 1]`: the bottom `P × {0}`, the top `P × {1}` and the wall `dP × [0, 1]`. Let `P'` be a
larger set obtained from `P` by adding an outer collar of `dP`: a continuous map `b`, with
`b z 1 = z`, sends `dP × [0, 1)` bijectively onto `P' \ P`. Let `F` be a continuous function which
is positive on `P`, nonnegative on `P'`, and which vanishes on the collar exactly at the points
`b z 0`. Then the boundary of `P × [0, 1]` is homeomorphic to the double
`{(x, s) | x ∈ P' ∧ s ^ 2 = F x}` of `P'`: the top and the bottom go to the two sheets over `P`,
and the wall is folded out over the collar. -/
theorem exists_homeomorph_collarDouble {X : Type*} [TopologicalSpace X] [T2Space X]
    {P dP P' : Set X} {b : X → ℝ → X} {F : X → ℝ}
    (hS : IsCompact {p : X × ℝ | p.1 ∈ P ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ dP)})
    (hb : Continuous fun p : X × ℝ => b p.1 p.2) (hF : Continuous F)
    (hb1 : ∀ z, b z 1 = z) (hdP : dP ⊆ P) (hPP' : P ⊆ P') (hpos : ∀ x ∈ P, 0 < F x)
    (hnn : ∀ x ∈ P', 0 ≤ F x)
    (hcol : ∀ z ∈ dP, ∀ τ ∈ Ico (0 : ℝ) 1, b z τ ∈ P' \ P)
    (hzero : ∀ z ∈ dP, ∀ τ ∈ Ico (0 : ℝ) 1, (F (b z τ) = 0 ↔ τ = 0))
    (hinj : ∀ z ∈ dP, ∀ z' ∈ dP, ∀ τ ∈ Ico (0 : ℝ) 1, ∀ τ' ∈ Ico (0 : ℝ) 1,
      b z τ = b z' τ' → z = z' ∧ τ = τ')
    (hsurj : ∀ x ∈ P' \ P, ∃ z ∈ dP, ∃ τ ∈ Ico (0 : ℝ) 1, b z τ = x) :
    Nonempty ({p : X × ℝ | p.1 ∈ P ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ dP)} ≃ₜ
      {q : X × ℝ | q.1 ∈ P' ∧ q.2 ^ 2 = F q.1}) := by
  classical
  set S : Set (X × ℝ) :=
    {p : X × ℝ | p.1 ∈ P ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ dP)} with hSdef
  set Z : Set (X × ℝ) := {q : X × ℝ | q.1 ∈ P' ∧ q.2 ^ 2 = F q.1} with hZdef
  -- the base point and the height of the image
  let β : X × ℝ → X := fun p => b p.1 |2 * p.2 - 1|
  let G : X × ℝ → ℝ := fun p => √(F (β p))
  let Ξ : X × ℝ → X × ℝ := fun p => (β p, if 1 / 2 ≤ p.2 then G p else -G p)
  have hβ : Continuous β :=
    hb.comp (continuous_fst.prodMk
      (continuous_abs.comp ((continuous_const.mul continuous_snd).sub continuous_const)))
  have hG : Continuous G := (hF.comp hβ).sqrt
  -- points of the top and the bottom, and points of the open wall
  have hcase : ∀ p ∈ S, (|2 * p.2 - 1| = 1 ∧ β p = p.1) ∨
      (p.1 ∈ dP ∧ |2 * p.2 - 1| ∈ Ico (0 : ℝ) 1) := by
    rintro ⟨z, t⟩ ⟨hz, ht, h⟩
    rcases h with h | h | h
    · left
      simp only at h
      subst h
      refine ⟨by norm_num, ?_⟩
      change b z |2 * 0 - 1| = z
      rw [show |(2 : ℝ) * 0 - 1| = 1 by norm_num, hb1]
    · left
      simp only at h
      subst h
      refine ⟨by norm_num, ?_⟩
      change b z |2 * 1 - 1| = z
      rw [show |(2 : ℝ) * 1 - 1| = 1 by norm_num, hb1]
    · by_cases h01 : t = 0 ∨ t = 1
      · left
        have h1 : |2 * t - 1| = 1 := by
          rcases h01 with rfl | rfl <;> norm_num
        refine ⟨h1, ?_⟩
        change b z |2 * t - 1| = z
        rw [h1, hb1]
      · right
        refine ⟨h, abs_nonneg _, ?_⟩
        have h0 : t ≠ 0 := fun h0 => h01 (Or.inl h0)
        have h1 : t ≠ 1 := fun h1 => h01 (Or.inr h1)
        have h0' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
        have h1' : t < 1 := lt_of_le_of_ne ht.2 h1
        change |2 * t - 1| < 1
        rw [abs_lt]
        constructor <;> linarith
  have hβP' : ∀ p ∈ S, β p ∈ P' := by
    intro p hp
    rcases hcase p hp with ⟨-, h⟩ | ⟨h1, h2⟩
    · rw [h]
      exact hPP' hp.1
    · exact (hcol _ h1 _ h2).1
  have hβP : ∀ p ∈ S, β p ∈ P ↔ |2 * p.2 - 1| = 1 := by
    intro p hp
    rcases hcase p hp with ⟨h1, h⟩ | ⟨h1, h2⟩
    · rw [h]
      exact ⟨fun _ => h1, fun _ => hp.1⟩
    · exact ⟨fun h => absurd h (hcol _ h1 _ h2).2, fun h => absurd h h2.2.ne⟩
  have hGsq : ∀ p ∈ S, G p ^ 2 = F (β p) := fun p hp => Real.sq_sqrt (hnn _ (hβP' p hp))
  have hmaps : MapsTo Ξ S Z := by
    intro p hp
    refine ⟨hβP' p hp, ?_⟩
    change (if 1 / 2 ≤ p.2 then G p else -G p) ^ 2 = F (β p)
    split_ifs
    · exact hGsq p hp
    · rw [neg_sq]
      exact hGsq p hp
  -- continuity: the two formulas for the height agree where the wall is folded
  have hcont : ContinuousOn Ξ S := by
    refine hβ.continuousOn.prodMk ?_
    have hS1 : S = (S ∩ {p | 1 / 2 ≤ p.2}) ∪ (S ∩ {p | p.2 ≤ 1 / 2}) := by
      ext p
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hp
        rcases le_total (1 / 2) p.2 with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (h | h) <;> exact h.1
    have hc1 : IsClosed {p : X × ℝ | 1 / 2 ≤ p.2} := isClosed_le continuous_const continuous_snd
    have hc2 : IsClosed {p : X × ℝ | p.2 ≤ 1 / 2} := isClosed_le continuous_snd continuous_const
    -- at height one half the wall point goes to the seam, where the height vanishes
    have hhalf : ∀ p ∈ S, p.2 = 1 / 2 → G p = 0 := by
      rintro ⟨z, t⟩ hp ht
      simp only at ht
      subst ht
      have hz : z ∈ dP := by
        rcases hp.2.2 with h | h | h
        · norm_num at h
        · norm_num at h
        · exact h
      have h0 : F (b z 0) = 0 := (hzero z hz 0 ⟨le_rfl, zero_lt_one⟩).2 rfl
      change √(F (b z |2 * (1 / 2) - 1|)) = 0
      rw [show |(2 : ℝ) * (1 / 2) - 1| = 0 by norm_num, h0, Real.sqrt_zero]
    rw [hS1]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hS.isClosed.inter hc1) (hS.isClosed.inter hc2)
    · exact hG.continuousOn.congr fun p hp => if_pos hp.2
    · refine hG.neg.continuousOn.congr fun p hp => ?_
      have hp2 : p.2 ≤ 1 / 2 := hp.2
      rcases lt_or_eq_of_le hp2 with h | h
      · exact if_neg (not_le.2 h)
      · change (if 1 / 2 ≤ p.2 then G p else -G p) = -G p
        rw [if_pos h.ge, hhalf p hp.1 h, neg_zero]
  have habs : ∀ t : ℝ, |2 * t - 1| = 1 → t = 0 ∨ t = 1 := by
    intro t ht
    rcases (abs_eq zero_le_one).1 ht with h | h
    · right
      linarith
    · left
      linarith
  have hGzero : ∀ p ∈ S, p.1 ∈ dP → |2 * p.2 - 1| ∈ Ico (0 : ℝ) 1 →
      (G p = 0 ↔ |2 * p.2 - 1| = 0) := by
    intro p hp hz hτ
    rw [← hzero p.1 hz _ hτ]
    exact Real.sqrt_eq_zero (hnn _ (hβP' p hp))
  -- injectivity
  have hinjOn : InjOn Ξ S := by
    intro p hp p' hp' h
    have h1 : β p = β p' := congrArg Prod.fst h
    have h2 : (if 1 / 2 ≤ p.2 then G p else -G p) = (if 1 / 2 ≤ p'.2 then G p' else -G p') :=
      congrArg Prod.snd h
    have hGG : G p = G p' := by
      change √(F (β p)) = √(F (β p'))
      rw [h1]
    rcases hcase p hp with ⟨ht, hz⟩ | ⟨hz, hτ⟩
    · have hP : β p ∈ P := (hβP p hp).2 ht
      have ht' : |2 * p'.2 - 1| = 1 := (hβP p' hp').1 (h1 ▸ hP)
      rcases hcase p' hp' with ⟨-, hz'⟩ | ⟨-, hτ'⟩
      · have hzz : p.1 = p'.1 := by rw [← hz, ← hz', h1]
        have hpos' : 0 < G p := Real.sqrt_pos.2 (hpos _ hP)
        refine Prod.ext hzz ?_
        rcases habs _ ht with e | e <;> rcases habs _ ht' with e' | e'
        · rw [e, e']
        · rw [e, e', if_neg (by norm_num), if_pos (by norm_num)] at h2
          linarith
        · rw [e, e', if_pos (by norm_num), if_neg (by norm_num)] at h2
          linarith
        · rw [e, e']
      · exact absurd ht' hτ'.2.ne
    · have hP : β p ∉ P := fun hP => hτ.2.ne ((hβP p hp).1 hP)
      rcases hcase p' hp' with ⟨ht', hz'⟩ | ⟨hz', hτ'⟩
      · exact absurd ((hβP p' hp').2 ht') (h1 ▸ hP)
      · obtain ⟨hzz, hττ⟩ := hinj _ hz _ hz' _ hτ _ hτ' h1
        refine Prod.ext hzz ?_
        rcases abs_eq_abs.1 hττ with e | e
        · linarith
        · by_contra hne
          have hτ0 : |2 * p.2 - 1| ≠ 0 := by
            intro h0
            have h0' : |2 * p'.2 - 1| = 0 := hττ ▸ h0
            have a1 : 2 * p.2 - 1 = 0 := abs_eq_zero.1 h0
            have a2 : 2 * p'.2 - 1 = 0 := abs_eq_zero.1 h0'
            exact hne (by linarith)
          have hG0 : G p ≠ 0 := fun h0 => hτ0 ((hGzero p hp hz hτ).1 h0)
          by_cases hc : 1 / 2 ≤ p.2
          · have hc' : ¬ 1 / 2 ≤ p'.2 := by
              intro hc'
              have : 2 * p.2 - 1 = 0 := by linarith
              exact hτ0 (by rw [this, abs_zero])
            rw [if_pos hc, if_neg hc', ← hGG] at h2
            exact hG0 (by linarith)
          · have hc' : 1 / 2 ≤ p'.2 := by linarith [not_le.1 hc]
            rw [if_neg hc, if_pos hc', ← hGG] at h2
            exact hG0 (by linarith)
  -- surjectivity
  have hsurjOn : SurjOn Ξ S Z := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    simp only at hx hs
    by_cases hxP : x ∈ P
    · have hFx : 0 < F x := hpos x hxP
      rcases le_or_gt 0 s with hs0 | hs0
      · refine ⟨(x, 1), ⟨hxP, ⟨zero_le_one, le_rfl⟩, Or.inr (Or.inl rfl)⟩, ?_⟩
        have hβ1 : β (x, 1) = x := by
          change b x |2 * 1 - 1| = x
          rw [show |(2 : ℝ) * 1 - 1| = 1 by norm_num, hb1]
        change (β (x, 1), if 1 / 2 ≤ (1 : ℝ) then G (x, 1) else -G (x, 1)) = (x, s)
        rw [if_pos (by norm_num)]
        refine Prod.ext hβ1 ?_
        change √(F (β (x, 1))) = s
        rw [hβ1, ← hs, Real.sqrt_sq hs0]
      · refine ⟨(x, 0), ⟨hxP, ⟨le_rfl, zero_le_one⟩, Or.inl rfl⟩, ?_⟩
        have hβ0 : β (x, 0) = x := by
          change b x |2 * 0 - 1| = x
          rw [show |(2 : ℝ) * 0 - 1| = 1 by norm_num, hb1]
        change (β (x, 0), if 1 / 2 ≤ (0 : ℝ) then G (x, 0) else -G (x, 0)) = (x, s)
        rw [if_neg (by norm_num)]
        refine Prod.ext hβ0 ?_
        change -√(F (β (x, 0))) = s
        rw [hβ0, ← hs, ← neg_sq, Real.sqrt_sq (by linarith)]
        ring
    · obtain ⟨z, hz, τ, hτ, hzτ⟩ := hsurj x ⟨hx, hxP⟩
      rcases le_or_gt 0 s with hs0 | hs0
      · have ht : |2 * ((1 + τ) / 2) - 1| = τ := by
          rw [show 2 * ((1 + τ) / 2) - 1 = τ by ring, abs_of_nonneg hτ.1]
        refine ⟨(z, (1 + τ) / 2), ⟨hdP hz, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
          Or.inr (Or.inr hz)⟩, ?_⟩
        have hβz : β (z, (1 + τ) / 2) = x := by
          change b z |2 * ((1 + τ) / 2) - 1| = x
          rw [ht, hzτ]
        change (β (z, (1 + τ) / 2), if 1 / 2 ≤ (1 + τ) / 2 then G (z, (1 + τ) / 2)
          else -G (z, (1 + τ) / 2)) = (x, s)
        rw [if_pos (by linarith [hτ.1])]
        refine Prod.ext hβz ?_
        change √(F (β (z, (1 + τ) / 2))) = s
        rw [hβz, ← hs, Real.sqrt_sq hs0]
      · have hτ0 : τ ≠ 0 := by
          intro h0
          have hF0 : F x = 0 := by
            rw [← hzτ]
            exact (hzero z hz τ hτ).2 h0
          rw [hF0] at hs
          have : s = 0 := by simpa using hs
          linarith
        have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
        have ht : |2 * ((1 - τ) / 2) - 1| = τ := by
          rw [show 2 * ((1 - τ) / 2) - 1 = -τ by ring, abs_neg, abs_of_nonneg hτ.1]
        refine ⟨(z, (1 - τ) / 2), ⟨hdP hz, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩,
          Or.inr (Or.inr hz)⟩, ?_⟩
        have hβz : β (z, (1 - τ) / 2) = x := by
          change b z |2 * ((1 - τ) / 2) - 1| = x
          rw [ht, hzτ]
        change (β (z, (1 - τ) / 2), if 1 / 2 ≤ (1 - τ) / 2 then G (z, (1 - τ) / 2)
          else -G (z, (1 - τ) / 2)) = (x, s)
        rw [if_neg (by linarith)]
        refine Prod.ext hβz ?_
        change -√(F (β (z, (1 - τ) / 2))) = s
        rw [hβz, ← hs, ← neg_sq, Real.sqrt_sq (by linarith)]
        ring
  -- a continuous bijection from a compact space to a Hausdorff space
  have hScompact : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let f : S → Z := hmaps.restrict Ξ S Z
  have hfc : Continuous f := (continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk _
  have hfb : Function.Bijective f :=
    ⟨fun p p' h => Subtype.ext (hinjOn p.2 p'.2 (congrArg Subtype.val h)), fun q => by
      obtain ⟨p, hp, hpq⟩ := hsurjOn q.2
      exact ⟨⟨p, hp⟩, Subtype.ext hpq⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc⟩

end CollarDouble
