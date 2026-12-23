/-
Labels of the points of a convex set over a triangulated space and fine tuples.
-/
import Canon.Lemmas.Triangulation.UniversalChains.Star
import Canon.Lemmas.Triangulation.UniversalChains.ConvexTuples

/-!
# Fine tuples in a convex set over a triangulated space

A map from a convex set to a triangulated space that sends a chosen point to the base point
labels every point by a lifted vertex: the segment from the chosen point gives a class of paths
from the base point. A tuple is fine if over its convex hull the nearest vertex to the image of
one point has a positive coordinate at the image of every other. Labels of fine tuples are
compatible, subdivisions of a chain are fine from some stage on, and labelling followed by
orientation is a chain map on fine chains.

* `TriangulationB.IsFine`: fine tuples.
* `TriangulationB.pointLabel`: the label of a point.
* `TriangulationB.exists_forall_isFine_map`: fine images of subdivisions of the standard simplex.
* `TriangulationB.labelChain_bdry`: labelling is a chain map on fine chains.
-/

open Set Finsupp TupleComplex SingularSubdivision

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (f : C(C, X))

/-- A tuple of points of a convex set is fine if over its convex hull the nearest vertex to the
image of one point has a positive coordinate at the image of every other. -/
def IsFine {k : ℕ} (w : Fin k → C) : Prop :=
  ∀ a b : C, (a : E) ∈ convexHull ℝ (range fun i => (w i : E)) →
    (b : E) ∈ convexHull ℝ (range fun i => (w i : E)) → 0 < T.coords (f b) (T.nearVertex (f a))

variable {T f}

/-- A tuple with entries in the convex hull of a fine tuple is fine. -/
theorem IsFine.of_mem_convexHull {k l : ℕ} {w : Fin k → C} (hw : T.IsFine f w) {v : Fin l → C}
    (hv : ∀ i, (v i : E) ∈ convexHull ℝ (range fun i => (w i : E))) : T.IsFine f v := by
  have h := convexHull_min (range_subset_iff.2 hv) (convex_convexHull ℝ _)
  exact fun a b ha hb => hw a b (h ha) (h hb)

/-- Reindexing keeps fineness. -/
theorem IsFine.comp {k l : ℕ} {w : Fin k → C} (hw : T.IsFine f w) (g : Fin l → Fin k) :
    T.IsFine f (w ∘ g) :=
  hw.of_mem_convexHull fun i => subset_convexHull ℝ _ ⟨g i, rfl⟩

variable (T f)

/-- Near a compact set, the tuples in small balls are fine. -/
theorem exists_forall_isFine_ball {K : Set C} (hK : IsCompact K) :
    ∃ δ > 0, ∀ a ∈ K, ∀ {k : ℕ} (w : Fin k → C), (∀ i, dist (w i) a < δ) → T.IsFine f w := by
  set r : ℝ := (T.numVertices : ℝ)⁻¹ / 2 with hr
  let U : C → Set C := fun c =>
    ⋂ l : Fin T.numVertices, {c' | |T.coords (f c') l - T.coords (f c) l| < r}
  have hUo : ∀ c, IsOpen (U c) := fun c => isOpen_iInter_of_finite fun l => isOpen_lt
    ((((continuous_apply l).comp T.continuous_coords).comp f.continuous).sub continuous_const).abs
    continuous_const
  have hcover : K ⊆ ⋃ c, U c := fun c _ => mem_iUnion.2 ⟨c, mem_iInter.2 fun l => by
    have hl : (0 : ℝ) < T.numVertices := by exact_mod_cast Fin.pos l
    simpa [hr] using hl⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK hUo hcover
  refine ⟨δ, hδ, fun a ha k w hw b c hb hc => ?_⟩
  obtain ⟨c₁, hU⟩ := hball a ha
  have hsub : convexHull ℝ (range fun i => (w i : E)) ⊆ Metric.ball (a : E) δ :=
    convexHull_min (range_subset_iff.2 fun i => hw i) (convex_ball _ _)
  have hb' := mem_iInter.1 (hU (show b ∈ Metric.ball a δ from hsub hb)) (T.nearVertex (f b))
  have hc' := mem_iInter.1 (hU (show c ∈ Metric.ball a δ from hsub hc)) (T.nearVertex (f b))
  simp only [mem_ofPred_eq, abs_lt] at hb' hc'
  linarith [T.inv_numVertices_le_coords_nearVertex (f b), hb'.2, hc'.1]

/-- Images of a fine enough subdivision of the standard simplex are fine. -/
theorem exists_forall_isFine_map {n : ℕ} (φ : C(Splx n, C)) :
    ∃ m₀, ∀ m ≥ m₀, ∀ w ∈ (TupleComplex.map φ (n + 1) ((sd bary (n + 1))^[m]
      (single (fun i => (stdSimplex.vertex i : Splx n)) 1))).support, T.IsFine f w := by
  classical
  obtain ⟨ε, hε, hball⟩ := T.exists_forall_isFine_ball f (isCompact_range φ.continuous)
  obtain ⟨δ, hδ, hφ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) ε hε
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hδ (shrink_lt_one n)
  refine ⟨m₀, fun m hm w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
  refine hball (φ (v 0)) ⟨_, rfl⟩ _ fun i => hφ ?_
  exact lt_of_le_of_lt ((chainMeshLE_sd_iterate_vertices n m v hv) i 0)
    (lt_of_le_of_lt (pow_le_pow_of_le_one (shrink_nonneg n) (shrink_lt_one n).le hm) hm₀)

variable (hC : Convex ℝ C) (c₀ : C) {x₀ : X} (hf : f c₀ = x₀)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- Subdivisions of a chain in a convex set are fine from some stage on. -/
theorem exists_forall_isFine_sd_iterate {k : ℕ} (c : Chain C (k + 1)) :
    ∃ m₀, ∀ m ≥ m₀, ∀ w ∈ ((sd hC.tupleCentre (k + 1))^[m] c).support, T.IsFine f w := by
  classical
  choose m₀ hm₀ using fun v : Fin (k + 1) → C => T.exists_forall_isFine_map f (hC.affineTuple v)
  refine ⟨c.support.sup m₀, fun m hm w hw => ?_⟩
  rw [← Module.End.pow_apply] at hw
  obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 (support_apply_subset _ c hw)
  rw [Module.End.pow_apply, ← hC.map_affineTuple_sd_iterate v m] at hwv
  exact hm₀ v m ((Finset.le_sup hv).trans hm) w hwv

include hC c₀ in
/-- A convex set is simply connected. -/
theorem simplyConnectedSpace_of_convex : SimplyConnectedSpace C :=
  have := hC.contractibleSpace ⟨_, c₀.2⟩
  inferInstance

/-- The segment between two points of a convex set. -/
noncomputable def segmentPath (a b : C) : Path a b where
  toFun t := ⟨AffineMap.lineMap (a : E) (b : E) (t : ℝ), hC.lineMap_mem a.2 b.2 t.2⟩
  continuous_toFun :=
    (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The class of paths from the base point that the segment from the chosen point gives. -/
noncomputable def segmentClass (c : C) : Path.Homotopic.Quotient x₀ (f c) :=
  (Path.Homotopic.Quotient.mk ((segmentPath hC c₀ c).map f.continuous)).cast hf.symm rfl

/-- The class of a point is that of every path to it from the chosen point. -/
theorem segmentClass_eq {c : C} (q : Path c₀ c) :
    segmentClass f hC c₀ hf c =
      (Path.Homotopic.Quotient.mk (q.map f.continuous)).cast hf.symm rfl := by
  have := simplyConnectedSpace_of_convex hC c₀
  rw [segmentClass,
    Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic _ q).map f)]

/-- The label of a point of the convex set. -/
noncomputable def pointLabel (c : C) : Fin T.numVertices × FundamentalGroup X x₀ :=
  T.pathLabel γ (segmentClass f hC c₀ hf c)

/-- The labels of a fine tuple are compatible. -/
theorem isCompatible_pointLabel {k : ℕ} {w : Fin (k + 1) → C} (hw : T.IsFine f w) :
    T.IsCompatible γ (T.pointLabel f hC c₀ hf γ ∘ w) := by
  have hmem : ∀ i, (w i : E) ∈ convexHull ℝ (range fun i => (w i : E)) := fun i =>
    subset_convexHull ℝ _ ⟨i, rfl⟩
  refine ⟨?_, fun i j => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm (f (w 0))).2
    exact ⟨s, hs, fun i => AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hxs
      (hw (w i) (w 0) (hmem i) (hmem 0)).ne'⟩
  · have hseg : segmentClass f hC c₀ hf (w j) = (segmentClass f hC c₀ hf (w i)).trans
        (Path.Homotopic.Quotient.mk ((segmentPath hC (w i) (w j)).map f.continuous)) := by
      rw [segmentClass_eq f hC c₀ hf
        ((segmentPath hC c₀ (w i)).trans (segmentPath hC (w i) (w j))), segmentClass,
        Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      subst hf
      simp
    simp only [pointLabel, Function.comp_apply, hseg]
    exact T.pathLabel_trans γ _ _ fun t => hw _ _ (hmem i)
      ((convex_convexHull ℝ _).lineMap_mem (hmem i) (hmem j) t.2)

/-- Labelling and orientation of chains of tuples of points of the convex set. -/
noncomputable def labelChain (n : ℕ) :
    Chain C (n + 1) →ₗ[ℤ] (T.Simplex n → MonoidAlgebra ℤ (FundamentalGroup X x₀)) :=
  T.orientTuples γ n ∘ₗ TupleComplex.map (T.pointLabel f hC c₀ hf γ) (n + 1)

/-- Labelling commutes with the boundary on fine chains. -/
theorem labelChain_bdry {n : ℕ} (c : Chain C (n + 2)) (hc : ∀ w ∈ c.support, T.IsFine f w) :
    T.labelChain f hC c₀ hf γ n (bdry C (n + 1) c) =
      (T.universalBoundary γ n).mulVec (T.labelChain f hC c₀ hf γ (n + 1) c) := by
  classical
  rw [labelChain, LinearMap.comp_apply, map_bdry]
  refine T.orientTuples_bdry γ _ fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
  exact T.isCompatible_pointLabel f hC c₀ hf γ (hc v hv)

end TriangulationB
