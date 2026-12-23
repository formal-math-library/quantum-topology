import Canon.Topology.PiecewiseLinear.LocallyFinite
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Polyhedra that are locally compact come from locally finite complexes

* `Geometry.SimplicialComplex.isStarFinite_of_weaklyLocallyCompactSpace`: if the polyhedron of a
  complex, with the weak topology, is locally compact, then the complex is locally finite.
* `SpaceTriangulation.isStarFinite`: so a triangulation of a locally compact space, for instance
  of a manifold, is locally finite.
-/

open Filter Topology Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- A convex combination of the vertices of a simplex in which every vertex has positive weight
lies in no simplex that misses one of these vertices. -/
theorem subset_of_pos_weights {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {a : E → ℝ}
    (hpos : ∀ x ∈ s, 0 < a x) (ha : ∑ x ∈ s, a x = 1)
    (hmem : ∑ x ∈ s, a x • x ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  classical
  intro y hy
  by_contra hyt
  have hin : ∑ x ∈ s, a x • x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht
      ⟨(convex_convexHull ℝ _).sum_mem (fun x hx => (hpos x hx).le) ha
        fun x hx => subset_convexHull ℝ _ hx, hmem⟩
  obtain ⟨b, -, hb, hsum⟩ := Finset.mem_convexHull'.1 hin
  let c : s → ℝ := fun x => a x - if (x : E) ∈ t then b x else 0
  have h0 := affineIndependent_iff.1 (K.indep hs) Finset.univ c ?_ ?_ ⟨y, hy⟩ (Finset.mem_univ _)
  · simp only [c, if_neg hyt, sub_zero] at h0
    exact (hpos y hy).ne' h0
  · rw [Finset.univ_eq_attach, Finset.sum_attach s fun x => a x - if x ∈ t then b x else 0,
      Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, ha, hb, sub_self]
  · rw [Finset.univ_eq_attach,
      Finset.sum_attach s fun x => (a x - if x ∈ t then b x else 0) • x]
    simp only [sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, hsum, sub_self]

/-- If the polyhedron of a complex, with the weak topology, is locally compact, then every vertex
lies in finitely many simplices. -/
theorem isStarFinite_of_weaklyLocallyCompactSpace [WeaklyLocallyCompactSpace K.Polyhedron] :
    K.IsStarFinite := by
  classical
  intro v hv
  have hvK : v ∈ K.space := mem_space_iff.2 ⟨{v}, hv, by simp⟩
  obtain ⟨C, hC, hn⟩ := exists_compact_mem_nhds (X := K.Polyhedron) ⟨v, hvK⟩
  set D := {s ∈ K.faces | v ∈ s}
  let incl : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) → K.Polyhedron := fun s hs x =>
    ⟨x.1, K.convexHull_subset_space hs x.2⟩
  have hincl : ∀ s hs, Continuous (incl s hs) := fun s hs =>
    continuous_iSup_rng (i := (⟨s, hs⟩ : K.faces)) continuous_coinduced_rng
  -- a point of `C` with positive weights at all the vertices of each simplex at `v`
  have key : ∀ s : D, ∃ y ∈ C, y.1 ∈ convexHull ℝ (s.1 : Set E) ∧
      ∀ t ∈ K.faces, y.1 ∈ convexHull ℝ (t : Set E) → s.1 ⊆ t := by
    rintro ⟨s, hs, hvs⟩
    have hne : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨v, hvs⟩
    let a : ℝ → E → ℝ := fun u x => u / s.card + if x = v then 1 - u else 0
    have hsum : ∀ u, ∑ x ∈ s, a u x = 1 := fun u => by
      simp only [a, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq', hvs,
        if_true]
      field_simp
      ring
    have hpos : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ x ∈ s, 0 < a u x := fun u h0 h1 x _ => by
      have : 0 < u / s.card := div_pos h0 hne
      simp only [a]
      split_ifs <;> linarith
    have hmem : ∀ u : ℝ, ∑ x ∈ s, a (projIcc 0 1 zero_le_one u) x • x ∈
        convexHull ℝ (s : Set E) := fun u => by
      refine (convex_convexHull ℝ _).sum_mem (fun x _ => ?_) (hsum _)
        fun x hx => subset_convexHull ℝ _ hx
      have h := (projIcc 0 1 zero_le_one u).2
      have := div_nonneg h.1 hne.le
      simp only [a]
      split_ifs <;> linarith [h.2]
    let γ : ℝ → K.Polyhedron := fun u => incl s hs ⟨_, hmem u⟩
    have hγ : Continuous γ := by
      refine (hincl s hs).comp (Continuous.subtype_mk ?_ _)
      refine continuous_finsetSum _ fun x _ => Continuous.smul ?_ continuous_const
      simp only [a]
      split_ifs <;> fun_prop
    have h0 : γ 0 = (⟨v, hvK⟩ : K.space) := Subtype.ext <| by
      simp [γ, incl, a, projIcc_left, ite_smul, hvs]
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.1 (hγ.continuousAt.preimage_mem_nhds (h0.symm ▸ hn))
    have hm : min (δ / 2) 1 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    refine ⟨γ (min (δ / 2) 1), hball hm, hmem _, fun t ht hyt => ?_⟩
    have hu : (projIcc (0 : ℝ) 1 zero_le_one (min (δ / 2) 1) : ℝ) = min (δ / 2) 1 := by
      rw [projIcc_of_mem _ ⟨by positivity, min_le_right _ _⟩]
    exact subset_of_pos_weights hs ht
      (hpos _ (by rw [hu]; positivity) (projIcc (0 : ℝ) 1 zero_le_one _).2.2) (hsum _) hyt
  choose y hyC hys hy using key
  -- every set of these points meets each simplex in finitely many of them, so is closed
  have hfinset : ∀ t ∈ K.faces, {s : D | (y s).1 ∈ convexHull ℝ (t : Set E)}.Finite := fun t ht =>
    Finite.of_finite_image (f := fun s : D => s.1) (t.powerset.finite_toSet.subset
      (image_subset_iff.2 fun s hs => Finset.mem_powerset.2 (hy s t ht hs)))
      Subtype.val_injective.injOn
  have hclosed : ∀ A : Set D, IsClosed (y '' A) := fun A => by
    refine isOpen_compl_iff.1 (isOpen_iSup_iff.2 fun t => isOpen_coinduced.2 ?_)
    refine (Finite.isClosed ?_).isOpen_compl
    refine ((hfinset t.1 t.2).biUnion fun s _ =>
      (Set.Subsingleton.finite (s := {z : convexHull ℝ ((t : Finset E) : Set E) |
        z.1 = (y s).1}) fun _ h₁ _ h₂ => Subtype.ext (h₁.trans h₂.symm))).subset ?_
    rintro z ⟨s, -, hsz⟩
    exact mem_iUnion₂.2 ⟨s, show (y s).1 ∈ _ from (congrArg Subtype.val hsz).symm ▸ z.2,
      (congrArg Subtype.val hsz).symm⟩
  have hcpt : IsCompact (range y) := hC.of_isClosed_subset
    (by simpa using hclosed univ) (range_subset_iff.2 hyC)
  have hdisc : DiscreteTopology (range y) := discreteTopology_iff_forall_isClosed.2 fun A => by
    rw [← preimage_image_eq A Subtype.val_injective]
    obtain ⟨A', hA'⟩ : ∃ A', Subtype.val '' A = y '' A' :=
      ⟨y ⁻¹' (Subtype.val '' A), (image_preimage_eq_of_subset (Subtype.coe_image_subset _ A)).symm⟩
    rw [hA']
    exact (hclosed A').preimage continuous_subtype_val
  have : Finite (range y) := (hcpt.finite ⟨hdisc⟩).to_subtype
  have hinj : Function.Injective y := fun r r' h => Subtype.ext
    ((hy r _ r'.2.1 (h ▸ hys r')).antisymm (hy r' _ r.2.1 (h ▸ hys r)))
  have := Finite.of_injective (fun r => (⟨y r, mem_range_self r⟩ : range y))
    fun r r' h => hinj (Subtype.mk.inj h)
  exact Set.toFinite D

end Geometry.SimplicialComplex

/-- A triangulation of a locally compact space, for instance of a manifold, is locally finite. -/
theorem SpaceTriangulation.isStarFinite {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : SpaceTriangulation X E) : T.complex.IsStarFinite := by
  have : WeaklyLocallyCompactSpace T.complex.Polyhedron :=
    T.homeo.isClosedEmbedding.weaklyLocallyCompactSpace
  exact Geometry.SimplicialComplex.isStarFinite_of_weaklyLocallyCompactSpace
