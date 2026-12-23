/-
Homeomorphisms that fix the facets of a triangulation keep its top simplices.
-/
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.Purity
import Canon.Lemmas.Triangulation.SimplexRange

/-!
# Homeomorphisms that fix all facets

If a homeomorphism from the realisation of a triangulation agrees with the triangulation on all
facets, then it maps every top simplex onto its old place.

## Main results

* `TriangulationB.exists_simplex_containing`: the simplices of a manifold lie in top simplices.
* `TriangulationB.apply_mem_range_toSingular`: top simplices keep their places.
-/

open Set AbstractSimplicialComplex

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- A point on no facet of a triangulation whose simplices all lie in top simplices has the vertices
of a top simplex as its support. -/
theorem exists_support_eq (hp : ∀ s ∈ T.faces, ∃ t : T.Simplex (d + 1), s ⊆ t.1)
    {w : T.complex.stdRealization}
    (hw : ∀ F : T.Simplex d, (w : Fin T.numVertices → ℝ) ∉ closedFace F.1) :
    ∃ t : T.Simplex (d + 1), (w : Fin T.numVertices → ℝ) ∈ closedFace t.1 ∧
      ∀ v ∈ t.1, 0 < (w : Fin T.numVertices → ℝ) v := by
  obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 w.2
  obtain ⟨t, ht⟩ := hp s hs
  have hwt : (w : Fin T.numVertices → ℝ) ∈ closedFace t.1 :=
    ⟨hws.1, fun i hi => hws.2 i fun h => hi (ht h)⟩
  refine ⟨t, hwt, fun v hv => lt_of_le_of_ne (hwt.1.1 v) fun h0 => ?_⟩
  obtain ⟨i, rfl⟩ : v ∈ range t.vertex := (Finset.range_orderEmbOfFin t.1 t.2.2).ge hv
  refine hw (t.face i) ⟨hwt.1, fun j hj => ?_⟩
  by_cases hjt : j ∈ t.1
  · rw [show j = t.vertex i from by_contra fun h => hj (Finset.mem_erase.2 ⟨h, hjt⟩)]
    exact h0.symm
  · exact hwt.2 j hjt

/-- The points of the standard simplex with no vanishing coordinate are connected. -/
theorem isPreconnected_interior_stdSimplex (n : ℕ) :
    IsPreconnected {x : stdSimplex ℝ (Fin n) | ∀ i, 0 < x i} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  refine ⟨⟨a • (x : Fin n → ℝ) + b • (y : Fin n → ℝ),
    convex_stdSimplex ℝ _ x.2 y.2 ha hb hab⟩, fun i => ?_, rfl⟩
  show 0 < a * x i + b * y i
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

/-- **Moves keep the top simplices.**  If all simplices lie in top simplices, a homeomorphism from
the realisation that agrees with the triangulation on all facets maps each top simplex onto
itself. -/
theorem apply_mem_range_toSingular (hp : ∀ s ∈ T.faces, ∃ t : T.Simplex (d + 1), s ⊆ t.1)
    {φ : T.complex.stdRealization ≃ₜ X}
    (hφ : ∀ (F : T.Simplex d) (y : T.complex.stdRealization),
      (y : Fin T.numVertices → ℝ) ∈ closedFace F.1 → φ y = T.toHomeomorph y)
    (s : T.Simplex (d + 1)) (x : stdSimplex ℝ (Fin (d + 2))) :
    Simplex.toSingular (T := ofHomeomorph T.complex φ) s x ∈ range s.toSingular := by
  let P : stdSimplex ℝ (Fin (d + 2)) → T.complex.stdRealization := fun x =>
    ⟨stdSimplex.map s.vertex x, T.complex.map_mem_realization s.vertex s.2.1
      (Finset.orderEmbOfFin_mem _ _) x⟩
  let g : T.complex.stdRealization ≃ₜ T.complex.stdRealization := φ.trans T.toHomeomorph.symm
  have hg : ∀ (F : T.Simplex d) (y : T.complex.stdRealization),
      (y : Fin T.numVertices → ℝ) ∈ closedFace F.1 → g y = y := fun F y hy =>
    (congrArg T.toHomeomorph.symm (hφ F y hy)).trans (T.toHomeomorph.symm_apply_apply y)
  -- an inner point of `s` goes to an inner point of a top simplex
  have hin : ∀ x : stdSimplex ℝ (Fin (d + 2)), (∀ i, 0 < x i) → ∃ t : T.Simplex (d + 1),
      (g (P x) : Fin T.numVertices → ℝ) ∈ closedFace t.1 ∧
        ∀ v ∈ t.1, 0 < (g (P x) : Fin T.numVertices → ℝ) v := fun x hx => by
    refine exists_support_eq hp fun F hF => ?_
    have hF' : (P x : Fin T.numVertices → ℝ) ∈ closedFace F.1 := by
      rwa [← g.injective (hg F _ hF)]
    have hsub : s.1 ⊆ F.1 := fun v hv => by
      obtain ⟨i, rfl⟩ : v ∈ range s.vertex := (Finset.range_orderEmbOfFin s.1 s.2.2).ge hv
      by_contra h
      exact (hx i).ne' ((s.map_vertex_apply x i).symm.trans (hF'.2 _ h))
    have := Finset.card_le_card hsub
    rw [s.2.2, F.2.2] at this
    omega
  -- the inner points all go to one top simplex `t`
  have hb : ∀ i, 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 2))) i := fun i =>
    inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  obtain ⟨t, ht, htpos⟩ := hin _ hb
  have hP : Continuous P :=
    (continuous_subtype_val.comp (stdSimplex.continuous_map _)).subtype_mk _
  have hc : ∀ v, Continuous fun z : T.complex.stdRealization => (z : Fin T.numVertices → ℝ) v :=
    fun v => (continuous_apply v).comp continuous_subtype_val
  let A : Set T.complex.stdRealization := {z | ∀ v ∈ t.1, 0 < (z : Fin T.numVertices → ℝ) v}
  let B : Set T.complex.stdRealization := {z | ∃ v ∉ t.1, 0 < (z : Fin T.numVertices → ℝ) v}
  have hA : IsOpen A := by
    simp only [A, ofPred_forall]
    exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (hc v)
  have hB : IsOpen B := by
    simp only [B, ← exists_prop, ofPred_exists]
    exact isOpen_iUnion fun v => isOpen_iUnion fun _ => isOpen_lt continuous_const (hc v)
  have hAB : Disjoint A B := disjoint_left.2 fun z hzA ⟨v, hv, hzv⟩ => by
    obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 z.2
    obtain ⟨t', ht'⟩ := hp u hu
    have hmem : ∀ w, 0 < (z : Fin T.numVertices → ℝ) w → w ∈ t'.1 := fun w hw =>
      ht' (by_contra fun h => hw.ne' (hzu.2 w h))
    have e := Finset.eq_of_subset_of_card_le (fun w hw => hmem w (hzA w hw))
      (t'.2.2.trans t.2.2.symm).le
    exact hv (e ▸ hmem v hzv)
  have hsub : (fun x => g (P x)) '' {x | ∀ i, 0 < x i} ⊆ A := by
    refine IsPreconnected.subset_left_of_subset_union hA hB hAB ?_ ⟨_, mem_image_of_mem _ hb, htpos⟩
      ((isPreconnected_interior_stdSimplex _).image _ (g.continuous.comp hP).continuousOn)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t', -, htpos'⟩ := hin x hx
    by_cases h : t'.1 ⊆ t.1
    · exact Or.inl fun v hv => htpos' v
        (Finset.eq_of_subset_of_card_le h (t.2.2.trans t'.2.2.symm).le ▸ hv)
    · obtain ⟨v, hv, hv'⟩ := Finset.not_subset.1 h
      exact Or.inr ⟨v, hv', htpos' v hv⟩
  have hx : ∀ x, Simplex.toSingular (T := ofHomeomorph T.complex φ) s x ∈ range t.toSingular := by
    have : T2Space X := T.toHomeomorph.t2Space
    have : CompactSpace (stdSimplex ℝ (Fin (d + 2))) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
    by_contra! h
    obtain ⟨x, hx⟩ := h
    obtain ⟨b, hb, hbx⟩ := Simplex.exists_toSingular_mem_of_mem_nhds
      (T := ofHomeomorph T.complex φ) s x
        ((isCompact_range t.toSingular.continuous).isClosed.isOpen_compl.mem_nhds hx)
    have hb' : ∀ i, 0 < b i := fun i => lt_of_le_of_ne (b.2.1 i) (hb i).symm
    obtain ⟨t', ht', htpos'⟩ := hin b hb'
    refine hbx ?_
    have e : t.1 = t'.1 := Finset.eq_of_subset_of_card_le (fun v hv => by_contra fun h =>
      (hsub ⟨b, hb', rfl⟩ v hv).ne' (ht'.2 v h)) (t'.2.2.trans t.2.2.symm).le
    have := t.mem_range_toSingular (y := g (P b)) (e ▸ ht')
    rwa [show T.toHomeomorph (g (P b)) = φ (P b) from T.toHomeomorph.apply_symm_apply _] at this
  obtain rfl : t = s := by
    refine (Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => by_contra fun hvt => ?_)
      (t.2.2.trans s.2.2.symm).le)).symm
    obtain ⟨i, rfl⟩ : v ∈ range s.vertex := (Finset.range_orderEmbOfFin s.1 s.2.2).ge hv
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨y, hy⟩ := hx (stdSimplex.vertex i)
    have hi : (P (stdSimplex.vertex i) : Fin T.numVertices → ℝ) = Pi.single (s.vertex i) 1 :=
      congrArg (fun z : stdSimplex ℝ (Fin T.numVertices) => (z : Fin T.numVertices → ℝ))
        (stdSimplex.map_vertex s.vertex i)
    have h1 := hy.trans (hφ (s.face j) (P (stdSimplex.vertex i)) ⟨?_, fun w hw => ?_⟩)
    · have h2 := congrFun (congrArg Subtype.val (T.toHomeomorph.injective h1)) (s.vertex i)
      rw [hi, Pi.single_eq_same] at h2
      exact one_ne_zero (h2.symm.trans ((map_mem_closedFace t.vertex
        (Finset.orderEmbOfFin_mem _ _) y).2 _ hvt))
    · exact (stdSimplex.map s.vertex (stdSimplex.vertex i)).2
    · rw [hi, Pi.single_eq_of_ne]
      rintro rfl
      exact hw (Finset.mem_erase.2 ⟨fun h => hj (s.vertex.injective h).symm, hv⟩)
  exact hx x

/-- Every simplex of a triangulated manifold of class `C¹` lies in a top simplex. -/
theorem exists_simplex_containing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}
    (hT : T.IsOfClass I 1) (hd : Module.finrank ℝ E = d) :
    ∀ s ∈ T.faces, ∃ t : T.Simplex d, s ⊆ t.1 := fun s hs =>
  let ⟨t, ht, hc, hst⟩ := hT.exists_top_containing (s := s) hs
  ⟨⟨t, ht, hc.trans (congrArg (· + 1) hd)⟩, hst⟩

end TriangulationB
