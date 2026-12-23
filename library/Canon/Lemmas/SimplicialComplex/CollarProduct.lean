/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.CollarRealisation
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The cone cylinder over a complex as a triangulated product

The vertices of the cone cylinder over a finite complex `K`, with `K` at the top, are numbered in
their order: those of the top, those of the bottom and the centres.  The level and the coordinates
in `K`, extended linearly, carry the realisation of this complex onto the product of the interval
with the realisation of `K`, and are injective on the directions of every simplex.

## Main definitions

* `AbstractSimplicialComplex.collarProduct`: the numbered cylinder.
* `AbstractSimplicialComplex.collarHomeomorph`: its realisation as a product.
-/

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex PreAbstractSimplicialComplex.CollarVertex

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

open Classical in
/-- The vertices of the cylinder over `K`. -/
noncomputable def collarVertices : Finset (CollarVertex (Fin n) (Fin n)) :=
  Finset.univ.filter fun a => a.carrier ∈ K.faces

theorem mem_collarVertices {a : CollarVertex (Fin n) (Fin n)} :
    a ∈ K.collarVertices ↔ a.carrier ∈ K.faces := by
  simp [collarVertices]

/-- The vertices of the cylinder in their order. -/
noncomputable def collarVertex :
    Fin K.collarVertices.card ↪o CollarVertex (Fin n) (Fin n) :=
  K.collarVertices.orderEmbOfFin rfl

theorem exists_collarVertex_eq {a : CollarVertex (Fin n) (Fin n)} (ha : a.carrier ∈ K.faces) :
    ∃ i, K.collarVertex i = a := by
  have h : a ∈ Set.range (K.collarVertices.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact K.mem_collarVertices.2 ha
  exact h

theorem carrier_collarVertex_mem (i : Fin K.collarVertices.card) :
    (K.collarVertex i).carrier ∈ K.faces :=
  K.mem_collarVertices.1 (Finset.orderEmbOfFin_mem _ _ i)

/-- The cylinder over `K` with its vertices numbered in their order. -/
noncomputable def collarProduct : AbstractSimplicialComplex (Fin K.collarVertices.card) where
  faces := {s | s.image K.collarVertex ∈
    (collar K.toPreAbstractSimplicialComplex K.faces singleton id).faces}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨Finset.image_nonempty.1 (mem_collar_self.1 hs).1, fun t hts ht => ?_⟩
    exact PreAbstractSimplicialComplex.mem_faces_of_subset
      (K := collar K.toPreAbstractSimplicialComplex K.faces singleton id) hs
      (Finset.image_subset_image hts) (ht.image _)
  singleton_mem i := by
    refine mem_collar_self.2 ⟨by simp, by simpa using K.carrier_collarVertex_mem i,
      fun u v hu hv => ?_, fun σ hσ a ha => ?_⟩
    · simp only [Finset.image_singleton, Finset.mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) (by simp)
    · simp only [Finset.image_singleton, Finset.mem_singleton] at hσ ha
      exact Or.inl (by rw [ha, ← hσ, carrier_centre])

theorem mem_collarProduct {s : Finset (Fin K.collarVertices.card)} :
    s ∈ K.collarProduct.faces ↔ s.image K.collarVertex ∈
      (collar K.toPreAbstractSimplicialComplex K.faces singleton id).faces :=
  Iff.rfl

/-- Every simplex of the cylinder is a simplex of the numbered one. -/
theorem exists_image_collarVertex_eq {t : Finset (CollarVertex (Fin n) (Fin n))}
    (ht : t ∈ (collar K.toPreAbstractSimplicialComplex K.faces singleton id).faces) :
    ∃ s ∈ K.collarProduct.faces, s.image K.collarVertex = t := by
  have h : (Finset.univ.filter fun i => K.collarVertex i ∈ t).image K.collarVertex = t := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun ha => ?_⟩
    obtain ⟨i, rfl⟩ := K.exists_collarVertex_eq (PreAbstractSimplicialComplex.mem_faces_of_subset
      (mem_collar_self.1 ht).2.1 (Finset.subset_biUnion_of_mem carrier ha) a.carrier_nonempty)
    exact ⟨i, ha, rfl⟩
  exact ⟨_, K.mem_collarProduct.2 (h.symm ▸ ht), h⟩

/-- The coordinates on the numbered vertices read on all possible vertices. -/
noncomputable def collarExtend :
    (Fin K.collarVertices.card → ℝ) →ₗ[ℝ] (CollarVertex (Fin n) (Fin n) → ℝ) :=
  Fintype.linearCombination ℝ fun i => Pi.single (K.collarVertex i) 1

theorem collarExtend_apply (w : Fin K.collarVertices.card → ℝ)
    (i : Fin K.collarVertices.card) : K.collarExtend w (K.collarVertex i) = w i := by
  simp [collarExtend, Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply]

theorem exists_of_collarExtend_ne_zero {w : Fin K.collarVertices.card → ℝ}
    {a : CollarVertex (Fin n) (Fin n)} (h : K.collarExtend w a ≠ 0) :
    ∃ i, K.collarVertex i = a ∧ w i ≠ 0 := by
  by_cases ha : ∃ i, K.collarVertex i = a
  · obtain ⟨i, rfl⟩ := ha
    exact ⟨i, rfl, K.collarExtend_apply w i ▸ h⟩
  · refine absurd ?_ h
    simp [collarExtend, Fintype.linearCombination_apply, Finset.sum_apply,
      fun i => Ne.symm (not_exists.1 ha i)]

theorem collarExtend_nonneg {w : Fin K.collarVertices.card → ℝ} (hw : ∀ i, 0 ≤ w i)
    (a : CollarVertex (Fin n) (Fin n)) : 0 ≤ K.collarExtend w a := by
  by_contra h
  obtain ⟨i, rfl, -⟩ := K.exists_of_collarExtend_ne_zero (ne_of_lt (not_le.1 h))
  exact h ((K.collarExtend_apply w i).symm ▸ hw i)

theorem collarExtend_support {w : Fin K.collarVertices.card → ℝ}
    {s : Finset (Fin K.collarVertices.card)} (hs : s ∈ K.collarProduct.faces)
    (hw : ∀ i, i ∉ s → w i = 0) :
    collarSupport (K.collarExtend w) = ∅ ∨ collarSupport (K.collarExtend w) ∈
      (collar K.toPreAbstractSimplicialComplex K.faces singleton id).faces :=
  eq_empty_or_mem_of_subset (t := s.image K.collarVertex) (Or.inr hs) fun a ha => by
    obtain ⟨i, rfl, hi⟩ := K.exists_of_collarExtend_ne_zero (mem_collarSupport.1 ha)
    exact Finset.mem_image_of_mem _ (by_contra fun h => hi (hw i h))

/-- The level and the coordinates in `K` of a combination of the numbered vertices. -/
noncomputable def collarCoord :
    (Fin K.collarVertices.card → ℝ) →L[ℝ] ℝ × (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap ((collarHeight.prod collarPoint).comp K.collarExtend)

theorem collarCoord_single (i : Fin K.collarVertices.card) :
    K.collarCoord (Pi.single i 1) = ((K.collarVertex i).level, (K.collarVertex i).weight) := by
  have h : K.collarExtend (Pi.single i 1) = Pi.single (K.collarVertex i) 1 := by
    simp [collarExtend]
  simp [collarCoord, h, collarHeight_single, collarPoint_single]

/-- A simplex of the cylinder lies over the simplex of its carriers, between the levels zero and
one. -/
theorem mapsTo_collarCoord (s : Finset (Fin K.collarVertices.card)) :
    Set.MapsTo K.collarCoord (closedFace s)
      (Set.Icc 0 1 ×ˢ closedFace ((s.image K.collarVertex).biUnion carrier)) := by
  intro w hw
  have hn := K.collarExtend_nonneg hw.1.1
  have hsum : ∑ a, K.collarExtend w a = 1 := by
    rw [← hw.1.2]
    refine (Finset.sum_of_injOn K.collarVertex K.collarVertex.injective.injOn
      (fun _ _ => Finset.mem_univ _) (fun a _ ha => ?_)
      fun i _ => (K.collarExtend_apply w i).symm).symm
    by_contra h
    obtain ⟨i, rfl, -⟩ := K.exists_of_collarExtend_ne_zero h
    exact ha ⟨i, Finset.mem_coe.2 (Finset.mem_univ i), rfl⟩
  refine ⟨hsum ▸ collarHeight_mem_Icc hn, ⟨⟨collarPoint_nonneg hn, ?_⟩, fun v hv => ?_⟩⟩
  · exact (sum_collarPoint _).trans hsum
  · by_contra h
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 ((collarPoint_ne_zero_iff hn v).1 h)
    obtain ⟨i, rfl, hi⟩ := K.exists_of_collarExtend_ne_zero (mem_collarSupport.1 ha)
    exact hv (Finset.mem_biUnion.2
      ⟨_, Finset.mem_image_of_mem _ (by_contra fun hs => hi (hw.2 i hs)), hva⟩)

/-- The carriers of a simplex of the cylinder span a simplex of `K`. -/
theorem biUnion_carrier_mem {s : Finset (Fin K.collarVertices.card)}
    (hs : s ∈ K.collarProduct.faces) : (s.image K.collarVertex).biUnion carrier ∈ K.faces :=
  (mem_collar_self.1 hs).2.1

/-- The level and coordinates are injective on each simplex and its directions. -/
theorem eq_zero_of_collarCoord_eq_zero {s : Finset (Fin K.collarVertices.card)}
    (hs : s ∈ K.collarProduct.faces) {v : Fin K.collarVertices.card → ℝ}
    (hv : ∀ i, i ∉ s → v i = 0) (h : K.collarCoord v = 0) : v = 0 := by
  have hsub : K.collarCoord (v ⊔ 0) = K.collarCoord (-v ⊔ 0) := by
    rw [← sub_eq_zero, ← map_sub, ← h]
    congr 1
    funext i
    rcases le_total (v i) 0 with hi | hi <;> simp [hi]
  have key := collarPoint_injective (L := K.toPreAbstractSimplicialComplex)
    (K.collarExtend_nonneg (w := v ⊔ 0) fun i => le_sup_right)
    (K.collarExtend_nonneg (w := -v ⊔ 0) fun i => le_sup_right)
    (K.collarExtend_support hs fun i hi => by simp [hv i hi])
    (K.collarExtend_support hs fun i hi => by simp [hv i hi])
    (congrArg Prod.snd hsub) (congrArg Prod.fst hsub)
  funext i
  have hi := congrFun key (K.collarVertex i)
  rw [collarExtend_apply, collarExtend_apply] at hi
  rcases le_total (v i) 0 with h0 | h0 <;> simp [h0] at hi <;> simpa using hi

/-- The map from the realisation of the cylinder to the product. -/
noncomputable def collarMap (w : K.collarProduct.stdRealization) :
    Set.Icc (0 : ℝ) 1 × K.stdRealization :=
  (⟨(K.collarCoord w).1, by
    obtain ⟨s, -, hws⟩ := Set.mem_iUnion₂.1 w.2
    exact (K.mapsTo_collarCoord s hws).1⟩,
  ⟨(K.collarCoord w).2, by
    obtain ⟨s, hs, hws⟩ := Set.mem_iUnion₂.1 w.2
    exact closedFace_subset_realization K (K.biUnion_carrier_mem hs)
      (K.mapsTo_collarCoord s hws).2⟩)

theorem continuous_collarMap : Continuous K.collarMap :=
  ((continuous_fst.comp (K.collarCoord.continuous.comp continuous_subtype_val)).subtype_mk
    _).prodMk ((continuous_snd.comp
      (K.collarCoord.continuous.comp continuous_subtype_val)).subtype_mk _)

theorem bijective_collarMap : Function.Bijective K.collarMap := by
  refine ⟨fun w w' h => ?_, fun q => ?_⟩
  · obtain ⟨s, hs, hws⟩ := Set.mem_iUnion₂.1 w.2
    obtain ⟨s', hs', hws'⟩ := Set.mem_iUnion₂.1 w'.2
    have key := collarPoint_injective (L := K.toPreAbstractSimplicialComplex)
      (K.collarExtend_nonneg hws.1.1) (K.collarExtend_nonneg hws'.1.1)
      (K.collarExtend_support hs hws.2) (K.collarExtend_support hs' hws'.2)
      (congrArg (fun p => (p.2 : Fin n → ℝ)) h) (congrArg (fun p => (p.1 : ℝ)) h)
    refine Subtype.ext (funext fun i => ?_)
    rw [← K.collarExtend_apply w.1 i, key, K.collarExtend_apply]
  · obtain ⟨σ, hσ, hq⟩ := Set.mem_iUnion₂.1 q.2.2
    have hsum : ∑ v, (q.2 : Fin n → ℝ) v = 1 := hq.1.2
    obtain ⟨z, hz, hzL, hzp, hzh⟩ := exists_collarPoint_eq
      (L := K.toPreAbstractSimplicialComplex) (y := (q.2 : Fin n → ℝ)) hq.1.1
      (eq_empty_or_mem_of_subset (t := σ) (Or.inr hσ) fun v hv =>
        mem_of_mem_closedFace_of_ne_zero hq (Finset.mem_filter.1 hv).2)
      (h := (q.1 : ℝ)) ⟨q.1.2.1, hsum.symm ▸ q.1.2.2⟩
    have hz1 : ∑ a, z a = 1 := by rw [← sum_collarPoint, hzp, hsum]
    have hface := hzL.resolve_left fun h => zero_ne_one (α := ℝ)
      (Eq.trans (Finset.sum_eq_zero fun a _ => by_contra fun ha =>
        Finset.notMem_empty a (h ▸ mem_collarSupport.2 ha)).symm hz1)
    obtain ⟨s, hs, hsim⟩ := K.exists_image_collarVertex_eq hface
    have hext : K.collarExtend (fun i => z (K.collarVertex i)) = z := funext fun a => by
      by_cases ha : ∃ i, K.collarVertex i = a
      · obtain ⟨i, rfl⟩ := ha
        exact K.collarExtend_apply _ i
      · have hza : z a = 0 := by_contra fun h => ha (by
          obtain ⟨i, -, hi⟩ := Finset.mem_image.1
            ((hsim.symm ▸ mem_collarSupport.2 h : a ∈ s.image K.collarVertex))
          exact ⟨i, hi⟩)
        rw [hza]
        by_contra h
        exact ha ((K.exists_of_collarExtend_ne_zero h).imp fun _ => And.left)
    have hw : (fun i => z (K.collarVertex i)) ∈ closedFace s := by
      refine ⟨⟨fun i => hz _, ?_⟩, fun i hi => by_contra fun h => hi ?_⟩
      · rw [← hz1]
        refine Finset.sum_of_injOn K.collarVertex K.collarVertex.injective.injOn
          (fun _ _ => Finset.mem_univ _) (fun a _ ha => ?_) fun i _ => rfl
        by_contra h
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1
          ((hsim.symm ▸ mem_collarSupport.2 h : a ∈ s.image K.collarVertex))
        exact ha ⟨i, Finset.mem_coe.2 (Finset.mem_univ i), hi⟩
      · obtain ⟨j, hj, hji⟩ := Finset.mem_image.1
          ((hsim.symm ▸ mem_collarSupport.2 h : K.collarVertex i ∈ s.image K.collarVertex))
        exact K.collarVertex.injective hji ▸ hj
    refine ⟨⟨_, closedFace_subset_realization _ hs hw⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · show collarHeight (K.collarExtend _) = _
      rw [hext, hzh]
    · show collarPoint (K.collarExtend _) = _
      rw [hext, hzp]

/-- **The realisation of the cylinder is the product of the interval with that of `K`.** -/
noncomputable def collarHomeomorph :
    K.collarProduct.stdRealization ≃ₜ Set.Icc (0 : ℝ) 1 × K.stdRealization :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ K.bijective_collarMap)
    K.continuous_collarMap

end AbstractSimplicialComplex
