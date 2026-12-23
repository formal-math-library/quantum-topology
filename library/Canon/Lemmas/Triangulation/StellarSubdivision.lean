import Canon.Triangulation.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Stellar subdivision of a maximal face

For a finite simplicial complex `K` on the vertices `0, …, N - 1` and a face `f` of `K` with at
least two vertices, the stellar subdivision of `K` at `f` is a complex on `N + 1` vertices: the
new vertex `N` is the centre, the faces of `K` that do not contain `f` are kept, and the centre
is joined to every proper subset of `f`. When `f` is a maximal face of `K`, the realisations of
the two complexes are homeomorphic: the map that sends the centre to the barycentre of `f` and is
linear on each simplex is a homeomorphism, with an explicit inverse.

## Main declarations

* `AbstractSimplicialComplex.stellar`: the stellar subdivision at a face.
* `AbstractSimplicialComplex.stellarHomeomorph`: the homeomorphism of the realisations, for a
  maximal face.
* `TriangulationB.stellar`: the triangulation of the same space by the subdivided complex.
-/

open Finset

namespace AbstractSimplicialComplex

variable {N : ℕ}

/-- A set of vertices without the last vertex is the image of its trace on the first `N`
vertices. -/
theorem map_filter_castSucc (u : Finset (Fin (N + 1))) (hv : Fin.last N ∉ u) :
    (univ.filter fun i : Fin N => i.castSucc ∈ u).map Fin.castSuccEmb = u := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [hv, Fin.castSucc_ne_last]
  · simp

/-- A set of vertices with the last vertex is that vertex added to the image of its trace on
the first `N` vertices. -/
theorem insert_map_filter_castSucc (u : Finset (Fin (N + 1))) (hv : Fin.last N ∈ u) :
    insert (Fin.last N) ((univ.filter fun i : Fin N => i.castSucc ∈ u).map Fin.castSuccEmb) =
      u := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [hv]
  · simp [Fin.castSucc_ne_last]

/-- The stellar subdivision of the complex `K` at its face `f`, a face with at least two
vertices. The vertices of `K` keep their numbers and the new vertex, the centre, is the last
one. The faces are the faces of `K` that do not contain `f`, and the sets made of the centre and
a proper subset of `f`. -/
def stellar (K : AbstractSimplicialComplex (Fin N)) (f : Finset (Fin N)) (hf : f ∈ K.faces)
    (h2 : 1 < f.card) : AbstractSimplicialComplex (Fin (N + 1)) where
  faces := {s | (∃ t ∈ K.faces, ¬ f ⊆ t ∧ s = t.map Fin.castSuccEmb) ∨
    ∃ t : Finset (Fin N), t ⊂ f ∧ s = insert (Fin.last N) (t.map Fin.castSuccEmb)}
  isRelLowerSet_faces := by
    rintro s (⟨t, ht, hft, rfl⟩ | ⟨t, htf, rfl⟩)
    · refine ⟨(K.isRelLowerSet_faces ht).1.map, fun u hu hne => ?_⟩
      have hv : Fin.last N ∉ u := fun h => by
        obtain ⟨i, -, hi⟩ := mem_map.1 (hu h)
        exact Fin.castSucc_ne_last i hi
      have hsub : (univ.filter fun i : Fin N => i.castSucc ∈ u) ⊆ t := fun i hi => by
        obtain ⟨i', hi', h⟩ := mem_map.1 (hu (mem_filter.1 hi).2)
        rwa [← Fin.castSuccEmb.injective h]
      refine Or.inl ⟨_, (K.isRelLowerSet_faces ht).2 hsub ?_, fun h => hft (h.trans hsub),
        (map_filter_castSucc u hv).symm⟩
      rw [← map_filter_castSucc u hv] at hne
      exact (map_nonempty).1 hne
    · refine ⟨insert_nonempty _ _, fun u hu hne => ?_⟩
      have hsub : (univ.filter fun i : Fin N => i.castSucc ∈ u) ⊆ t := fun i hi => by
        rcases mem_insert.1 (hu (mem_filter.1 hi).2) with h | h
        · exact absurd h (Fin.castSucc_ne_last i)
        · obtain ⟨i', hi', h⟩ := mem_map.1 h
          rwa [← Fin.castSuccEmb.injective h]
      by_cases hv : Fin.last N ∈ u
      · exact Or.inr ⟨_, lt_of_le_of_lt hsub htf, (insert_map_filter_castSucc u hv).symm⟩
      · refine Or.inl ⟨_, (K.isRelLowerSet_faces hf).2 (hsub.trans htf.subset) ?_,
          fun h => htf.not_subset (h.trans hsub), (map_filter_castSucc u hv).symm⟩
        rw [← map_filter_castSucc u hv] at hne
        exact (map_nonempty).1 hne
  singleton_mem j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact Or.inr ⟨∅, (Finset.empty_ssubset).2 (card_pos.1 (by omega)), by simp⟩
    · refine Or.inl ⟨{i}, K.singleton_mem i, fun h => ?_, by simp⟩
      have := card_le_card h
      rw [card_singleton] at this
      omega

/-- The faces of a stellar subdivision. -/
theorem mem_stellar {K : AbstractSimplicialComplex (Fin N)} {f : Finset (Fin N)}
    {hf : f ∈ K.faces} {h2 : 1 < f.card} {s : Finset (Fin (N + 1))} :
    s ∈ (K.stellar f hf h2).faces ↔ (∃ t ∈ K.faces, ¬ f ⊆ t ∧ s = t.map Fin.castSuccEmb) ∨
      ∃ t : Finset (Fin N), t ⊂ f ∧ s = insert (Fin.last N) (t.map Fin.castSuccEmb) :=
  Iff.rfl

/-- The map of realisations that undoes a stellar subdivision at `f`, in coordinates: the
weight of the centre is shared out equally among the vertices of `f`. -/
noncomputable def stellarMap (f : Finset (Fin N)) (x : Fin (N + 1) → ℝ) : Fin N → ℝ :=
  fun i => x i.castSucc + if i ∈ f then x (Fin.last N) / f.card else 0

/-- The inverse map, in coordinates: the least weight `m` of a point on the vertices of `f` is
taken off each of them, and the centre receives the weight `|f| m`. -/
noncomputable def stellarInv (f : Finset (Fin N)) (hne : f.Nonempty) (y : Fin N → ℝ) :
    Fin (N + 1) → ℝ :=
  Fin.snoc (fun i => y i - if i ∈ f then f.inf' hne y else 0) (f.card * f.inf' hne y)

/-- The map `stellarMap f` is continuous. -/
theorem continuous_stellarMap (f : Finset (Fin N)) : Continuous (stellarMap f) := by
  refine continuous_pi fun i => ?_
  unfold stellarMap
  split_ifs
  · exact (continuous_apply _).add ((continuous_apply _).div_const _)
  · exact (continuous_apply _).add continuous_const

/-- The map `stellarInv f hne` is continuous. -/
theorem continuous_stellarInv (f : Finset (Fin N)) (hne : f.Nonempty) :
    Continuous (stellarInv f hne) := by
  have hm : Continuous fun y : Fin N → ℝ => f.inf' hne y := by
    have := Continuous.finset_inf'_apply (s := f) (f := fun (i : Fin N) (y : Fin N → ℝ) => y i)
      hne fun i _ => continuous_apply i
    exact this
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [stellarInv, Fin.snoc_last]
    exact continuous_const.mul hm
  · simp only [stellarInv, Fin.snoc_castSucc]
    split_ifs
    · exact (continuous_apply i).sub hm
    · exact (continuous_apply i).sub continuous_const

/-- The map `stellarMap f` after the map `stellarInv f hne` is the identity. -/
theorem stellarMap_stellarInv (f : Finset (Fin N)) (hne : f.Nonempty) (y : Fin N → ℝ) :
    stellarMap f (stellarInv f hne y) = y := by
  have hc : (f.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 hne).ne'
  funext i
  simp only [stellarMap, stellarInv, Fin.snoc_castSucc, Fin.snoc_last]
  split_ifs
  · field_simp
    ring
  · ring

/-- The map `stellarInv f hne` after the map `stellarMap f` fixes every point `x` for which the
least of the coordinates `x i.castSucc`, with `i` in `f`, is zero. -/
theorem stellarInv_stellarMap (f : Finset (Fin N)) (hne : f.Nonempty) (x : Fin (N + 1) → ℝ)
    (h0 : f.inf' hne (fun i => x i.castSucc) = 0) : stellarInv f hne (stellarMap f x) = x := by
  have hc : (f.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 hne).ne'
  have hm : f.inf' hne (stellarMap f x) = x (Fin.last N) / f.card := by
    have h1 : f.inf' hne (stellarMap f x) =
        f.inf' hne fun i => x i.castSucc + x (Fin.last N) / f.card :=
      inf'_congr hne rfl fun i hi => by simp only [stellarMap, if_pos hi]
    rw [h1]
    apply le_antisymm
    · obtain ⟨i, hi, hi0⟩ := exists_mem_eq_inf' hne fun i => x i.castSucc
      refine (inf'_le _ hi).trans ?_
      rw [← hi0, h0, zero_add]
    · refine (le_inf'_iff hne _).2 fun i hi => ?_
      have := inf'_le (fun i => x i.castSucc) hi
      rw [h0] at this
      linarith
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [stellarInv, Fin.snoc_last, hm]
    field_simp
  · simp only [stellarInv, Fin.snoc_castSucc, hm]
    simp only [stellarMap]
    split_ifs <;> ring

section Realization

variable {K : AbstractSimplicialComplex (Fin N)} {f : Finset (Fin N)} {hf : f ∈ K.faces}
  {h2 : 1 < f.card}

/-- The map that undoes the subdivision sends the realisation of the subdivided complex into
that of `K`, and on it the least weight on the vertices of `f` is `0`. -/
theorem stellarMap_mem (hne : f.Nonempty) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ (K.stellar f hf h2).stdRealization) :
    stellarMap f x ∈ K.stdRealization ∧ f.inf' hne (fun i => x i.castSucc) = 0 := by
  have hc : (f.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 hne).ne'
  obtain ⟨s, hs, ⟨hx0, hx1⟩, hxs⟩ := Set.mem_iUnion₂.1 hx
  rw [Fin.sum_univ_castSucc] at hx1
  have hinf : ∀ i ∈ f, x i.castSucc = 0 → f.inf' hne (fun i => x i.castSucc) = 0 :=
    fun i hi h => le_antisymm (h ▸ inf'_le (fun i => x i.castSucc) hi)
      ((le_inf'_iff hne _).2 fun j _ => hx0 _)
  rcases hs with ⟨t, ht, hft, rfl⟩ | ⟨t, htf, rfl⟩
  · have hv : x (Fin.last N) = 0 := hxs _ fun h => by
      obtain ⟨i, -, hi⟩ := mem_map.1 h
      exact Fin.castSucc_ne_last i hi
    have hmap : stellarMap f x = fun i => x i.castSucc := by
      funext i
      simp [stellarMap, hv]
    refine ⟨Set.mem_iUnion₂.2 ⟨t, ht, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, ?_⟩
    · rw [hmap]; exact hx0 _
    · rw [hmap, ← hx1, hv, add_zero]
    · rw [hmap]
      exact hxs _ fun h => hi (by
        obtain ⟨i', hi', h'⟩ := mem_map.1 h
        rwa [← Fin.castSuccEmb.injective h'])
    · obtain ⟨i, hif, hit⟩ := not_subset.1 hft
      exact hinf i hif (hxs _ fun h => hit (by
        obtain ⟨i', hi', h'⟩ := mem_map.1 h
        rwa [← Fin.castSuccEmb.injective h']))
  · have hout : ∀ i, i ∉ t → x i.castSucc = 0 := fun i hi => hxs _ fun h => by
      rcases mem_insert.1 h with h | h
      · exact Fin.castSucc_ne_last i h
      · obtain ⟨i', hi', h'⟩ := mem_map.1 h
        exact hi (by rwa [← Fin.castSuccEmb.injective h'])
    refine ⟨Set.mem_iUnion₂.2 ⟨f, hf, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, ?_⟩
    · unfold stellarMap
      split_ifs
      · exact add_nonneg (hx0 _) (div_nonneg (hx0 _) (Nat.cast_nonneg _))
      · rw [add_zero]; exact hx0 _
    · simp only [stellarMap, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hc]
      exact hx1
    · simp only [stellarMap, if_neg hi, add_zero]
      exact hout i fun h => hi (htf.subset h)
    · obtain ⟨i, hif, hit⟩ := not_subset.1 htf.not_subset
      exact hinf i hif (hout i hit)

/-- The inverse map sends the realisation of `K` into that of the subdivided complex, when `f`
is a maximal face of `K`. -/
theorem stellarInv_mem (hne : f.Nonempty) (hmax : ∀ s ∈ K.faces, f ⊆ s → s = f)
    {y : Fin N → ℝ} (hy : y ∈ K.stdRealization) :
    stellarInv f hne y ∈ (K.stellar f hf h2).stdRealization := by
  obtain ⟨s, hs, ⟨hy0, hy1⟩, hys⟩ := Set.mem_iUnion₂.1 hy
  have hm0 : 0 ≤ f.inf' hne y := (le_inf'_iff hne _).2 fun i _ => hy0 i
  have hmle : ∀ i ∈ f, f.inf' hne y ≤ y i := fun i hi => inf'_le y hi
  have hsimplex : stellarInv f hne y ∈ stdSimplex ℝ (Fin (N + 1)) := by
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [stellarInv, Fin.snoc_last]
        exact mul_nonneg (Nat.cast_nonneg _) hm0
      · simp only [stellarInv, Fin.snoc_castSucc]
        split_ifs with hi
        · exact sub_nonneg.2 (hmle i hi)
        · rw [sub_zero]; exact hy0 i
    · rw [Fin.sum_univ_castSucc]
      simp only [stellarInv, Fin.snoc_last, Fin.snoc_castSucc, sum_sub_distrib, sum_ite_mem,
        univ_inter, sum_const, nsmul_eq_mul]
      rw [hy1]
      ring
  obtain ⟨i₀, hi₀, him⟩ := exists_mem_eq_inf' hne y
  by_cases hm : f.inf' hne y = 0
  · have hsupp : (univ.filter fun i => y i ≠ 0) ∈ K.faces := by
      refine (K.isRelLowerSet_faces hs).2 (fun i hi => ?_) ?_
      · by_contra his
        exact (mem_filter.1 hi).2 (hys i his)
      · by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have : ∑ i, y i = 0 := sum_eq_zero fun i _ => by
          by_contra hi
          have : i ∈ (univ.filter fun i => y i ≠ 0) := mem_filter.2 ⟨mem_univ i, hi⟩
          rw [hemp] at this
          exact absurd this (notMem_empty i)
        rw [hy1] at this
        exact one_ne_zero this
    refine Set.mem_iUnion₂.2 ⟨_, Or.inl ⟨_, hsupp, fun h => ?_, rfl⟩, hsimplex, fun j hj => ?_⟩
    · exact (mem_filter.1 (h hi₀)).2 (by rw [← him, hm])
    · revert hj
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro _
        simp only [stellarInv, Fin.snoc_last, hm, mul_zero]
      · intro hj
        have hyi : y i = 0 := by
          by_contra hi
          exact hj (mem_map.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩, rfl⟩)
        simp only [stellarInv, Fin.snoc_castSucc, hm, hyi, ite_self, sub_zero]
  · have hmpos : 0 < f.inf' hne y := lt_of_le_of_ne hm0 (Ne.symm hm)
    have hfs : f ⊆ s := fun i hi => by
      by_contra his
      have := hmle i hi
      rw [hys i his] at this
      exact absurd hmpos (not_lt.2 this)
    have hsf : s = f := hmax s hs hfs
    refine Set.mem_iUnion₂.2 ⟨_, Or.inr ⟨f.filter fun i => y i ≠ f.inf' hne y, ?_, rfl⟩, hsimplex,
      fun j hj => ?_⟩
    · refine ⟨filter_subset _ _, fun h => ?_⟩
      exact (mem_filter.1 (h hi₀)).2 him.symm
    · revert hj
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro hj
        exact absurd (mem_insert_self _ _) hj
      · intro hj
        simp only [stellarInv, Fin.snoc_castSucc]
        by_cases hi : i ∈ f
        · rw [if_pos hi, sub_eq_zero]
          by_contra hne'
          exact hj (mem_insert_of_mem (mem_map.2 ⟨i, mem_filter.2 ⟨hi, hne'⟩, rfl⟩))
        · rw [if_neg hi, sub_zero]
          exact hys i (hsf ▸ hi)

end Realization

/-- The realisation of the stellar subdivision of `K` at a maximal face `f` is homeomorphic to
the realisation of `K`: the centre goes to the barycentre of `f`. -/
noncomputable def stellarHomeomorph (K : AbstractSimplicialComplex (Fin N)) (f : Finset (Fin N))
    (hf : f ∈ K.faces) (h2 : 1 < f.card) (hmax : ∀ s ∈ K.faces, f ⊆ s → s = f) :
    (K.stellar f hf h2).stdRealization ≃ₜ K.stdRealization :=
  have hne : f.Nonempty := card_pos.1 (by omega)
  { toFun := fun x => ⟨stellarMap f x, (stellarMap_mem hne x.2).1⟩
    invFun := fun y => ⟨stellarInv f hne y, stellarInv_mem hne hmax y.2⟩
    left_inv := fun x => Subtype.ext (stellarInv_stellarMap f hne _ (stellarMap_mem hne x.2).2)
    right_inv := fun y => Subtype.ext (stellarMap_stellarInv f hne _)
    continuous_toFun := ((continuous_stellarMap f).comp continuous_subtype_val).subtype_mk _
    continuous_invFun :=
      ((continuous_stellarInv f hne).comp continuous_subtype_val).subtype_mk _ }

end AbstractSimplicialComplex

/-- The triangulation of the same space by the stellar subdivision of the complex of `T` at a
maximal face `f`. -/
noncomputable def TriangulationB.stellar {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (f : Finset (Fin T.numVertices)) (hf : f ∈ T.complex.faces) (h2 : 1 < f.card)
    (hmax : ∀ s ∈ T.complex.faces, f ⊆ s → s = f) : TriangulationB X :=
  .ofHomeomorph (T.complex.stellar f hf h2)
    ((T.complex.stellarHomeomorph f hf h2 hmax).trans T.toHomeomorph)
