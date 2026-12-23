import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.SmoothSubdivision

/-!
# Subdivisions with small stars about full subcomplexes

Subcomplexes of a triangulation stay full subcomplexes of a smooth subdivision so fine that the
simplices meeting each of them lie in a given neighbourhood of it.

## Main results

* `Canon.SmoothTriangulation.exists_neighbourhood_subdivision`
* `Canon.SmoothTriangulation.exists_neighbourhood_subdivision_trans`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold

namespace Canon

/-- If the points of one set of vertices lie in the subcomplex on another, so do the vertices. -/
theorem Triangulation.subset_of_simplex_subset {M : Type*} [TopologicalSpace M]
    (T : Triangulation M) {A B : Finset (Fin T.numVertices)} (h : T.simplex A ⊆ T.simplex B) :
    A ⊆ B := by
  intro v hv
  have hv' : (Pi.single v 1 : Fin T.numVertices → ℝ) ∈ closedSimplex ({v} : Finset _) :=
    ⟨single_mem_stdSimplex ℝ v, fun w hw => by simp [Finset.mem_singleton.not.1 hw]⟩
  let x : geometricRealization T.complex :=
    ⟨_, mem_iUnion₂.2 ⟨_, T.complex.singleton_mem v, hv'⟩⟩
  obtain ⟨y, hy, hxy⟩ := h ⟨x, closedSimplex_mono (Finset.singleton_subset_iff.2 hv) hv', rfl⟩
  by_contra hnot
  have h1 := hy.2 v hnot
  rw [T.homeo.injective hxy] at h1
  simp [x] at h1

/-- A cellular subdivision of a cellular subdivision is one of the first structure. -/
def CellularSubdivision.trans {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]
    (X₁ : CellularSubdivision X) (X₂ : @CellularSubdivision X _ X₁.cw) : CellularSubdivision X where
  cw := @CellularSubdivision.cw X _ X₁.cw X₂
  finite := @CellularSubdivision.finite X _ X₁.cw X₂
  exists_openCell_subset k b := by
    obtain ⟨a, ha⟩ := @CellularSubdivision.exists_openCell_subset X _ X₁.cw X₂ k b
    obtain ⟨c, hc⟩ := X₁.exists_openCell_subset a.1 a.2
    exact ⟨c, ha.trans hc⟩

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [T2Space M] [CWComplex (univ : Set M)] (T : SmoothTriangulation n M)

/-- Subcomplexes are carried to full subcomplexes of a smooth subdivision, with full union in
which each simplex lies in one of them, and each simplex which meets one of them lies in a given
open neighbourhood of it. -/
theorem exists_neighbourhood_subdivision (hT : T.IsCellStructure) {β : Type*} [Fintype β]
    (Q : β → Finset (Fin T.numVertices)) (O : β → Set M) (hO : ∀ b, IsOpen (O b))
    (hQO : ∀ b, T.simplex (Q b) ⊆ O b) :
    ∃ (T' : SmoothTriangulation n M) (X' : CellularSubdivision M)
      (p : Fin T'.numVertices → Fin T.numVertices → ℝ) (Q' : β → Finset (Fin T'.numVertices)),
      (letI := X'.cw; T'.IsBarycentricCellStructure) ∧
      (∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
        (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
          T'.homeo x = T.homeo y) ∧
      (∀ b, T'.simplex (Q' b) = T.simplex (Q b)) ∧
      T'.simplex (Finset.univ.biUnion Q') = (⋃ b, T'.simplex (Q' b)) ∧
      (∀ t ∈ T'.complex.faces, t ⊆ Finset.univ.biUnion Q' → ∃ b, t ⊆ Q' b) ∧
      ∀ b, ∀ t ∈ T'.complex.faces, (T'.simplex t ∩ T'.simplex (Q' b)).Nonempty →
        T'.simplex t ⊆ O b := by
  classical
  let K : β → Set (Fin T.numVertices → ℝ) := fun b =>
    geometricRealization T.complex ∩ closedSimplex (Q b)
  have hrc : IsCompact (geometricRealization T.complex) := (Set.toFinite _).isCompact_biUnion
    fun s _ => (isCompact_stdSimplex ℝ _).of_isClosed_subset (isClosed_closedSimplex s)
      fun x hx => hx.1
  have hsmall : ∀ b, ∀ᶠ ε in 𝓝[>] (0 : ℝ), thickening ε (K b) ⊆
      (Subtype.val '' (T.homeo ⁻¹' (O b)ᶜ))ᶜ := fun b => by
    have hZ : IsClosed (Subtype.val '' (T.homeo ⁻¹' (O b)ᶜ)) :=
      hrc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
        ((hO b).isClosed_compl.preimage T.homeo.continuous)
    have hKZ : K b ⊆ (Subtype.val '' (T.homeo ⁻¹' (O b)ᶜ))ᶜ := by
      rintro _ hx ⟨y, hy, rfl⟩
      exact hy (hQO b ⟨y, hx.2, rfl⟩)
    obtain ⟨δ, hδ, hδK⟩ :=
      (hrc.inter_right (isClosed_closedSimplex _)).exists_thickening_subset_open
        hZ.isOpen_compl hKZ
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε hε
    exact (thickening_mono (le_of_lt hε) _).trans hδK
  obtain ⟨ε, hεK, hε⟩ := ((eventually_all.2 hsmall).and self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hε
  let S : β → Finset (Finset (Fin T.numVertices → ℝ)) := fun b =>
    (Finset.univ.filter fun t => t ∈ T.complex.faces ∧ t ⊆ Q b).image fun t => t.map unitVertex
  obtain ⟨T', X', p, hbar, hp, hmesh, hQ'⟩ :=
    T.exists_fine_smooth_subdivision hT (Finset.univ.biUnion S) (half_pos hε)
  have hS : ∀ (b) (y : geometricRealization T.complex),
      (y : Fin T.numVertices → ℝ) ∈ ⋃ e ∈ S b, convexHull ℝ (e : Set _) ↔
        (y : Fin T.numVertices → ℝ) ∈ closedSimplex (Q b) := fun b y => by
    constructor
    · intro hy
      obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
      rw [convexHull_map_unitVertex] at hye
      exact closedSimplex_mono (Finset.mem_filter.1 ht).2.2 hye
    · intro hy
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
      obtain ⟨r, hrs, hrne, hyr⟩ := exists_subset_mem_openSimplex hys
      refine mem_iUnion₂.2 ⟨_, Finset.mem_image.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (T.complex.isRelLowerSet_faces hs).2 hrs hrne, fun v hv =>
          by_contra fun hn => (hyr.2 v hv).ne' (hy.2 v hn)⟩, rfl⟩, ?_⟩
      rw [convexHull_map_unitVertex]
      exact hyr.1
  choose Q' hQi using fun b => hQ' (S b) (Finset.subset_biUnion_of_mem S (Finset.mem_univ b))
  have hset : ∀ b, T'.simplex (Q' b) = T.simplex (Q b) := fun b => by
    rw [hQi b]
    exact congrArg (Set.image T.homeo) (Set.ext fun y => hS b y)
  obtain ⟨Qall, hall⟩ := hQ' _ subset_rfl
  have hunion : T'.simplex Qall = ⋃ b, T'.simplex (Q' b) := by
    simp only [hall, hQi, Finset.set_biUnion_biUnion, preimage_iUnion, image_iUnion,
      Finset.mem_univ, iUnion_true]
  have hsimplex : T'.simplex (Finset.univ.biUnion Q') = ⋃ b, T'.simplex (Q' b) :=
    subset_antisymm ((image_mono (preimage_mono (closedSimplex_mono (Finset.biUnion_subset.2
        fun b _ => T'.subset_of_simplex_subset
          ((subset_iUnion (fun b => T'.simplex (Q' b)) b).trans hunion.superset))))).trans
      hunion.subset) (iUnion_subset fun b => image_mono (preimage_mono (closedSimplex_mono
        (Finset.subset_biUnion_of_mem Q' (Finset.mem_univ b)))))
  refine ⟨T', X', p, Q', hbar, hp, hset, hsimplex, fun t ht hsub => ?_, ?_⟩
  · -- the barycentre of a face in the union lies in one of the subcomplexes
    have hb := simplexBarycentre_mem_openSimplex (T'.complex.isRelLowerSet_faces ht).1
    let x : geometricRealization T'.complex := ⟨_, mem_iUnion₂.2 ⟨t, ht, hb.1⟩⟩
    obtain ⟨b, y, hy, hxy⟩ :=
      mem_iUnion.1 (hsimplex.subset ⟨x, closedSimplex_mono hsub hb.1, rfl⟩)
    refine ⟨b, fun v hv => by_contra fun hn => (hb.2 v hv).ne' ?_⟩
    rw [T'.homeo.injective hxy] at hy
    exact hy.2 v hn
  rintro b t ht ⟨_, ⟨x, hx, rfl⟩, hxb⟩ _ ⟨x', hx', rfl⟩
  rw [hset] at hxb
  obtain ⟨y, hy, hxy⟩ := hp x
  obtain ⟨y', hy', hxy'⟩ := hp x'
  obtain ⟨y₀, hy₀, hxy₀⟩ := hxb
  obtain rfl : y₀ = y := T.homeo.injective (hxy₀.trans hxy)
  -- both points are within the mesh of every vertex of the simplex
  have hnear : ∀ z : geometricRealization T'.complex,
      (z : Fin T'.numVertices → ℝ) ∈ closedSimplex t →
        ∀ v ∈ t, dist (∑ w, (z : Fin T'.numVertices → ℝ) w • p w) (p v) ≤ ε / 2 :=
    fun z hz v hv => by
    have hsum : ∑ w ∈ t, (z : Fin T'.numVertices → ℝ) w = 1 :=
      (Finset.sum_subset (Finset.subset_univ t) fun w _ hw => hz.2 w hw).trans hz.1.2
    rw [← Finset.sum_subset (Finset.subset_univ t) fun w _ hw => by simp [hz.2 w hw]]
    exact mem_closedBall.1 ((convex_closedBall (p v) (ε / 2)).sum_mem (fun w _ => hz.1.1 w) hsum
      fun w hw => mem_closedBall.2 (hmesh t ht w hw v hv))
  obtain ⟨v, hv⟩ := (T'.complex.isRelLowerSet_faces ht).1
  have hdist : dist (y' : Fin T.numVertices → ℝ) y₀ ≤ ε / 2 := by
    rw [hy', hy, ← Finset.sum_subset (Finset.subset_univ t) fun w _ hw => by
      simp [hx'.2 w hw]]
    refine mem_closedBall.1 ((convex_closedBall _ _).sum_mem (fun w _ => hx'.1.1 w)
      ((Finset.sum_subset (Finset.subset_univ t) fun w _ hw => hx'.2 w hw).trans hx'.1.2)
      fun w hw => mem_closedBall.2 ?_)
    rw [dist_comm]
    exact hnear x hx w hw
  rw [hxy']
  by_contra hout
  exact hεK b (mem_thickening_iff.2
    ⟨y₀, ⟨y₀.2, hy₀⟩, hdist.trans_lt (half_lt_self hε)⟩) ⟨y', hout, rfl⟩

/-- The same in a smooth subdivision, the finer one subdividing the given triangulation. -/
theorem exists_neighbourhood_subdivision_trans {T₁ : SmoothTriangulation n M}
    (X₁ : CellularSubdivision M) (h₁ : letI := X₁.cw; T₁.IsBarycentricCellStructure)
    {p₁ : Fin T₁.numVertices → Fin T.numVertices → ℝ}
    (hp₁ : ∀ x : geometricRealization T₁.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T₁.numVertices → ℝ) v • p₁ v ∧
        T₁.homeo x = T.homeo y) {β : Type*} [Fintype β]
    (Q : β → Finset (Fin T₁.numVertices)) (O : β → Set M) (hO : ∀ b, IsOpen (O b))
    (hQO : ∀ b, T₁.simplex (Q b) ⊆ O b) :
    ∃ (T' : SmoothTriangulation n M) (X' : CellularSubdivision M)
      (p : Fin T'.numVertices → Fin T.numVertices → ℝ) (Q' : β → Finset (Fin T'.numVertices)),
      (letI := X'.cw; T'.IsBarycentricCellStructure) ∧
      (∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
        (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
          T'.homeo x = T.homeo y) ∧
      (∀ b, T'.simplex (Q' b) = T₁.simplex (Q b)) ∧
      T'.simplex (Finset.univ.biUnion Q') = (⋃ b, T'.simplex (Q' b)) ∧
      (∀ t ∈ T'.complex.faces, t ⊆ Finset.univ.biUnion Q' → ∃ b, t ⊆ Q' b) ∧
      ∀ b, ∀ t ∈ T'.complex.faces, (T'.simplex t ∩ T'.simplex (Q' b)).Nonempty →
        T'.simplex t ⊆ O b := by
  obtain ⟨T', X₂, q, Q', hbar, hq, hset, hunion, hface, hstar⟩ :=
    @exists_neighbourhood_subdivision n M _ _ _ _ X₁.cw T₁ h₁.1 β _ Q O hO hQO
  refine ⟨T', X₁.trans X₂, fun v => ∑ w, q v w • p₁ w, Q', hbar, fun x => ?_, hset, hunion,
    hface, hstar⟩
  obtain ⟨y, hy, hxy⟩ := hq x
  obtain ⟨z, hz, hyz⟩ := hp₁ y
  refine ⟨z, ?_, hxy.trans hyz⟩
  simp only [hz, hy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

end SmoothTriangulation

end Canon

end
