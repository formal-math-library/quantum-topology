/-
Curved derived neighbourhoods as sets of points above a height.
-/
import Canon.Lemmas.Supplements.RegularNeighbourhood.Centres
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.Join
import Canon.Topology.ThreeManifold.Moise.Proofs.Realisation
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.VertexMap

/-!
# Curved derived neighbourhoods as sets of points above a height

Let a space be triangulated, by any homeomorphism, and take the closed simplices of a second derived
subdivision that meet a finite subcomplex.  Another homeomorphism, which maps the first derived
subdivision onto the space, makes their union the set of the points of height at least one half over
the vertices in the subcomplex.

## Main results

* `Supplements.RegularNeighbourhood.mem_space_iff_of_subcomplex`: the subcomplex is full in the
  derived subdivision.
* `Supplements.RegularNeighbourhood.exists_weights_derived`
-/

noncomputable section

open ComparisonTheorems.RegularNeighbourhood Canon Geometry Geometry.SimplicialComplex Manifold3
open Published2.DerivedSubdivision Set Topology

namespace Supplements.RegularNeighbourhood

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K L : SimplicialComplex ℝ E} {c : Finset E → E}
  {s : Finset E} {x : E}

/-- The centre of a simplex lies in a subcomplex when the simplex does. -/
theorem centre_mem_space_iff (hc : IsCentreMap K c) (hL : L ≤ K) (hs : s ∈ K.faces) :
    c s ∈ L.space ↔ s ∈ L.faces := by
  refine ⟨fun h => ?_, fun h => L.convexHull_subset_space h (hc s hs).1⟩
  obtain ⟨t, ht, hst⟩ := mem_space_iff.1 h
  exact L.down_closed ht ((centre_mem_convexHull_iff hc hs (hL ht)).1 hst)
    (K.nonempty_of_mem_faces hs)

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {c d : Finset E → E} {x : E}

/-- A subcomplex is full in the derived subdivision: it contains each point all of whose vertices
there lie in it. -/
theorem mem_space_iff_of_subcomplex (hc : IsCentreMap K c) (hL : L ≤ K)
    (hx : x ∈ (derivedSubdivision K c hc).space) :
    x ∈ L.space ↔ ∀ v ∈ (coord (derivedSubdivision K c hc) x).support, v ∈ L.space := by
  constructor
  · intro h v hv
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 h
    exact L.convexHull_subset_space ht (centre_mem_convexHull hc (hL ht) hxt v hv)
  · intro h
    obtain ⟨⟨C, hne, hC, hch, hCx⟩, -, -⟩ := coord_spec hx
    obtain ⟨t, ht, hle⟩ := exists_top hne hch
    have htL := (centre_mem_space_iff hc hL (hC ht)).1 (h _ (hCx.superset (mem_image_of_mem c ht)))
    refine L.convexHull_subset_space htL (convexHull_min ?_ (convex_convexHull ℝ _)
      (mem_convexHull_support_coord hx))
    rw [hCx]
    rintro _ ⟨r, hr, rfl⟩
    exact (centre_mem_convexHull_iff hc (hC hr) (hC ht)).2 (hle r hr)

/-- The two kinds of barycentric coordinates agree. -/
theorem bary_eq_coord (hx : x ∈ K.space) (v : E) : bary K v x = coord K x v := by
  classical
  obtain ⟨hs, h1, h2⟩ := coord_spec hx
  have hz : ∀ v, v ∉ (coord K x).support → coord K x v = 0 := fun v hv =>
    Finsupp.notMem_support_iff.1 hv
  rw [coordSum_eq_sum hz] at h1
  rw [weightedSum_eq_sum hz] at h2
  have h := bary_eq hs (w := coord K x) (fun v _ => coord_nonneg K x v) h1 v
  rw [h2] at h
  rw [h]
  split_ifs with hv
  exacts [rfl, (hz v hv).symm]

/-- **Curved derived neighbourhoods.**  Let `L` be a finite subcomplex of a triangulation of a
space, and take the closed simplices of a second derived subdivision that meet `L`.  There is a
bijection of the first derived subdivision onto the space, continuous on each simplex, which maps
`L` onto its image under the triangulation, and for which the image of the union of these simplices
is the set of the points of height at least one half over the vertices in `L`. -/
theorem exists_weights_derived {M : Type*} [TopologicalSpace M] [Nonempty M] [T2Space M]
    [LocallyCompactSpace M] (T : SpaceTriangulation M E) (hL : L ≤ T.complex)
    (hLf : L.faces.Finite) (hc : IsCentreMap T.complex c)
    (hd : IsCentreMap (derivedSubdivision T.complex c hc) d) :
    ∃ f : E → M, BijOn f (derivedSubdivision T.complex c hc).space univ ∧
      (∀ s ∈ (derivedSubdivision T.complex c hc).faces, ContinuousOn f (convexHull ℝ (s : Set E))) ∧
      (∀ C : Set M, IsCompact C → {s ∈ (derivedSubdivision T.complex c hc).faces |
        (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite) ∧
      ∃ (W : Weights M E) (A : Finset E), W.faces = (derivedSubdivision T.complex c hc).faces ∧
        (∀ v, ∀ x ∈ (derivedSubdivision T.complex c hc).space,
          W.weight v (f x) = bary (derivedSubdivision T.complex c hc) v x) ∧
        {p | height W A p = 1} = T.homeo '' {x | x.1 ∈ L.space} ∧
        {p | 1 / 2 ≤ height W A p} = T.homeo '' {x | x.1 ∈
          ⋃ s ∈ {s ∈ (derivedSubdivision (derivedSubdivision T.complex c hc) d hd).faces |
            (convexHull ℝ (s : Set E) ∩ L.space).Nonempty}, convexHull ℝ (s : Set E)} := by
  classical
  set K := derivedSubdivision T.complex c hc
  have hKT : K.space = T.complex.space := space_derivedSubdivision hc
  have hsub : K.IsSubdivisionOf T.complex := isSubdivisionOf_derivedSubdivision hc
  obtain ⟨f, hbij, hcont, hfin, hf⟩ := T.exists_map
  have hfull : ∀ {x}, x ∈ K.space → (x ∈ L.space ↔ ∀ v ∈ (coord K x).support, v ∈ L.space) :=
    fun hx => mem_space_iff_of_subcomplex hc hL hx
  have hLK : L.space ⊆ K.space := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    exact hKT ▸ T.complex.convexHull_subset_space (hL ht) hxt
  have hX : ∀ x, weight K L.space x = 1 ↔ x ∈ L.space := fun x => by
    rw [ComparisonTheorems.RegularNeighbourhood.weight_eq_one_iff]
    exact ⟨fun h => (hfull h.1).2 h.2, fun h => ⟨hLK h, (hfull (hLK h)).1 h⟩⟩
  -- good centres, and the map that moves them to the given ones
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨e, he, -, heε⟩ := exists_isCentreMap_weight hd L.space hhalf
  have hm : ∀ {a b : Finset E → E} (ha : IsCentreMap K a) (hb : IsCentreMap K b),
      ∀ s ∈ K.faces, MapsTo (moveSpace ha b) (convexHull ℝ (s : Set E))
        (convexHull ℝ (s : Set E)) := fun ha hb s hs x hx => by
    rw [moveSpace, if_pos (K.convexHull_subset_space hs hx)]
    exact moveCentres_mem_convexHull ha hb hs hx
  have hmK : ∀ {a b : Finset E → E} (ha : IsCentreMap K a) (hb : IsCentreMap K b),
      MapsTo (moveSpace ha b) K.space K.space := fun ha hb x hx => by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact K.convexHull_subset_space hs (hm ha hb s hs hxs)
  have hmL : ∀ {a b : Finset E → E} (ha : IsCentreMap K a) (hb : IsCentreMap K b),
      MapsTo (moveSpace ha b) L.space L.space := fun ha hb x hx => by
    have hs := (coord_spec (hLK hx)).1
    have h := hm ha hb _ hs (mem_convexHull_support_coord (hLK hx))
    exact (hfull (K.convexHull_subset_space hs h)).2 fun v hv =>
      (hfull (hLK hx)).1 hx v (support_coord_subset hs h hv)
  have hbijm : BijOn (moveSpace he d) K.space K.space :=
    InvOn.bijOn ⟨fun x _ => moveSpace_moveSpace he hd x, fun x _ => moveSpace_moveSpace hd he x⟩
      (hmK he hd) (hmK hd he)
  have hg : BijOn (f ∘ moveSpace he d) K.space univ := (hKT ▸ hbij).comp hbijm
  have hgc : ∀ s ∈ K.faces, ContinuousOn (f ∘ moveSpace he d) (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hsub.2.1 s hs
    exact ((hcont t ht).mono hst).comp ((continuousOn_moveCentres (d := d) he hs).congr
      fun x hx => if_pos (K.convexHull_subset_space hs hx)) (hm he hd s hs)
  have hgf : ∀ C : Set M, IsCompact C → {s ∈ K.faces |
      ((f ∘ moveSpace he d) '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite := fun C hC => by
    refine (finite_meet_of_isSubdivisionOf hsub hfin hC).subset fun s hs => ⟨hs.1, hs.2.mono ?_⟩
    rw [image_comp]
    exact inter_subset_inter_left _ (image_mono (image_subset_iff.2 (hm he hd s hs.1)))
  obtain ⟨W, hW, hWb⟩ := exists_weights hg hgc hgf
  -- the height is the weight at the vertices in the subcomplex
  set A := hLf.toFinset.image c
  have hA : ∀ x ∈ K.space,
      height W A ((f ∘ moveSpace he d) x) = weight K L.space x := fun x hx => by
    have hvA : ∀ v ∈ (coord K x).support, v ∈ A ↔ v ∈ L.space := fun v hv => by
      obtain ⟨C, -, hC, -, hCx⟩ := (coord_spec hx).1
      obtain ⟨s, hs, rfl⟩ := hCx.subset hv
      rw [centre_mem_space_iff hc hL (hC hs), Finset.mem_image]
      refine ⟨fun ⟨t, ht, hts⟩ => ?_, fun h => ⟨s, hLf.mem_toFinset.2 h, rfl⟩⟩
      have ht' := hLf.mem_toFinset.1 ht
      exact injOn_centre hc (hL ht') (hC hs) hts ▸ ht'
    rw [height, weight_eq_sum,
      Finset.sum_congr rfl fun v _ => (hWb v x hx).trans (bary_eq_coord hx v),
      ← Finset.sum_subset (Finset.inter_subset_left : A ∩ (coord K x).support ⊆ A) fun v hv hv' =>
        Finsupp.notMem_support_iff.1 fun h => hv' (Finset.mem_inter.2 ⟨hv, h⟩), Finset.inter_comm,
      ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v hv => by simp only [indicator_apply, hvA v hv]
  have key : ∀ (S : Set E) (P : Set M), S ⊆ K.space →
      (∀ x ∈ K.space, (f ∘ moveSpace he d) x ∈ P ↔ moveSpace he d x ∈ S) →
      P = T.homeo '' {x | x.1 ∈ S} := fun S P hS h => by
    ext p
    obtain ⟨x, hx, rfl⟩ := hg.surjOn (mem_univ p)
    rw [h x hx]
    constructor
    · exact fun hxS => ⟨⟨_, hKT ▸ hS hxS⟩, hxS, (hf ⟨_, hKT ▸ hS hxS⟩).symm⟩
    · rintro ⟨y, hy, hyx⟩
      exact hbij.injOn y.2 (hKT ▸ hbijm.mapsTo hx) ((hf y).trans hyx) ▸ hy
  refine ⟨_, hg, hgc, hgf, W, A, hW, hWb, key _ _ hLK fun x hx => ?_, key _ _ ?_ fun x hx => ?_⟩
  · rw [mem_ofPred_eq, hA x hx, hX]
    refine ⟨fun h => hmL he hd h, fun h => ?_⟩
    rw [← moveSpace_moveSpace he hd x]
    exact hmL hd he h
  · refine iUnion₂_subset fun s hs => (space_derivedSubdivision hd) ▸
      (derivedSubdivision K d hd).convexHull_subset_space hs.1
  · have h : (f ∘ moveSpace he d) x ∈ {p | 1 / 2 ≤ height W A p} ↔
        x ∈ {x | 1 / 2 ≤ weight K L.space x} := by rw [mem_ofPred_eq, mem_ofPred_eq, hA x hx]
    rw [h, ← iUnion_derived_eq_superlevel he hX hhalf heε]
    refine ⟨fun h => moveSpace_mem_iUnion_derived he hd hX h, fun h => ?_⟩
    rw [← moveSpace_moveSpace he hd x]
    exact moveSpace_mem_iUnion_derived hd he hX h

end Supplements.RegularNeighbourhood
