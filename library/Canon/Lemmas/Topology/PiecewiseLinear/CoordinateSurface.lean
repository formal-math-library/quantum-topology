/-
The boundary of the unit tetrahedron and one of its facets as surfaces in four-space.
-/
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryManifold
import Canon.Lemmas.SimplicialComplex.SquareCircle
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame

/-!
# Surfaces spanned by basis vectors of `ℝ⁴`

Two complexes on the four basis vectors of `ℝ⁴`: the boundary of the tetrahedron, the points with
nonnegative coordinates of sum `1` one of which vanishes, and its facet `x 3 = 0`.  They are
combinatorial surfaces without singular edges, the first closed and the second with the edges of
the triangle as boundary.

* `Geometry.SimplicialComplex.CoordinateSurface.realised`: complexes on the basis vectors.
* `Geometry.SimplicialComplex.CoordinateSurface.tetraFaces`,
  `Geometry.SimplicialComplex.CoordinateSurface.facetFaces`: the two abstract complexes.
* `Geometry.SimplicialComplex.CoordinateSurface.regionOrientation`,
  `Geometry.SimplicialComplex.CoordinateSurface.frame`: an orientation of the regions and a frame.
-/

noncomputable section

namespace Geometry.SimplicialComplex.CoordinateSurface

open Set

/-- A basis vector of `ℝ⁴`. -/
def basis (i : Fin 4) : Fin 4 → ℝ :=
  Pi.single i 1

theorem basis_injective : Function.Injective basis :=
  single_one_injective'

/-- Finitely supported functions on four indices as points of `ℝ⁴`. -/
def coords : (Fin 4 →₀ ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 4)

theorem coords_single (i : Fin 4) : coords (Finsupp.single i 1) = basis i := by
  ext j
  show Finsupp.single i (1 : ℝ) j = _
  simp [basis, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The complex on the basis vectors of `ℝ⁴` with the faces of `P`. -/
def realised (P : PreAbstractSimplicialComplex (Fin 4)) : SimplicialComplex ℝ (Fin 4 → ℝ) :=
  (onFinsupp (𝕜 := ℝ) P).imageOfInjOn coords.toLinearMap coords.injective.injOn

theorem isImage_realised (P : PreAbstractSimplicialComplex (Fin 4)) :
    IsImage coords (onFinsupp (𝕜 := ℝ) P) (realised P) := by
  ext s
  rfl

theorem mem_faces_iff {P : PreAbstractSimplicialComplex (Fin 4)} {s : Finset (Fin 4 → ℝ)} :
    s ∈ (realised P).faces ↔ ∃ u ∈ P.faces, u.image basis = s := by
  have e : ∀ u : Finset (Fin 4),
      (u.image fun i => Finsupp.single i (1 : ℝ)).image coords = u.image basis := fun u => by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => coords_single i
  rw [isImage_realised P]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    exact ⟨u, hu, (e u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (image_single_mem_faces_onFinsupp P u).2 hu, e u⟩

theorem image_basis_mem_faces_iff {P : PreAbstractSimplicialComplex (Fin 4)}
    {u : Finset (Fin 4)} : u.image basis ∈ (realised P).faces ↔ u ∈ P.faces :=
  mem_faces_iff.trans ⟨fun ⟨_, hv, e⟩ => Finset.image_injective basis_injective e ▸ hv,
    fun h => ⟨u, h, rfl⟩⟩

theorem finite_faces (P : PreAbstractSimplicialComplex (Fin 4)) : (realised P).faces.Finite :=
  (isImage_realised P).finite_faces (finite_faces_onFinsupp P)

/-- The points of the polyhedron: nonnegative coordinates of sum `1` on a face. -/
theorem mem_space_iff {P : PreAbstractSimplicialComplex (Fin 4)} {y : Fin 4 → ℝ} :
    y ∈ (realised P).space ↔
      (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ (Finset.univ.filter fun i => y i ≠ 0) ∈ P.faces := by
  rw [(isImage_realised P).space_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, hs⟩ := (mem_space_onFinsupp_iff_sum P x).1 hx
    refine ⟨h0, h1, ?_⟩
    convert hs using 1
    ext i
    simp [coords]
  · rintro ⟨h0, h1, hs⟩
    refine ⟨coords.symm y, (mem_space_onFinsupp_iff_sum P _).2 ⟨h0, h1, ?_⟩,
      coords.apply_symm_apply y⟩
    convert hs using 1
    ext i
    simp [coords, Finsupp.linearEquivFunOnFinite]

/-- The proper subsets of four vertices: the boundary of the tetrahedron. -/
abbrev tetraFaces : PreAbstractSimplicialComplex (Fin 4) :=
  properFaces 3

/-- The sets without the vertex `3`: a facet. -/
def facetFaces : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ 3 ∉ s}
  isRelLowerSet_faces := fun {_} hs => ⟨hs.1, fun _ hts ht => ⟨ht, fun h => hs.2 (hts h)⟩⟩

theorem mem_tetraFaces {u : Finset (Fin 4)} :
    u ∈ tetraFaces.faces ↔ u.Nonempty ∧ u ≠ Finset.univ :=
  Iff.rfl

theorem mem_facetFaces {u : Finset (Fin 4)} : u ∈ facetFaces.faces ↔ u.Nonempty ∧ 3 ∉ u :=
  Iff.rfl

theorem mem_space_tetra {y : Fin 4 → ℝ} :
    y ∈ (realised tetraFaces).space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ i, y i = 0 := by
  rw [mem_space_iff]
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  have hne : (Finset.univ.filter fun i => y i ≠ 0).Nonempty := by
    by_contra h
    simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies, ne_eq, not_not] at h
    simp [h] at h1
  rw [mem_tetraFaces, and_iff_right hne, ne_eq, Finset.filter_eq_self]
  simp

theorem mem_space_facet {y : Fin 4 → ℝ} :
    y ∈ (realised facetFaces).space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ y 3 = 0 := by
  rw [mem_space_iff]
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  have hne : (Finset.univ.filter fun i => y i ≠ 0).Nonempty := by
    by_contra h
    simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies, ne_eq, not_not] at h
    simp [h] at h1
  rw [mem_facetFaces, and_iff_right hne]
  simp

theorem isCombinatorialManifold_tetra :
    (realised tetraFaces).IsCombinatorialManifoldWithBoundary 2 := by
  refine (isImage_realised tetraFaces).isCombinatorialManifoldWithBoundary ?_
  obtain ⟨hf, hl⟩ := stdSimplexBoundary.isCombinatorialManifold 1
  exact ⟨hf, fun v hv => Or.inl (hl v hv)⟩

/-- The two other vertices of the facet. -/
def others : Fin 4 → Fin 2 → Fin 4
  | 0 => ![1, 2]
  | 1 => ![2, 0]
  | _ => ![0, 1]

theorem isCombinatorialManifold_facet :
    (realised facetFaces).IsCombinatorialManifoldWithBoundary 2 := by
  refine (isImage_realised facetFaces).isCombinatorialManifoldWithBoundary
    ⟨finite_faces_onFinsupp _, fun v hv => Or.inr ?_⟩
  obtain ⟨i, hi, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  have hi3 : i ≠ 3 := fun h => hi.2 (by simp [h])
  have hinj : Function.Injective (others i) :=
    (show ∀ j : Fin 4, j ≠ 3 → Function.Injective (others j) by decide) i hi3
  rw [link_single_onFinsupp facetFaces ((⊤ : PreAbstractSimplicialComplex (Fin 2)).map (others i))
    i fun u => ?_]
  · exact nonempty_plEquiv_onFinsupp_map ⊤ hinj
  · have key : ∀ j : Fin 4, j ≠ 3 → ∀ w : Finset (Fin 4),
        (∃ q : Finset (Fin 2), q.Nonempty ∧ q.image (others j) = w) ↔
          (w.Nonempty ∧ 3 ∉ w) ∧ Disjoint {j} w ∧ ({j} ∪ w).Nonempty ∧ 3 ∉ {j} ∪ w := by
      decide +kernel
    refine Iff.trans ?_ (key i hi3 u)
    show u ∈ (fun q : Finset (Fin 2) => q.image (others i)) '' _ ↔ _
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, e⟩, fun ⟨q, hq, e⟩ => ⟨q, hq, e⟩⟩

/-- A triangle lies in a complex with four vertices, so an edge lies in at most two. -/
theorem not_isSingularEdge (P : PreAbstractSimplicialComplex (Fin 4)) (w x : Fin 4 → ℝ) :
    ¬(realised P).IsSingularEdge w x := by
  rintro ⟨hwx, h3⟩
  obtain ⟨t, ht, -, hw, hx⟩ := Set.encard_ne_zero.1 (fun h0 : Set.encard {t | t ∈ (realised P).faces ∧
    t.card = 3 ∧ w ∈ t ∧ x ∈ t} = 0 => by rw [h0] at h3; exact absurd h3 (by simp))
  obtain ⟨u, -, rfl⟩ := mem_faces_iff.1 ht
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
  have hab : a ≠ b := fun h => hwx (congrArg basis h)
  have hsub : {t | t ∈ (realised P).faces ∧ t.card = 3 ∧ basis a ∈ t ∧ basis b ∈ t} ⊆
      ↑((Finset.univ.filter fun u : Finset (Fin 4) => u.card = 3 ∧ a ∈ u ∧ b ∈ u).image
        fun u => u.image basis) := by
    rintro t ⟨ht, hc, ha, hb⟩
    obtain ⟨v, -, rfl⟩ := mem_faces_iff.1 ht
    rw [Finset.card_image_of_injective _ basis_injective] at hc
    simp only [Finset.mem_image, basis_injective.eq_iff, exists_eq_right] at ha hb
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, ha, hb⟩, rfl⟩)
  have h := Nat.ofNat_le_cast.1 (h3.trans ((Set.encard_le_encard hsub).trans
    (le_of_eq (Set.encard_coe_eq_coe_finsetCard _))))
  have h2 : ∀ a b : Fin 4, a ≠ b →
      (Finset.univ.filter fun u : Finset (Fin 4) => u.card = 3 ∧ a ∈ u ∧ b ∈ u).card ≤ 2 := by
    decide +kernel
  have := (Finset.card_image_le (f := fun u : Finset (Fin 4) => u.image basis)
    (s := Finset.univ.filter fun u : Finset (Fin 4) => u.card = 3 ∧ a ∈ u ∧ b ∈ u)).trans
      (h2 a b hab)
  omega

/-- A listing of three indices, completed by the missing one. -/
def completed (u : Fin 3 → Fin 4) : Fin 4 → Fin 4 :=
  ![u 0, u 1, u 2, 2 - u 0 - u 1 - u 2]

/-- Its sign: the product of the signs of the differences. -/
def listingSign (u : Fin 3 → Fin 4) : ℤ :=
  if Function.Injective u then
    ∏ p : Fin 4 × Fin 4, if p.1 < p.2 then (if completed u p.1 < completed u p.2 then 1 else -1)
      else 1
  else 0

theorem listingSign_eq_one_or : ∀ u : Fin 3 → Fin 4, Function.Injective u →
    listingSign u = 1 ∨ listingSign u = -1 := by
  decide +kernel

theorem listingSign_comp : ∀ (u : Fin 3 → Fin 4) (π : Equiv.Perm (Fin 3)),
    listingSign (u ∘ π) = (Equiv.Perm.sign π : ℤ) * listingSign u := by
  decide +kernel

theorem listingSign_opposite : ∀ a b x y : Fin 4, a ≠ b → Function.Injective ![a, x, y] →
    Function.Injective ![b, x, y] → listingSign ![a, x, y] = -listingSign ![b, x, y] := by
  decide +kernel

theorem exists_comp_of_isOrderedFace {P : PreAbstractSimplicialComplex (Fin 4)}
    {v : Fin 3 → Fin 4 → ℝ} (hv : (realised P).IsOrderedFace v) :
    ∃ u : Fin 3 → Fin 4, Function.Injective u ∧ basis ∘ u = v := by
  obtain ⟨s, -, hs⟩ := mem_faces_iff.1 hv.2
  have : ∀ a, ∃ i, basis i = v a := fun a => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ a))
    exact ⟨i, hi⟩
  choose u hu using this
  exact ⟨u, fun a b h => hv.1 (by rw [← hu a, ← hu b, h]), funext hu⟩

open Classical in
/-- The orientation of the regions as the boundary of the tetrahedron. -/
def regionOrientation (P : PreAbstractSimplicialComplex (Fin 4)) :
    (realised P).RegionOrientation where
  toFun v := if (realised P).IsOrderedFace v then
    Function.extend (fun u => basis ∘ u) listingSign 0 v else 0
  toFun_eq_zero _ h := if_neg h
  toFun_eq_one_or v h := by
    obtain ⟨u, hu, rfl⟩ := exists_comp_of_isOrderedFace h
    rw [if_pos h, (basis_injective.comp_left).extend_apply]
    exact listingSign_eq_one_or u hu
  toFun_comp_perm v π := by
    have himg : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
      rw [← Finset.image_image]; simp
    have hiff : (realised P).IsOrderedFace (v ∘ π) ↔ (realised P).IsOrderedFace v :=
      and_congr ⟨fun h => by simpa [Function.comp_assoc] using h.comp π.symm.injective,
        fun h => h.comp π.injective⟩ (by rw [himg])
    by_cases h : (realised P).IsOrderedFace v
    · obtain ⟨u, -, rfl⟩ := exists_comp_of_isOrderedFace h
      rw [if_pos h, if_pos (hiff.2 h), Function.comp_assoc, (basis_injective.comp_left).extend_apply,
        (basis_injective.comp_left).extend_apply, listingSign_comp]
    · rw [if_neg h, if_neg (hiff.not.2 h), mul_zero]
  opposite a b x y hab _ ha hb := by
    obtain ⟨u, hu, e⟩ := exists_comp_of_isOrderedFace ha
    obtain ⟨u', hu', e'⟩ := exists_comp_of_isOrderedFace hb
    rw [if_pos ha, if_pos hb, ← e, ← e', (basis_injective.comp_left).extend_apply,
      (basis_injective.comp_left).extend_apply]
    have h1 : u 1 = u' 1 := basis_injective ((congrFun e 1).trans (congrFun e' 1).symm)
    have h2 : u 2 = u' 2 := basis_injective ((congrFun e 2).trans (congrFun e' 2).symm)
    have h0 : u 0 ≠ u' 0 := fun h => hab
      ((congrFun e 0).symm.trans ((congrArg basis h).trans (congrFun e' 0)))
    have eu : ![u 0, u 1, u 2] = u := by ext l; fin_cases l <;> rfl
    have eu' : ![u' 0, u 1, u 2] = u' := by ext l; fin_cases l <;> simp [h1, h2]
    have := listingSign_opposite (u 0) (u' 0) (u 1) (u 2) h0 (by rwa [eu]) (by rwa [eu'])
    rwa [eu, eu'] at this

/-- The frame: there are no singular edges to list. -/
def frame (P : PreAbstractSimplicialComplex (Fin 4)) : (realised P).GermFrame where
  side _ _ _ := 0
  isFirst _ _ := True
  pairNumbering _ _ := 0
  quadNumbering _ _ := 0
  side_spec w x h := absurd h (not_isSingularEdge P w x)
  isFirst_spec w x h := absurd h (not_isSingularEdge P w x)
  pair_spec w h := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := (realised P).branches w) (by omega)
    exact absurd hx (not_isSingularEdge P w x)
  quad_spec w h := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := (realised P).branches w) (by omega)
    exact absurd hx (not_isSingularEdge P w x)

/-- The boundary of the tetrahedron has no boundary. -/
theorem boundary_tetra : ((realised tetraFaces).boundary 2).faces = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun t ht => ?_
  obtain ⟨-, s, hs, -, hc, w, ⟨hw, -, -⟩, huniq⟩ := ht
  obtain ⟨u, -, rfl⟩ := mem_faces_iff.1 hs
  rw [Finset.card_image_of_injective _ basis_injective] at hc
  obtain ⟨a, b, hab, ha, hb⟩ :=
    (show ∀ u : Finset (Fin 4), u.card = 2 → ∃ a b, a ≠ b ∧ a ∉ u ∧ b ∉ u by decide +kernel) u hc
  have hmem : ∀ c ∉ u, (insert c u).image basis = w := fun c hc' => huniq _
    ⟨image_basis_mem_faces_iff.2 ⟨Finset.insert_nonempty _ _, fun h => by
      have h' := congrArg Finset.card h
      rw [Finset.card_insert_of_notMem hc', hc] at h'
      simp at h'⟩, Finset.image_subset_image (Finset.subset_insert _ _), by
      rw [Finset.card_image_of_injective _ basis_injective, Finset.card_insert_of_notMem hc', hc]⟩
  have := Finset.image_injective basis_injective ((hmem a ha).trans (hmem b hb).symm)
  have hab' : a ∈ insert b u := this ▸ Finset.mem_insert_self a u
  simp [hab, ha] at hab'

/-- The boundary of the facet consists of its edges and corners. -/
theorem mem_boundary_facet {t : Finset (Fin 4 → ℝ)} :
    t ∈ ((realised facetFaces).boundary 2).faces ↔
      ∃ u : Finset (Fin 4), u.Nonempty ∧ 3 ∉ u ∧ u.card ≤ 2 ∧ u.image basis = t := by
  constructor
  · rintro ⟨ht, s, -, hts, hc, -⟩
    obtain ⟨u, hu, rfl⟩ := mem_faces_iff.1 ht
    exact ⟨u, hu.1, hu.2, by
      have := Finset.card_le_card hts
      rwa [Finset.card_image_of_injective _ basis_injective, hc] at this, rfl⟩
  · rintro ⟨u, hne, h3, hc, rfl⟩
    obtain ⟨v, huv, hv3, hvc⟩ := (show ∀ u : Finset (Fin 4), u.Nonempty → 3 ∉ u → u.card ≤ 2 →
      ∃ v : Finset (Fin 4), u ⊆ v ∧ 3 ∉ v ∧ v.card = 2 by decide +kernel) u hne h3 hc
    refine ⟨image_basis_mem_faces_iff.2 ⟨hne, h3⟩, v.image basis,
      image_basis_mem_faces_iff.2 ⟨hne.mono huv, hv3⟩, Finset.image_subset_image huv,
      by rw [Finset.card_image_of_injective _ basis_injective, hvc],
      ({0, 1, 2} : Finset (Fin 4)).image basis,
      ⟨image_basis_mem_faces_iff.2 ⟨by simp, by decide⟩, Finset.image_subset_image ?_, by
        rw [Finset.card_image_of_injective _ basis_injective]; rfl⟩, ?_⟩
    · exact (show ∀ v : Finset (Fin 4), 3 ∉ v → v ⊆ {0, 1, 2} by decide +kernel) v hv3
    · rintro w ⟨hw, -, hwc⟩
      obtain ⟨q, ⟨-, hq3⟩, rfl⟩ := mem_faces_iff.1 hw
      rw [Finset.card_image_of_injective _ basis_injective] at hwc
      exact congrArg _ ((show ∀ q : Finset (Fin 4), 3 ∉ q → q.card = 2 + 1 → q = {0, 1, 2} by
        decide +kernel) q hq3 hwc)

/-- The points of the boundary of the facet: one more coordinate vanishes. -/
theorem mem_space_boundary_facet {y : Fin 4 → ℝ} :
    y ∈ ((realised facetFaces).boundary 2).space ↔
      y ∈ (realised facetFaces).space ∧ (y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0) := by
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    refine ⟨SimplicialComplex.mem_space_iff.2 ⟨t, ht.1, hyt⟩, ?_⟩
    obtain ⟨u, -, h3, hc, rfl⟩ := mem_boundary_facet.1 ht
    obtain ⟨j, hj3, hju⟩ := (show ∀ u : Finset (Fin 4), 3 ∉ u → u.card ≤ 2 →
      ∃ j : Fin 4, j ≠ 3 ∧ j ∉ u by decide +kernel) u h3 hc
    have hj : y j = 0 := by
      have hle : ((u.image basis : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) ⊆ {z | z j = 0} := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        simp [basis, show j ≠ i from fun h => hju (h ▸ hi)]
      exact convexHull_min hle ((convex_singleton (0 : ℝ)).linear_preimage
        (LinearMap.proj j : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)) hyt
    fin_cases j <;> simp_all
  · rintro ⟨hy, hz⟩
    obtain ⟨h0, h1, h3⟩ := mem_space_facet.1 hy
    set u := Finset.univ.filter fun i => y i ≠ 0 with hu
    have hne : u.Nonempty := by
      by_contra h
      simp only [hu, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_implies, ne_eq, not_not] at h
      simp [h] at h1
    have hu3 : (3 : Fin 4) ∉ u := by simp [hu, h3]
    have hc : u.card ≤ 2 := by
      obtain ⟨j, hj3, hj⟩ : ∃ j : Fin 4, j ≠ 3 ∧ y j = 0 := by
        rcases hz with h | h | h
        · exact ⟨0, by decide, h⟩
        · exact ⟨1, by decide, h⟩
        · exact ⟨2, by decide, h⟩
      have hju : j ∉ u := by simp [hu, hj]
      exact (show ∀ (u : Finset (Fin 4)) (j : Fin 4), 3 ∉ u → j ≠ 3 → j ∉ u → u.card ≤ 2 by
        decide +kernel) u j hu3 hj3 hju
    refine SimplicialComplex.mem_space_iff.2
      ⟨u.image basis, mem_boundary_facet.2 ⟨u, hne, hu3, hc, rfl⟩, ?_⟩
    refine mem_convexHull_of_exists_fintype (fun i : u => y i) (fun i : u => basis i)
      (fun i => h0 i) ?_ (fun i => Finset.mem_coe.2 (Finset.mem_image_of_mem _ i.2)) ?_
    · rw [Finset.sum_coe_sort u y, ← h1]
      exact Finset.sum_subset (Finset.subset_univ u) fun i _ hi => by simpa [hu] using hi
    · rw [Finset.sum_coe_sort u fun i => y i • basis i]
      rw [Finset.sum_subset (Finset.subset_univ u) fun i _ hi => by
        rw [show y i = 0 by simpa [hu] using hi, zero_smul]]
      ext l
      simp [basis, Finset.sum_apply, Pi.single_apply]

end Geometry.SimplicialComplex.CoordinateSurface
