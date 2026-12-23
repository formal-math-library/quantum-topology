/-
Homeomorphic polyhedral 3-manifolds correspond piecewise affinely, relative to the boundary.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineSubdivision
import Canon.Bridge.Proofs.SmithConjecture.Core.CutInjective
import Canon.Lemmas.SharedLemmasB.FiniteTriangulations
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.PLMapRel
import Canon.Lemmas.Triangulation.RealizationSupport

/-!
# The Hauptvermutung for polyhedral 3-manifolds relative to the boundary

A homeomorphism of compact polyhedral 3-manifolds which is piecewise affine on the boundary agrees
there with a piecewise affine bijection, when the interior is orientable.

## Main results

* `PL.exists_matching_subdivisions`: a piecewise affine bijection of polyhedra in two complexes
  carries the faces of full subcomplexes of subdivisions onto each other.
* `PL.exists_bijOn_eqOn_plBoundary`: the bijection.
-/

open Set Canon Canon.GluingSpines
open Checks.GluedSimplices (IsPlacement)
open TopManifold (ROrientation)

noncomputable section

namespace PL

section Matching

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K C : Geometry.SimplicialComplex ℝ E} {L D : Geometry.SimplicialComplex ℝ F}
  {f : E → F}

open Classical in
/-- A piecewise affine bijection of polyhedra in two complexes carries the faces of a full
subcomplex of a subdivision affinely onto those of a full subcomplex of a subdivision. -/
theorem exists_matching_subdivisions [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hC : C.faces.Finite) (hD : D.faces.Finite)
    (hCK : C.space ⊆ K.space) (hDL : D.space ⊆ L.space)
    (hf : IsPiecewiseAffineBijOn f C.space D.space) :
    ∃ (K' : Geometry.SimplicialComplex ℝ E) (L' : Geometry.SimplicialComplex ℝ F),
      K'.faces.Finite ∧ L'.faces.Finite ∧ K'.space = K.space ∧ L'.space = L.space ∧
      fullSet K' C.space = C.space ∧ fullSet L' D.space = D.space ∧
      (restrict L' D.space).faces = Finset.image f '' (restrict K' C.space).faces ∧
      ∀ s ∈ (restrict K' C.space).faces, ∃ a : E →ᴬ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E)) := by
  obtain ⟨K₀, hK₀, hKs, hKf, -⟩ := exists_subdivision_restrict hK hC hCK
  obtain ⟨L₀, hL₀, hLs, hLf, -⟩ := exists_subdivision_restrict hL hD hDL
  have hfin : (restrict K₀ C.space).faces.Finite := hK₀.subset fun _ h => h.1
  have hfin' : (restrict L₀ D.space).faces.Finite := hL₀.subset fun _ h => h.1
  obtain ⟨M, N, hM, hN, hMs, hNs, hMN, haff⟩ := exists_common_subdivisions (φ := f) hfin hfin' <| by
    rwa [space_restrict, space_restrict, hKf, hLf]
  obtain ⟨K', hK', hKs', hKM, hKf'⟩ := exists_extension hK₀ hKf hM hMs
  obtain ⟨L', hL', hLs', hLN, hLf'⟩ := exists_extension hL₀ hLf hN hNs
  exact ⟨K', L', hK', hL', hKs'.space_eq.trans hKs.space_eq, hLs'.space_eq.trans hLs.space_eq, hKf',
    hLf', by rw [hLN, hMN, hKM], fun s hs => haff s (hKM ▸ hs)⟩

/-- A finite complex triangulates every space homeomorphic to its polyhedron, each vertex of the
triangulation being placed at one of the complex. -/
theorem exists_placed_triangulation (hK : K.faces.Finite) {X : Type*} [TopologicalSpace X]
    (e : K.space ≃ₜ X) :
    ∃ (T : TriangulationB X) (p : Fin T.numVertices → E), IsPlacement T.complex K p ∧
      ∀ y : T.complex.stdRealization, ∃ h : ∑ i, y.1 i • p i ∈ K.space,
        T.toHomeomorph y = e ⟨_, h⟩ := by
  obtain ⟨T, p, hp, hT⟩ := SharedLemmasB.FiniteTriangulations.exists_triangulation
    (⟨K, Homeomorph.refl K.Polyhedron⟩ : SpaceTriangulation K.Polyhedron E) hK
  have := T.complex.compactSpace_realization
  have : CompactSpace K.Polyhedron := T.toHomeomorph.compactSpace
  let j : K.Polyhedron → K.space := fun z => z
  have hj : Continuous j := continuous_iSup_dom.2 fun t => continuous_coinduced_dom.2 (by fun_prop)
  let φ : K.Polyhedron ≃ₜ K.space := hj.homeoOfEquivCompactToT2 (f := Equiv.refl _)
  obtain ⟨ψ, hψ⟩ := SharedLemmasB.FiniteTriangulations.exists_homeomorph_polyhedron hp
  refine ⟨{ T with toHomeomorph := T.toHomeomorph.trans (φ.trans e) }, p, hp, fun y => ?_⟩
  refine ⟨hψ y ▸ (ψ y).2, congrArg e (Subtype.ext ?_)⟩
  exact (congrArg (fun z : K.Polyhedron => z.1) (hT y (ψ y) (hψ y)).symm).trans (hψ y)

variable {A : Set E} {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {p : Fin T.numVertices → E}

/-- A point of a placed triangulation lies in a full subcomplex exactly when the vertices of its
face do. -/
theorem sum_smul_mem_iff (hp : IsPlacement T.complex K p) (hA : fullSet K A = A)
    (y : T.complex.stdRealization) :
    ∑ i, y.1 i • p i ∈ A ↔ ∀ i, y.1 i ≠ 0 → p i ∈ A := by
  classical
  set s := Finset.univ.filter fun i => y.1 i ≠ 0
  have hs : s.image p ∈ K.faces :=
    (hp.2 _).2 ⟨s, TriangulationB.support_mem_faces y, Finset.coe_image⟩
  obtain ⟨t, -, hyt⟩ := mem_iUnion₂.1 y.2
  have hsum : ∀ g : Fin T.numVertices → E, ∑ i ∈ s, y.1 i • g i = ∑ i, y.1 i • g i := fun g =>
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [not_not.1 fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), zero_smul]
  have hopen : ∑ i, y.1 i • p i ∈ openFace (s.image p) := by
    refine ⟨Function.extend p y.1 0, fun v hv => ?_, ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      rw [hp.1.extend_apply]
      exact (hyt.1.1 i).lt_of_ne (Finset.mem_filter.1 hi).2.symm
    · rw [Finset.sum_image hp.1.injOn]
      simp only [hp.1.extend_apply]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        not_not.1 fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).trans hyt.1.2
    · rw [Finset.sum_image hp.1.injOn, ← hsum]
      simp only [hp.1.extend_apply]
  constructor
  · exact fun h i hi => coe_subset_of_mem_openFace hA hs hopen h
      (Finset.mem_coe.2 (Finset.mem_image_of_mem p (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)))
  · intro h
    refine hA ▸ mem_biUnion (x := s.image p) ⟨hs, ?_⟩ (openFace_subset_convexHull _ hopen)
    rw [Finset.coe_image]
    rintro _ ⟨i, hi, rfl⟩
    exact h i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2

/-- The faces of a placed triangulation. -/
theorem mem_faces_image_iff [DecidableEq E] (hp : IsPlacement T.complex K p)
    (s : Finset (Fin T.numVertices)) : s ∈ T.faces ↔ s.image p ∈ K.faces := by
  refine ⟨fun h => (hp.2 _).2 ⟨s, h, Finset.coe_image⟩, fun h => ?_⟩
  obtain ⟨t, ht, hst⟩ := (hp.2 _).1 h
  rw [Finset.coe_image] at hst
  exact (Finset.coe_injective (hp.1.image_injective hst) : s = t) ▸ ht

open Classical in
/-- Triangulations of one space placed on two complexes agree on a full subcomplex that is carried
from one complex to the other. -/
theorem nonempty_boundaryMatch {X : Type} [TopologicalSpace X] {T S : TriangulationB X}
    {p : Fin T.numVertices → E} {q : Fin S.numVertices → F} {B : Set F} {P : Set X}
    (hp : IsPlacement T.complex K p) (hq : IsPlacement S.complex L q) (hA : fullSet K A = A)
    (hB : fullSet L B = B) (hf : InjOn f A)
    (hfaces : (restrict L B).faces = Finset.image f '' (restrict K A).faces)
    (haff : ∀ s ∈ (restrict K A).faces, ∃ a : E →ᴬ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E)))
    (hT : ∀ y : T.complex.stdRealization, T.toHomeomorph y ∈ P ↔ ∑ i, y.1 i • p i ∈ A)
    (hS : ∀ z : S.complex.stdRealization, S.toHomeomorph z ∈ P ↔ ∑ j, z.1 j • q j ∈ B)
    (happly : ∀ (y : T.complex.stdRealization) (z : S.complex.stdRealization),
      ∑ i, y.1 i • p i ∈ A → f (∑ i, y.1 i • p i) = ∑ j, z.1 j • q j →
        T.toHomeomorph y = S.toHomeomorph z) :
    Nonempty (FieldTheoryResults.Orbifold.BoundaryMatch T S P) := by
  set V := Finset.univ.filter fun i => p i ∈ A
  let l : Fin V.card ↪ Fin T.numVertices := (V.orderEmbOfFin rfl).toEmbedding
  have hl : ∀ i, i ∈ range l ↔ p i ∈ A := fun i => by
    rw [show range l = V from V.range_orderEmbOfFin rfl]
    simp [V]
  have hvert : ∀ i, p i ∈ A → {p i} ∈ (restrict K A).faces := fun i hi =>
    ⟨Finset.image_singleton p i ▸ (mem_faces_image_iff hp _).1 (T.singleton_mem i), by
      simpa using hi⟩
  have hex : ∀ i, p i ∈ A → ∃ j, q j = f (p i) := fun i hi => by
    have h : ({f (p i)} : Finset F) ∈ (restrict L B).faces :=
      hfaces ▸ ⟨_, hvert i hi, Finset.image_singleton f _⟩
    obtain ⟨t, -, ht⟩ := (hq.2 _).1 h.1
    rw [Finset.coe_singleton] at ht
    obtain ⟨j, -, hj⟩ := ht.subset rfl
    exact ⟨j, hj⟩
  choose r hr using fun u => hex (l u) ((hl _).1 (mem_range_self u))
  have hrinj : Function.Injective r := fun u v h => l.injective <| hp.1 <|
    hf ((hl _).1 (mem_range_self u)) ((hl _).1 (mem_range_self v)) <| by rw [← hr, ← hr, h]
  have hrange : ∀ j, j ∈ range r ↔ q j ∈ B := fun j => by
    constructor
    · rintro ⟨u, rfl⟩
      have h : ({f (p (l u))} : Finset F) ∈ (restrict L B).faces :=
        hfaces ▸ ⟨_, hvert _ ((hl _).1 (mem_range_self u)), Finset.image_singleton f _⟩
      exact hr u ▸ h.2 (Finset.mem_coe.2 (Finset.mem_singleton_self _))
    · intro hj
      have h : ({q j} : Finset F) ∈ (restrict L B).faces :=
        ⟨Finset.image_singleton q j ▸ (mem_faces_image_iff hq _).1 (S.singleton_mem j), by
          simpa using hj⟩
      rw [hfaces] at h
      obtain ⟨t, ht, htj⟩ := h
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ht.1
      obtain ⟨s, -, hs⟩ := (hp.2 _).1 ht.1
      obtain ⟨i, -, rfl⟩ := hs.subset (Finset.mem_coe.2 hv)
      obtain ⟨u, rfl⟩ := (hl i).2 (ht.2 hv)
      refine ⟨u, hq.1 ?_⟩
      rw [hr]
      exact Finset.mem_singleton.1 (htj ▸ Finset.mem_image_of_mem f hv)
  refine ⟨{
    card := V.card
    left := l
    right := ⟨r, hrinj⟩
    mem_iff := fun s => ?_
    mem_left := fun y => (hT y).trans <| (sum_smul_mem_iff hp hA y).trans <|
      forall₂_congr fun i _ => (hl i).symm
    mem_right := fun z => (hS z).trans <| (sum_smul_mem_iff hq hB z).trans <|
      forall₂_congr fun j _ => (hrange j).symm
    apply_eq := fun y z hy hz h => ?_ }⟩
  · have hsub : ((s.image l).image p : Set E) ⊆ A := by
      rw [Finset.coe_image, Finset.coe_image, image_image]
      rintro _ ⟨u, -, rfl⟩
      exact (hl _).1 (mem_range_self u)
    have hsub' : ((s.image r).image q : Set F) ⊆ B := by
      rw [Finset.coe_image, Finset.coe_image, image_image]
      rintro _ ⟨u, -, rfl⟩
      exact (hrange _).1 (mem_range_self u)
    have him : (s.image r).image q = ((s.image l).image p).image f := by
      simp only [Finset.image_image]
      exact Finset.image_congr fun u _ => hr u
    have h1 : s.image l ∈ T.faces ↔ (s.image l).image p ∈ (restrict K A).faces :=
      (mem_faces_image_iff hp _).trans ⟨fun h => ⟨h, hsub⟩, fun h => h.1⟩
    have h2 : s.image r ∈ S.faces ↔ (s.image r).image q ∈ (restrict L B).faces :=
      (mem_faces_image_iff hq _).trans ⟨fun h => ⟨h, hsub'⟩, fun h => h.1⟩
    refine h1.trans (Iff.trans ?_ h2.symm)
    rw [him, hfaces]
    refine ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
    rintro ⟨t, ht, hts⟩
    have e : f '' t = f '' ((s.image l).image p : Finset E) := by
      rw [← Finset.coe_image, hts, Finset.coe_image]
    exact (Finset.coe_injective ((hf.image_eq_image_iff ht.2 hsub).1 e) :
      t = (s.image l).image p) ▸ ht
  · have hyA : ∑ i, y.1 i • p i ∈ A :=
      (sum_smul_mem_iff hp hA y).2 fun i hi => (hl i).1 (hy i hi)
    refine happly y z hyA ?_
    set s := Finset.univ.filter fun i => y.1 i ≠ 0
    have hy1 := TriangulationB.mem_closedFace_support y
    have hs1 : ∑ i ∈ s, y.1 i = 1 :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hy1.2 i hi).trans hy1.1.2
    have hs : s.image p ∈ (restrict K A).faces := by
      refine ⟨(mem_faces_image_iff hp _).1 (TriangulationB.support_mem_faces y), ?_⟩
      rw [Finset.coe_image]
      rintro _ ⟨i, hi, rfl⟩
      exact (hl i).1 (hy i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2)
    obtain ⟨a, ha⟩ := haff _ hs
    have hx : ∑ i, y.1 i • p i = ∑ i ∈ s, y.1 i • p i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hy1.2 i hi, zero_smul]).symm
    have hhull : ∀ i ∈ s, p i ∈ convexHull ℝ ((s.image p : Finset E) : Set E) := fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem p hi))
    calc f (∑ i, y.1 i • p i) = a (∑ i ∈ s, y.1 i • p i) := by
          rw [hx]
          exact ha ((convex_convexHull ℝ _).sum_mem (fun i _ => hy1.1.1 i) hs1 hhull)
      _ = ∑ i ∈ s, y.1 i • f (p i) := by
          rw [affine_map_finsetSum a s hs1 p]
          exact Finset.sum_congr rfl fun i hi => by rw [ha (hhull i hi)]
      _ = ∑ i, y.1 i • f (p i) :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hy1.2 i hi, zero_smul]
      _ = ∑ u, y.1 (l u) • f (p (l u)) :=
          (Fintype.sum_of_injective l l.injective _ _ (fun i hi => by
            rw [not_not.1 fun h0 => hi (hy i h0), zero_smul]) fun _ => rfl).symm
      _ = ∑ u, z.1 (r u) • q (r u) := Finset.sum_congr rfl fun u _ => by rw [hr, h u]; rfl
      _ = ∑ j, z.1 j • q j :=
          Fintype.sum_of_injective r hrinj _ _ (fun j hj => by
            rw [not_not.1 fun h0 => hj (hz j h0), zero_smul]) fun _ => rfl

/-- The coordinates of a placed triangulation are a piecewise affine bijection. -/
theorem exists_placement_bijOn (hp : IsPlacement T.complex K p) :
    ∃ a : (Fin T.numVertices → ℝ) →ᴬ[ℝ] E, (∀ y, a y = ∑ i, y i • p i) ∧
      IsPiecewiseAffineBijOn a T.complex.stdRealization K.space := by
  obtain ⟨ψ, hψ⟩ := SharedLemmasB.FiniteTriangulations.exists_homeomorph_polyhedron hp
  let a := (Fintype.linearCombination ℝ p).toContinuousLinearMap.toContinuousAffineMap
  have ha : ∀ y, a y = ∑ i, y i • p i := fun y => Fintype.linearCombination_apply ℝ p y
  refine ⟨a, ha, .of_affine a ⟨fun y hy => ?_, fun y hy z hz h => ?_, fun x hx => ?_⟩⟩
  · exact ((ha y).trans (hψ ⟨y, hy⟩).symm) ▸ (ψ ⟨y, hy⟩).2
  · exact congrArg Subtype.val (ψ.injective (a₁ := ⟨y, hy⟩) (a₂ := ⟨z, hz⟩) (Subtype.ext
      ((hψ ⟨y, hy⟩).trans ((ha y).symm.trans (h.trans ((ha z).trans (hψ ⟨z, hz⟩).symm))))))
  · obtain ⟨y, hy⟩ := ψ.surjective ⟨x, hx⟩
    exact ⟨y.1, y.2, (ha _).trans ((hψ y).symm.trans (congrArg Subtype.val hy))⟩

end Matching

/-- **The Hauptvermutung relative to the boundary, for polyhedra.**  If two compact polyhedral
3-manifolds with orientable interiors are homeomorphic by a map that is piecewise affine on the
boundary, then a piecewise affine bijection agrees with this map there. -/
theorem exists_bijOn_eqOn_plBoundary {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Geometry.SimplicialComplex ℝ E} {L : Geometry.SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 K.space)ᶜ) (g : K.space ≃ₜ L.space) {f : E → F}
    (hf : IsPiecewiseAffineOn f (plBoundary 3 K.space))
    (hfg : ∀ x : K.space, (x : E) ∈ plBoundary 3 K.space → (g x : F) = f x) :
    ∃ q : E → F, IsPiecewiseAffineBijOn q K.space L.space ∧ EqOn q f (plBoundary 3 K.space) := by
  classical
  rcases isEmpty_or_nonempty K.space with h0 | h0
  · have hK0 : K.space = ∅ := isEmpty_coe_sort.1 h0
    have hL0 : L.space = ∅ := isEmpty_coe_sort.1 g.symm.toEquiv.isEmpty
    refine ⟨f, ⟨hf.mono (hK0 ▸ empty_subset _), ?_⟩, fun _ _ => rfl⟩
    rw [hK0, hL0]
    exact bijOn_empty _
  have hXt : IsTopologicalManifoldWithBoundary 3 K.space := hX.isTopologicalManifoldWithBoundary
  have hYt := hXt.of_homeomorph g
  have hY : IsPLManifoldSet 3 L.space := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hL hYt
  have hbd := mem_plBoundary_iff_mem_manifoldBoundary hX
  have hg : ∀ x : K.space, (g x : F) ∈ plBoundary 3 L.space ↔ (x : E) ∈ plBoundary 3 K.space :=
    fun x => by
      rw [mem_plBoundary_iff_mem_manifoldBoundary hY, ← image_manifoldBoundary g,
        g.injective.mem_set_image, hbd]
  have eK := plBoundary_eq_space_boundary hK hX
  have eL := plBoundary_eq_space_boundary hL hY
  have hfb : IsPiecewiseAffineBijOn f (plBoundary 3 K.space) (plBoundary 3 L.space) := by
    refine ⟨hf, fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩
    · exact hfg ⟨x, hx.1⟩ hx ▸ (hg _).2 hx
    · rw [← hfg ⟨x, hx.1⟩ hx, ← hfg ⟨y, hy.1⟩ hy] at h
      exact congrArg Subtype.val (g.injective (Subtype.ext h))
    · obtain ⟨x, hx⟩ := g.surjective ⟨y, hy.1⟩
      have hxb : (x : E) ∈ plBoundary 3 K.space := (hg x).1 (hx ▸ hy)
      exact ⟨x, hxb, (hfg x hxb).symm.trans (congrArg Subtype.val hx)⟩
  have hbK : (K.boundary 3).faces.Finite := hK.subset fun _ h => h.1
  have hbL : (L.boundary 3).faces.Finite := hL.subset fun _ h => h.1
  obtain ⟨K', L', hK', hL', hKs, hLs, hA, hB, hfaces, haff⟩ :=
    exists_matching_subdivisions (f := f) hK hL hbK hbL (eK ▸ fun _ h => h.1) (eL ▸ fun _ h => h.1)
      (by rwa [← eK, ← eL])
  rw [← eK] at hA
  rw [← eL] at hB
  rw [← eK, ← eL] at hfaces
  rw [← eK] at haff
  obtain ⟨T, p, hp, hT⟩ := exists_placed_triangulation hK' (Homeomorph.setCongr hKs)
  obtain ⟨S, r, hr, hS⟩ := exists_placed_triangulation hL' ((Homeomorph.setCongr hLs).trans g.symm)
  have hT' : ∀ y, (T.toHomeomorph y : E) = ∑ i, y.1 i • p i := fun y => by
    obtain ⟨h, e⟩ := hT y
    exact congrArg Subtype.val e
  have hS' : ∀ z, (g (S.toHomeomorph z) : F) = ∑ j, z.1 j • r j := fun z => by
    obtain ⟨h, e⟩ := hS z
    rw [e, Homeomorph.trans_apply, g.apply_symm_apply]
    rfl
  obtain ⟨D⟩ := nonempty_boundaryMatch (P := manifoldBoundary 3 K.space) hp hr hA hB hfb.bijOn.injOn
    hfaces haff (fun y => by rw [← hbd, hT']) (fun z => by rw [← hbd, ← hg, hS'])
    fun y z hy h => g.injective (Subtype.ext (by rw [hfg _ (hT' y ▸ hy), hT', h, hS']))
  obtain ⟨q, cq, hq, hcq, hqB, -⟩ := FieldTheoryResults.HQFTComparison.exists_plMap_rel hXt rfl μ
    isClosed_manifoldBoundary D
  obtain ⟨a, ha, hab⟩ := exists_placement_bijOn hp
  obtain ⟨b, hb, hbb⟩ := exists_placement_bijOn hr
  obtain ⟨N, hN, hNa⟩ := Canon.Ends.exists_symm_space (f := a) (t := K'.space)
    (Canon.Triangulation.finite_faces_geometricComplex
      (⟨T.numVertices, T.complex, T.toHomeomorph⟩ : Canon.Triangulation K.space))
    (by rwa [Canon.Triangulation.space_geometricComplex])
  rw [Canon.Triangulation.space_geometricComplex, hKs] at hN
  rw [hKs] at hNa
  refine ⟨b ∘ q ∘ N, hLs ▸ hbb.comp (hq.comp hN), fun x hx => ?_⟩
  set y : T.complex.stdRealization := ⟨N x, hN.bijOn.mapsTo hx.1⟩
  have hy : T.toHomeomorph y = ⟨x, hx.1⟩ :=
    Subtype.ext ((hT' y).trans ((ha _).symm.trans (hNa.2 hx.1)))
  have hqy := hqB y (hy ▸ (hbd ⟨x, hx.1⟩).1 hx)
  change b (q y.1) = f x
  rw [← hcq, hb, ← hS', hqy, hy, hfg _ hx]

end PL
