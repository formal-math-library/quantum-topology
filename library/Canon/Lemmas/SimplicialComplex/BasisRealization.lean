import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.SimplicialComplex.Points
import Canon.SimplicialComplex.SingularManifold
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear images of complexes and complexes on the basis vectors of `V → ℝ`

* `Geometry.SimplicialComplex.IsImage Φ K L`: the faces of the complex `L` are the images of the
  faces of the complex `K` under the linear equivalence `Φ`. Links, piecewise linear
  homeomorphisms to a third complex and the condition of a combinatorial manifold with boundary
  pass from `K` to `L`.
* `Geometry.SimplicialComplex.IsBasisRealization L P`: the faces of the complex `L` in `V → ℝ`
  are the sets of basis vectors indexed by the faces of the complex `P` on the finite type `V`.
  Such an `L` is the image of Mathlib's realisation `onFinsupp P` in `V →₀ ℝ` under the
  equivalence that reads a finitely supported function as a function.
-/

open Set

namespace Geometry.SimplicialComplex

section Generic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A complex with finitely many faces, all of them single vertices, is a combinatorial
`0`-manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_zero_of_card {K : SimplicialComplex ℝ E}
    (hfin : K.faces.Finite) (h1 : ∀ s ∈ K.faces, s.card = 1) :
    K.IsCombinatorialManifoldWithBoundary 0 := by
  refine ⟨hfin, fun v _ => Set.eq_empty_iff_forall_notMem.2 fun t ht => ?_⟩
  have hcard := h1 _ ht.2.2
  rw [Finset.card_union_of_disjoint ht.2.1, Finset.card_singleton] at hcard
  have := Finset.card_pos.2 (K.nonempty_of_mem_faces ht.1)
  omega

/-- A point of the polyhedron of the standard simplex, and one of the polyhedron of the boundary
of a standard simplex of positive dimension. -/
theorem single_zero_mem_space_stdSimplex_and_boundary (n : ℕ) :
    (Finsupp.single 0 1 : Fin (n + 1) →₀ ℝ) ∈ (stdSimplex n).space ∧
      (Finsupp.single 0 1 : Fin (n + 2) →₀ ℝ) ∈ (stdSimplexBoundary (n + 1)).space := by
  constructor
  · exact (stdSimplex n).subset_space
      ((image_single_mem_faces_onFinsupp _ {0}).2 (Finset.singleton_nonempty 0)) (by simp)
  · refine (stdSimplexBoundary (n + 1)).subset_space
      ((image_single_mem_faces_onFinsupp _ {0}).2 ⟨Finset.singleton_nonempty 0, fun h => ?_⟩)
      (by simp)
    have hcard := congrArg Finset.card h
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
    omega

/-- A complex whose polyhedron is a single point is no combinatorial manifold with boundary of
positive dimension: the link of its vertex has no faces, and a combinatorial ball or sphere has
a point. -/
theorem not_isCombinatorialManifoldWithBoundary_succ_of_subsingleton {K : SimplicialComplex ℝ E}
    (hne : K.space.Nonempty) (hsub : K.space.Subsingleton) (m : ℕ) :
    ¬ K.IsCombinatorialManifoldWithBoundary (m + 1) := by
  rintro ⟨-, h⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, hs, -⟩ := mem_space_iff.1 hx
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hvK : v ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hv' : (K.link {v}).IsCombinatorialSphere m ∨ (K.link {v}).IsCombinatorialBall m := h v hvK
  have hpoint : (K.link {v}).space.Nonempty := by
    rcases hv' with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨_, (e.invFun ⟨_, (single_zero_mem_space_stdSimplex_and_boundary m).2⟩).2⟩
    · exact ⟨_, (e.invFun ⟨_, (single_zero_mem_space_stdSimplex_and_boundary m).1⟩).2⟩
  obtain ⟨y, hy⟩ := hpoint
  obtain ⟨t, ht, -⟩ := mem_space_iff.1 hy
  obtain ⟨w, hw⟩ := (K.link {v}).nonempty_of_mem_faces ht
  have hvw : v ≠ w := fun h => Finset.disjoint_left.1 ht.2.1 (Finset.mem_singleton_self v) (h ▸ hw)
  exact hvw (hsub (K.subset_space ht.2.2 (Finset.mem_union_left _ (Finset.mem_singleton_self v)))
    (K.subset_space ht.2.2 (Finset.mem_union_right _ hw)))

/-- A complex with exactly two vertices is no combinatorial `1`-manifold without boundary: the
link of a vertex has at most one point, and a combinatorial `0`-sphere has two. -/
theorem not_isCombinatorialManifold_one_of_ncard_vertices {K : SimplicialComplex ℝ E}
    (h2 : K.vertices.ncard = 2) : ¬ K.IsCombinatorialManifold 1 := by
  rintro ⟨-, hlink⟩
  obtain ⟨a, b, -, hvert⟩ := Set.ncard_eq_two.1 h2
  have ha : a ∈ K.vertices := hvert ▸ Set.mem_insert a _
  obtain ⟨e⟩ : Nonempty (PLEquiv (K.link {a}) (stdSimplexBoundary 1)) := hlink a ha
  have hsub : (K.link {a}).space.Subsingleton := by
    have hface : ∀ t ∈ (K.link {a}).faces, t = {b} := by
      intro t ht
      refine Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨K.nonempty_of_mem_faces ht.1, fun w hw => ?_⟩
      have hw' : w ∈ K.vertices :=
        K.down_closed ht.1 (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
      rw [hvert] at hw'
      rcases hw' with rfl | hw'
      · exact absurd hw (Finset.disjoint_left.1 ht.2.1 (Finset.mem_singleton_self w))
      · exact hw'
    intro x hx y hy
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
    rw [hface s hs, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxs
    rw [hface t ht, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hyt
    rw [hxs, hyt]
  have h0 : (Finsupp.single 0 1 : Fin 2 →₀ ℝ) ∈ (stdSimplexBoundary 1).space :=
    (single_zero_mem_space_stdSimplex_and_boundary 0).2
  have h1 : (Finsupp.single 1 1 : Fin 2 →₀ ℝ) ∈ (stdSimplexBoundary 1).space := by
    refine (stdSimplexBoundary 1).subset_space
      ((image_single_mem_faces_onFinsupp _ {1}).2 ⟨Finset.singleton_nonempty 1, by decide⟩)
      (by simp)
  have heq := e.toEquiv.symm.injective (Subtype.ext
    (hsub (e.invFun ⟨_, h0⟩).2 (e.invFun ⟨_, h1⟩).2))
  exact absurd (single_one_injective (congrArg Subtype.val heq)) (by decide)

omit [DecidableEq E] in
/-- The polyhedron of the standard `0`-simplex has a single point. -/
theorem subsingleton_space_stdSimplex_zero : (stdSimplex 0).space.Subsingleton := by
  have key : ∀ y ∈ (stdSimplex 0).space, y = Finsupp.single 0 1 := by
    intro y hy
    obtain ⟨-, h1⟩ := sum_eq_one_of_mem_space_onFinsupp hy
    rw [Fin.sum_univ_one] at h1
    ext i
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, h1, Finsupp.single_eq_same]
  intro x hx y hy
  rw [key x hx, key y hy]

omit [DecidableEq E] in
/-- The polyhedron of a complex with finitely many faces is compact. -/
theorem isCompact_space_of_finite_faces [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) : IsCompact K.space :=
  hK.isCompact_biUnion fun s _ => (Finset.finite_toSet s).isCompact_convexHull ℝ

/-- The complex of the points of a finite set is a combinatorial `0`-manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_zero_ofPoints {S : Set E} (hS : S.Finite) :
    (ofPoints S).IsCombinatorialManifoldWithBoundary 0 := by
  refine isCombinatorialManifoldWithBoundary_zero_of_card ((finite_faces_ofPoints_iff S).2 hS)
    fun s hs => ?_
  obtain ⟨x, -, rfl⟩ := hs
  exact Finset.card_singleton x

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- A set of two points has as many points as there are truth values. -/
theorem nonempty_equiv_pair_prop {a b : E} (h : a ≠ b) : Nonempty (({a, b} : Set E) ≃ Prop) := by
  refine ⟨Equiv.ofBijective (fun p => (p : E) = a) ⟨fun p q hpq => ?_, fun P => ?_⟩⟩
  · have hiff : (p : E) = a ↔ (q : E) = a := Iff.of_eq hpq
    refine Subtype.ext ?_
    rcases p.2 with hp | hp <;> rcases q.2 with hq | hq
    · rw [hp, hq]
    · exact absurd ((hiff.1 hp).symm.trans (Set.mem_singleton_iff.1 hq)) h
    · exact absurd ((hiff.2 hq).symm.trans (Set.mem_singleton_iff.1 hp)) h
    · rw [Set.mem_singleton_iff.1 hp, Set.mem_singleton_iff.1 hq]
  · by_cases hP : P
    · exact ⟨⟨a, Set.mem_insert a _⟩, propext ⟨fun _ => hP, fun _ => rfl⟩⟩
    · exact ⟨⟨b, Set.mem_insert_of_mem a rfl⟩,
        propext ⟨fun hba => absurd hba.symm h, fun hp => absurd hp hP⟩⟩

end Generic

/-! ### Linear images -/

section Image

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [DecidableEq E] [DecidableEq F]

/-- The complex `L` is the image of the complex `K` under the linear equivalence `Φ`: its faces
are the images of the faces of `K`. -/
def IsImage (Φ : E ≃ₗ[ℝ] F) (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F) : Prop :=
  L.faces = (fun s : Finset E => s.image Φ) '' K.faces

variable {Φ : E ≃ₗ[ℝ] F} {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

namespace IsImage

omit [DecidableEq E] in
theorem image_mem_faces_iff (h : IsImage Φ K L) (s : Finset E) :
    s.image Φ ∈ L.faces ↔ s ∈ K.faces := by
  rw [h]
  exact (Finset.image_injective Φ.injective).mem_set_image

omit [DecidableEq E] in
theorem finite_faces (h : IsImage Φ K L) (hK : K.faces.Finite) : L.faces.Finite := by
  rw [h]
  exact hK.image _

theorem symm (h : IsImage Φ K L) : IsImage Φ.symm L K := by
  have hid : ∀ s : Finset E, (s.image Φ).image Φ.symm = s := fun s => by
    simp [Finset.image_image, Function.comp_def]
  refine Set.ext fun s => ⟨fun hs => ⟨s.image Φ, (h.image_mem_faces_iff s).2 hs, hid s⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩
  rw [h] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  show (s.image Φ).image Φ.symm ∈ K.faces
  rwa [hid]

omit [DecidableEq E] in
theorem space_eq (h : IsImage Φ K L) : L.space = Φ '' K.space := by
  have hL : L = K.imageOfInjOn Φ.toLinearMap Φ.injective.injOn := SimplicialComplex.ext h
  rw [hL, space_imageOfInjOn]
  rfl

omit [DecidableEq E] in
theorem mem_vertices_iff (h : IsImage Φ K L) {x : E} : Φ x ∈ L.vertices ↔ x ∈ K.vertices := by
  rw [mem_vertices, mem_vertices, ← Finset.image_singleton, h.image_mem_faces_iff]

omit [DecidableEq E] in
theorem ncard_vertices (h : IsImage Φ K L) : L.vertices.ncard = K.vertices.ncard := by
  have hv : L.vertices = Φ '' K.vertices := by
    ext y
    obtain ⟨x, rfl⟩ := Φ.surjective y
    rw [h.mem_vertices_iff, Φ.injective.mem_set_image]
  rw [hv, Set.ncard_image_of_injective _ Φ.injective]

/-- The link of the image of a vertex is the image of the link. -/
theorem link (h : IsImage Φ K L) (v : E) : IsImage Φ (K.link {v}) (L.link {Φ v}) := by
  have key : ∀ s : Finset E, s.image Φ ∈ (L.link {Φ v}).faces ↔ s ∈ (K.link {v}).faces := by
    intro s
    show (s.image Φ ∈ L.faces ∧ Disjoint {Φ v} (s.image Φ) ∧ {Φ v} ∪ s.image Φ ∈ L.faces) ↔
      (s ∈ K.faces ∧ Disjoint {v} s ∧ {v} ∪ s ∈ K.faces)
    rw [← Finset.image_singleton Φ v, Finset.disjoint_image Φ.injective, ← Finset.image_union,
      h.image_mem_faces_iff, h.image_mem_faces_iff]
  refine Set.ext fun t => ⟨fun ht => ?_, ?_⟩
  · have ht' := ht.1
    rw [h] at ht'
    obtain ⟨s, -, rfl⟩ := ht'
    exact ⟨s, (key s).1 ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact (key s).2 hs

omit [DecidableEq E] in
/-- A piecewise linear homeomorphism from `K` to a complex `S` gives one from the image of `K`
to `S`. -/
theorem nonempty_plEquiv (h : IsImage Φ K L) {S : SimplicialComplex ℝ G} (e : PLEquiv K S) :
    Nonempty (PLEquiv L S) := by
  have hLK : L.space = Φ '' K.space := h.space_eq
  have hmem : ∀ y : L.space, Φ.symm y ∈ K.space := by
    rintro ⟨y, hy⟩
    rw [hLK] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [Φ.symm_apply_apply]
  have hmem' : ∀ x : K.space, Φ x ∈ L.space := fun x => hLK ▸ mem_image_of_mem Φ x.2
  let e₀ : L.space ≃ K.space :=
    { toFun := fun y => ⟨Φ.symm y, hmem y⟩
      invFun := fun x => ⟨Φ x, hmem' x⟩
      left_inv := fun y => Subtype.ext (Φ.apply_symm_apply y)
      right_inv := fun x => Subtype.ext (Φ.symm_apply_apply x) }
  obtain ⟨hKfin, T, hTfin, hTK, hT⟩ := e.isPLMap_toFun
  obtain ⟨hSfin, T', hT'fin, hT'S, hT'⟩ := e.isPLMap_invFun
  refine ⟨⟨e₀.trans e.toEquiv, ⟨h.finite_faces hKfin,
    T.imageOfInjOn Φ.toLinearMap Φ.injective.injOn, finite_faces_imageOfInjOn _ _ _ hTfin, ?_, ?_⟩,
    ⟨hSfin, T', hT'fin, hT'S, fun s hs => ?_⟩⟩⟩
  · rw [space_imageOfInjOn, hTK, hLK]
    rfl
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨g, hg⟩ := hT s hs
    refine ⟨g.comp Φ.symm.toLinearMap.toAffineMap, fun y hy => ?_⟩
    have himage := Φ.toLinearMap.image_convexHull (s : Set E)
    rw [Finset.coe_image, ← himage] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hx' : Φ.symm (y : F) ∈ convexHull ℝ (s : Set E) := by
      rw [← hxy]
      show Φ.symm (Φ x) ∈ _
      rwa [Φ.symm_apply_apply]
    exact hg (e₀ y) hx'
  · obtain ⟨g, hg⟩ := hT' s hs
    refine ⟨Φ.toLinearMap.toAffineMap.comp g, fun z hz => ?_⟩
    exact congrArg Φ (hg z hz)

/-- The image of a combinatorial manifold with boundary is one. -/
theorem isCombinatorialManifoldWithBoundary (h : IsImage Φ K L) {n : ℕ}
    (hK : K.IsCombinatorialManifoldWithBoundary n) : L.IsCombinatorialManifoldWithBoundary n := by
  refine ⟨h.finite_faces hK.1, fun w hw => ?_⟩
  obtain ⟨v, rfl⟩ := Φ.surjective w
  have hlink := h.link v
  have hv := hK.2 v (h.mem_vertices_iff.1 hw)
  cases n with
  | zero =>
    show (L.link {Φ v}).faces = ∅
    rw [hlink, show (K.link {v}).faces = ∅ from hv, Set.image_empty]
  | succ m =>
    have hv' : (K.link {v}).IsCombinatorialSphere m ∨ (K.link {v}).IsCombinatorialBall m := hv
    rcases hv' with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact Or.inl (hlink.nonempty_plEquiv e)
    · exact Or.inr (hlink.nonempty_plEquiv e)

end IsImage

end Image

/-! ### Complexes on the basis vectors -/

section Basis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complex `L` in `V → ℝ` realises the complex `P` on the basis vectors: its faces are the
sets of basis vectors `e_v`, `v ∈ u`, for the faces `u` of `P`. -/
def IsBasisRealization (L : SimplicialComplex ℝ (V → ℝ)) (P : PreAbstractSimplicialComplex V) :
    Prop :=
  L.faces = (fun u : Finset V => u.image fun v => (Pi.single v 1 : V → ℝ)) '' P.faces

omit [Fintype V] in
theorem single_one_injective' : Function.Injective fun v : V => (Pi.single v 1 : V → ℝ) := by
  intro a b h
  by_contra hab
  have := congrFun h a
  simp [hab] at this

variable {L : SimplicialComplex ℝ (V → ℝ)} {P : PreAbstractSimplicialComplex V}

namespace IsBasisRealization

theorem image_mem_faces_iff (h : IsBasisRealization L P) (u : Finset V) :
    (u.image fun v => (Pi.single v 1 : V → ℝ)) ∈ L.faces ↔ u ∈ P.faces := by
  rw [h]
  exact (Finset.image_injective single_one_injective').mem_set_image

theorem finite_faces (h : IsBasisRealization L P) : L.faces.Finite := by
  rw [h]
  exact (Set.toFinite P.faces).image _

theorem single_mem_vertices_iff (h : IsBasisRealization L P) (v : V) :
    (Pi.single v 1 : V → ℝ) ∈ L.vertices ↔ {v} ∈ P.faces := by
  rw [mem_vertices, ← Finset.image_singleton (fun v => (Pi.single v 1 : V → ℝ)),
    h.image_mem_faces_iff]

theorem exists_single_eq_of_mem_vertices (h : IsBasisRealization L P) {x : V → ℝ}
    (hx : x ∈ L.vertices) : ∃ v, {v} ∈ P.faces ∧ (Pi.single v 1 : V → ℝ) = x := by
  have hx' : ({x} : Finset (V → ℝ)) ∈ L.faces := hx
  rw [h] at hx'
  obtain ⟨u, hu, hux⟩ := hx'
  obtain ⟨v, hv⟩ := (P.isRelLowerSet_faces hu).1
  have hvx : (Pi.single v 1 : V → ℝ) = x :=
    Finset.mem_singleton.1 (hux ▸ Finset.mem_image_of_mem _ hv)
  refine ⟨v, ?_, hvx⟩
  rw [← h.single_mem_vertices_iff, hvx]
  exact hx

/-- A realisation on the basis vectors is the image of Mathlib's realisation on the basis
vectors of the finitely supported functions. -/
theorem isImage (h : IsBasisRealization L P) :
    IsImage (Finsupp.linearEquivFunOnFinite ℝ ℝ V) (onFinsupp (𝕜 := ℝ) P) L := by
  show L.faces = _
  rw [h, faces_onFinsupp, Set.image_image]
  refine Set.image_congr fun u _ => ?_
  rw [Finset.image_image]
  refine Finset.image_congr fun v _ => ?_
  simp

/-- The polyhedron in coordinates: the vectors with nonnegative coordinates that vanish off some
face of `P` and sum to `1` over it. -/
theorem mem_space_iff (h : IsBasisRealization L P) (x : V → ℝ) :
    x ∈ L.space ↔ ∃ s ∈ P.faces, (∀ i, 0 ≤ x i) ∧ ∑ i ∈ s, x i = 1 ∧ ∀ i, i ∉ s → x i = 0 := by
  rw [h.isImage.space_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_space_onFinsupp P y).1 hy
  · intro hx
    refine ⟨Finsupp.equivFunOnFinite.symm x, (mem_space_onFinsupp P _).2 ?_, ?_⟩
    · simpa using hx
    · ext i
      simp

/-- The coordinates of a point of the polyhedron are nonnegative and sum to `1`. -/
theorem sum_eq_one (h : IsBasisRealization L P) {x : V → ℝ} (hx : x ∈ L.space) :
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  obtain ⟨s, -, h0, h1, hs⟩ := (h.mem_space_iff x).1 hx
  refine ⟨h0, ?_⟩
  rw [← h1]
  exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hs i hi).symm

/-- When all faces of `P` are vertices, and all points of `V` are, the polyhedron is the set of
the basis vectors. -/
theorem space_eq_range (h : IsBasisRealization L P) (hP : ∀ u ∈ P.faces, u.card = 1)
    (hsing : ∀ v, {v} ∈ P.faces) : L.space = Set.range fun v => (Pi.single v 1 : V → ℝ) := by
  ext x
  rw [h.mem_space_iff]
  constructor
  · rintro ⟨s, hs, -, hsum, hoff⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (hP s hs)
    rw [Finset.sum_singleton] at hsum
    refine ⟨v, funext fun i => ?_⟩
    show (Pi.single v 1 : V → ℝ) i = x i
    by_cases hi : i = v
    · rw [hi, Pi.single_eq_same, hsum]
    · rw [Pi.single_eq_of_ne hi, hoff i (by simpa using hi)]
  · rintro ⟨v, rfl⟩
    refine ⟨{v}, hsing v, fun i => ?_, ?_, fun i hi => ?_⟩
    · show 0 ≤ (Pi.single v 1 : V → ℝ) i
      by_cases hi : i = v
      · rw [hi, Pi.single_eq_same]
        exact zero_le_one
      · rw [Pi.single_eq_of_ne hi]
    · show ∑ i ∈ {v}, (Pi.single v 1 : V → ℝ) i = 1
      rw [Finset.sum_singleton, Pi.single_eq_same]
    · exact Pi.single_eq_of_ne (by simpa using hi) _

/-- When all faces of `P` are vertices, and all points of `V` are, the points of the polyhedron
correspond to the points of `V`. -/
theorem nonempty_equiv_space (h : IsBasisRealization L P) (hP : ∀ u ∈ P.faces, u.card = 1)
    (hsing : ∀ v, {v} ∈ P.faces) : Nonempty (V ≃ L.space) :=
  ⟨(Equiv.ofInjective _ single_one_injective').trans
    (Equiv.setCongr (h.space_eq_range hP hsing).symm)⟩

/-- When all faces of `P` are vertices, the realisation is a combinatorial `0`-manifold with
boundary. -/
theorem isCombinatorialManifoldWithBoundary_zero (h : IsBasisRealization L P)
    (hP : ∀ u ∈ P.faces, u.card = 1) : L.IsCombinatorialManifoldWithBoundary 0 := by
  refine isCombinatorialManifoldWithBoundary_zero_of_card h.finite_faces fun s hs => ?_
  rw [h] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  show (u.image fun v => (Pi.single v 1 : V → ℝ)).card = 1
  rw [Finset.card_image_of_injective _ single_one_injective']
  exact hP u hu

/-- When `P` has a single face, a vertex, the polyhedron is a point. -/
theorem nonempty_homeomorph_unit (h : IsBasisRealization L P) {v : V} (hP : P.faces = {{v}}) :
    Nonempty (L.space ≃ₜ Unit) := by
  have hspace : L.space = {Pi.single v 1} := space_eq_of_faces_eq_image_singleton (by
    rw [h, hP, Set.image_singleton, Set.image_singleton, Finset.image_singleton])
  have hu : Unique L.space :=
    { default := ⟨Pi.single v 1, hspace ▸ Set.mem_singleton _⟩
      uniq := fun x => Subtype.ext (Set.mem_singleton_iff.1 (hspace ▸ x.2 :
        (x : V → ℝ) ∈ ({Pi.single v 1} : Set (V → ℝ)))) }
  exact ⟨Homeomorph.homeomorphOfUnique _ _⟩

/-- The polyhedron is compact. -/
theorem isCompact_space (h : IsBasisRealization L P) : IsCompact L.space :=
  h.finite_faces.isCompact_biUnion fun s _ => (Finset.finite_toSet s).isCompact_convexHull ℝ

/-- The combinatorial manifolds with boundary among the realisations on basis vectors are those
of Mathlib's realisation. -/
theorem isCombinatorialManifoldWithBoundary_iff (h : IsBasisRealization L P) (n : ℕ) :
    L.IsCombinatorialManifoldWithBoundary n ↔
      (onFinsupp (𝕜 := ℝ) P).IsCombinatorialManifoldWithBoundary n :=
  ⟨h.isImage.symm.isCombinatorialManifoldWithBoundary, h.isImage.isCombinatorialManifoldWithBoundary⟩

/-- The link of a basis vector realises the link of its index. -/
theorem link (h : IsBasisRealization L P) (v : V) :
    IsBasisRealization (L.link {Pi.single v 1}) (P.link {v}) := by
  have key : ∀ u : Finset V, (u.image fun v => (Pi.single v 1 : V → ℝ)) ∈
      (L.link {Pi.single v 1}).faces ↔ u ∈ (P.link {v}).faces := by
    intro u
    show ((u.image fun v => (Pi.single v 1 : V → ℝ)) ∈ L.faces ∧
      Disjoint {Pi.single v 1} (u.image fun v => (Pi.single v 1 : V → ℝ)) ∧
      {Pi.single v 1} ∪ (u.image fun v => (Pi.single v 1 : V → ℝ)) ∈ L.faces) ↔
      (u.Nonempty ∧ Disjoint u {v} ∧ u ∪ {v} ∈ P.faces)
    rw [← Finset.image_singleton (fun v => (Pi.single v 1 : V → ℝ)) v,
      Finset.disjoint_image single_one_injective', ← Finset.image_union,
      h.image_mem_faces_iff, h.image_mem_faces_iff, Finset.union_comm, disjoint_comm]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(P.isRelLowerSet_faces h1).1, h2, h3⟩, fun ⟨h1, h2, h3⟩ =>
      ⟨(P.isRelLowerSet_faces h3).2 Finset.subset_union_left h1, h2, h3⟩⟩
  refine Set.ext fun t => ⟨fun ht => ?_, ?_⟩
  · have ht' := ht.1
    rw [h] at ht'
    obtain ⟨u, -, rfl⟩ := ht'
    exact ⟨u, (key u).1 ht, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact (key u).2 hu

/-- When all points of `V` are vertices of `P`, the realisation has as many vertices as `V` has
points. -/
theorem ncard_vertices (h : IsBasisRealization L P) (hsing : ∀ v, {v} ∈ P.faces) :
    L.vertices.ncard = Fintype.card V := by
  have hrange : L.vertices = Set.range fun v => (Pi.single v 1 : V → ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, -, rfl⟩ := h.exists_single_eq_of_mem_vertices hx
      exact Set.mem_range_self v
    · rintro ⟨v, rfl⟩
      exact (h.single_mem_vertices_iff v).2 (hsing v)
  rw [hrange, Set.ncard_range_of_injective single_one_injective', Nat.card_eq_fintype_card]

end IsBasisRealization

end Basis

end Geometry.SimplicialComplex
