/-
The path transport of a simplicial 1-cocycle.
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.FurtherNotions.SimplicialCocycle
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.LocalPotentials
import Canon.Lemmas.Topology.SpineModels.Realisation
import Canon.Lemmas.Triangulation.Realization

/-!
# The path transport of a simplicial cocycle

A simplicial 1-cocycle of a finite complex extends from the edges to all paths of the polyhedron.
On the hollow triangle this gives a homomorphism that is not trivial.

## Main results

* `Published3.SimplicialComplex.space_realise`: the polyhedron of a finite complex on the basis
  vectors is the standard realisation.
* `Published3.SimplicialComplex.exists_pathTransport`: the extension.
* `Published3.SimplicialComplex.exists_triangle_cocycle`: the cocycles of the hollow triangle.
-/

namespace Published3.SimplicialComplex

open AbstractSimplicialComplex Filter Published2 Set SpineModels Topology unitInterval

/-- The path `γ` runs straight from the point `a` to the point `b`. -/
def IsStraight {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {X : Set E} (a b : E)
    {y z : X} (γ : Path y z) : Prop :=
  ∀ t : I, (γ t).1 = AffineMap.lineMap a b (t : ℝ)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Type*} [Group G]

/-- The polyhedron of a finite complex on the basis vectors is the standard realisation. -/
theorem space_realise (K : AbstractSimplicialComplex V) :
    (realise K.toPreAbstractSimplicialComplex).space = K.stdRealization := by
  ext x
  rw [mem_space_realise_iff, mem_iUnion₂]
  constructor
  · rintro ⟨h0, h1, hs⟩
    exact ⟨_, hs, ⟨h0, h1⟩, fun i hi => by simpa using hi⟩
  · rintro ⟨s, hs, hx, h0⟩
    refine ⟨hx.1, hx.2, (K.isRelLowerSet_faces hs).2 (fun i hi => ?_) ?_⟩
    · exact by_contra fun h => (Finset.mem_filter.1 hi).2 (h0 i h)
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have h1 := hx.2
      simp only [Finset.sum_eq_zero fun i _ => not_not.1 (h (Finset.mem_univ i))] at h1
      exact zero_ne_one h1

variable {K : AbstractSimplicialComplex V}

/-- The cocycle condition for the vertices in whose stars a point lies. -/
theorem cocycle_mul (c : SimplicialCocycle K G) {y : K.stdRealization} {i j k : V}
    (hi : y ∈ K.openStarB i) (hj : y ∈ K.openStarB j) (hk : y ∈ K.openStarB k) :
    c i j * c j k = c i k := by
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  exact c.mul_apply hs (mem_of_mem_closedFace_of_ne_zero hy hi.ne')
    (mem_of_mem_closedFace_of_ne_zero hy hj.ne') (mem_of_mem_closedFace_of_ne_zero hy hk.ne')

/-- A cocycle on the basis vectors gives one on the vertices. -/
theorem exists_cocycle (c : SimplicialCocycle
    (realise K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex.addSingletons G) :
    ∃ c' : SimplicialCocycle K G, ∀ i j, {i, j} ∈ K → c' i j = c (corner i) (corner j) :=
  (SimplicialCocycle.existsUnique_iff (z := fun i j => c (corner i) (corner j)) |>.2
    fun _ hs _ hi _ hj _ hk => c.mul_apply (Or.inl (image_corner_mem_faces_iff.2 hs))
      (Finset.mem_image_of_mem _ hi) (Finset.mem_image_of_mem _ hj)
        (Finset.mem_image_of_mem _ hk)).exists

/-- An edge on the basis vectors belongs to two vertices. -/
theorem exists_eq_corner {a b : V → ℝ}
    (h : {a, b} ∈ (realise K.toPreAbstractSimplicialComplex).faces) :
    ∃ i j, {i, j} ∈ K ∧ a = corner i ∧ b = corner j := by
  obtain ⟨s, hs, h⟩ := mem_faces_realise_iff.1 h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (h.superset (by simp) : a ∈ s.image corner)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (h.superset (by simp) : b ∈ s.image corner)
  exact ⟨i, j, (K.isRelLowerSet_faces hs).2 (by simp [Finset.insert_subset_iff, hi, hj]) (by simp),
    rfl, rfl⟩

/-- A cocycle extends from the edges to all paths. -/
theorem exists_pathTransport (c : SimplicialCocycle
    (realise K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex.addSingletons G) :
    ∃ F : PathTransport (realise K.toPreAbstractSimplicialComplex).space G,
      ∀ a b, {a, b} ∈ (realise K.toPreAbstractSimplicialComplex).faces → ∀ y z (γ : Path y z),
        IsStraight a b γ → F.toFun γ = c a b := by
  obtain ⟨c', hc⟩ := exists_cocycle c
  rw [space_realise K]
  choose v hv using K.exists_mem_openStar
  have hφ : IsLocalCocycle fun y z => c' (v y) (v z) := by
    refine ⟨fun y => c'.map_self _, fun y => ?_⟩
    filter_upwards [(K.isOpen_openStar _).mem_nhds (hv y)] with z hz
    filter_upwards [(K.isOpen_openStar _).mem_nhds hz, (K.isOpen_openStar _).mem_nhds (hv z)]
      with w hw hw'
    exact (cocycle_mul c' hw hw' (hv w)).symm
  refine ⟨hφ.pathTransport, fun a b hab y z γ hγ => ?_⟩
  obtain ⟨i, j, hij, rfl, rfl⟩ := exists_eq_corner hab
  have hγ' : ∀ t, (γ t).1 = (1 - t : ℝ) • Pi.single i 1 + (t : ℝ) • Pi.single j 1 := fun t =>
    (hγ t).trans (AffineMap.lineMap_apply_module _ _ _)
  have hmem : ∀ t, v (γ t) ∈ ({i, j} : Finset V) := fun t => by
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    have h1 : 0 < (γ t).1 (v (γ t)) := hv (γ t)
    rw [hγ'] at h1
    simp [h.1, h.2] at h1
  rw [hφ.pathTransport_toFun γ (fun t => c' i (v (γ t))) fun t => .of_forall fun s => ?_]
  · have key {w : K.stdRealization} {i : V} (hw : w.1 = Pi.single i 1) : v w = i := by
      by_contra h
      have h1 : 0 < w.1 (v w) := hv w
      rw [hw, Pi.single_eq_of_ne h] at h1
      exact lt_irrefl _ h1
    have h0 : v (γ 0) = i := key (by simpa using hγ' 0)
    have h1 : v (γ 1) = j := key (by simpa using hγ' 1)
    have h2 : c' i i = 1 := c'.map_self i
    rw [h0, h1, h2, ← hc i j hij]
    simp
  · exact (c'.mul_apply hij (by simp) (hmem t) (hmem s)).symm

/-- A path transport with values in a commutative group is a homomorphism on the loops. -/
theorem exists_hom {X : Type*} [TopologicalSpace X] {G : Type*} [CommGroup G]
    (F : PathTransport X G) (x : X) :
    ∃ φ : FundamentalGroup X x →* G, ∀ γ : Path x x, φ (.fromPath (.mk γ)) = F.toFun γ :=
  ⟨{ toFun := fun γ => F.loopHom x (.op γ)
     map_one' := map_one _
     map_mul' := fun γ γ' => by rw [MulOpposite.op_mul, map_mul, mul_comm] }, fun _ => rfl⟩

/-! ### The hollow triangle -/

/-- The hollow triangle, as an abstract complex. -/
def triangleBoundary : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, (Finset.card_le_card hts).trans hs.2⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

/-- The hollow triangle with the basis vectors for its vertices. -/
noncomputable abbrev hollowTriangle : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) :=
  realise triangleBoundary.toPreAbstractSimplicialComplex

/-- Any two vertices of the hollow triangle span a simplex. -/
theorem pair_mem_hollowTriangle (i j : Fin 3) : {corner i, corner j} ∈ hollowTriangle.faces :=
  mem_faces_realise_iff.2 ⟨{i, j}, ⟨by simp, Finset.card_le_two⟩, by simp [Finset.image_insert]⟩

/-- The sides of the hollow triangle run around it. -/
theorem exists_triangle_paths :
    ∃ (x y z : hollowTriangle.space) (p : Path x y) (q : Path y z) (r : Path z x),
      IsStraight (corner 0) (corner 1) p ∧ IsStraight (corner 1) (corner 2) q ∧
        IsStraight (corner 2) (corner 0) r := by
  have hseg (i j : Fin 3) (t : I) :
      AffineMap.lineMap (corner i : Fin 3 → ℝ) (corner j) (t : ℝ) ∈ hollowTriangle.space :=
    hollowTriangle.convexHull_subset_space (pair_mem_hollowTriangle i j)
      ((convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) t.2)
  let pt (i : Fin 3) : hollowTriangle.space := ⟨corner i, by simpa using hseg i i 0⟩
  let side (i j : Fin 3) : Path (pt i) (pt j) :=
    { toFun := fun t => ⟨_, hseg i j t⟩
      continuous_toFun := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simp [pt])
      target' := Subtype.ext (by simp [pt]) }
  exact ⟨_, _, _, side 0 1, side 1 2, side 2 0, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A function of two vertices that adds up on the edges is an integral cocycle of the hollow
triangle. -/
theorem exists_triangle_cocycle {n : Fin 3 → Fin 3 → ℤ}
    (hn : ∀ a b c, ({a, b, c} : Finset (Fin 3)).card ≤ 2 → n a b + n b c = n a c) :
    ∃ c : SimplicialCocycle hollowTriangle.toPreAbstractSimplicialComplex.addSingletons
      (Multiplicative ℤ), ∀ i j, c (corner i) (corner j) = .ofAdd (n i j) := by
  have hinv : Function.LeftInverse (Function.invFun corner) (corner : Fin 3 → Fin 3 → ℝ) :=
    Function.leftInverse_invFun corner_injective
  obtain ⟨c, hc, -⟩ := (SimplicialCocycle.existsUnique_iff
    (K := hollowTriangle.toPreAbstractSimplicialComplex.addSingletons)
    (z := fun a b => Multiplicative.ofAdd
      (n (Function.invFun corner a) (Function.invFun corner b)))).2 (by
    rintro s (hs | ⟨v, rfl⟩) a ha b hb d hd
    · obtain ⟨t, ht, rfl⟩ := mem_faces_realise_iff.1 hs
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hd
      rw [hinv, hinv, hinv]
      exact congrArg Multiplicative.ofAdd (hn i j k ((Finset.card_le_card
        (by simp [Finset.insert_subset_iff, hi, hj, hk])).trans ht.2))
    · obtain rfl := Finset.mem_singleton.1 ha
      obtain rfl := Finset.mem_singleton.1 hb
      obtain rfl := Finset.mem_singleton.1 hd
      exact congrArg Multiplicative.ofAdd (hn _ _ _ (by simp)))
  exact ⟨c, fun i j => (hc _ _ (Or.inl (pair_mem_hollowTriangle i j))).trans (by rw [hinv, hinv])⟩

end Published3.SimplicialComplex
