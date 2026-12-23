import Canon.Topology.SpecialCubeComplex
import Canon.Lemmas.Topology.CubeComplex.Edge
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.SuccPredOrder
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Connected.PathConnected

/-!
# The Salvetti complex of a finite graph

For a finite simple graph `G` on the vertices `V` the Salvetti complex is the union of the
coordinate subtori of `(ℝ/ℤ)ⱽ` that belong to the cliques of `G`. It is a cube complex with one
vertex and one `n`-cube for each clique of `n` vertices, and it is special.

## Main results

* `CubeComplex.Salvetti.complex`: the cube complex.
* `CubeComplex.Salvetti.sameHyperplane_iff`, `CubeComplex.Salvetti.adjacent_iff`: its hyperplanes
  are the vertices of `G`, and two of them cross exactly at the edges of `G`.
* `CubeComplex.Salvetti.isSpecial`: it is special.
-/

noncomputable section

universe u

namespace CubeComplex.Salvetti

variable {V : Type u} (G : SimpleGraph V)

/-- The space of the Salvetti complex: the points of the torus `(ℝ/ℤ)ⱽ` whose nonzero coordinates
form a clique. -/
abbrev Space : Type u :=
  {x : V → UnitAddCircle // G.IsClique {v | x v ≠ 0}}

/-- A point of the interval as a point of the circle. -/
def toCircle (t : unitInterval) : UnitAddCircle :=
  ((t : ℝ) : UnitAddCircle)

/-- The two end points of the interval go to the base point of the circle. -/
theorem toCircle_endPoint (b : Bool) : toCircle (endPoint b) = 0 := by
  cases b <;> simp [toCircle, endPoint]

/-- An inner point of the interval does not go to the base point. -/
theorem toCircle_ne_zero {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    toCircle t ≠ 0 := by
  intro h
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ)) (x := (t : ℝ))
    (y := 0) (by constructor <;> linarith) (by constructor <;> norm_num)).1 (h.trans (by simp))
  linarith

variable [LinearOrder V]

/-- A cube of dimension `n`: a clique of `n` vertices, in increasing order. -/
abbrev Cell (n : ℕ) : Type u :=
  {f : Fin n ↪o V // G.IsClique (Set.range f)}

variable {G}

/-- The coordinates of a point of a cube of the Salvetti complex. -/
def coord {n : ℕ} (e : Cell G n) (x : Cube n) : V → UnitAddCircle :=
  Function.extend e.1 (fun i => toCircle (x i)) fun _ => 0

/-- A coordinate in the clique of a cube. -/
@[simp]
theorem coord_apply {n : ℕ} (e : Cell G n) (x : Cube n) (i : Fin n) :
    coord e x (e.1 i) = toCircle (x i) :=
  e.1.injective.extend_apply _ _ i

/-- A coordinate outside the clique of a cube. -/
theorem coord_of_forall_ne {n : ℕ} (e : Cell G n) (x : Cube n) {v : V} (h : ∀ i, e.1 i ≠ v) :
    coord e x v = 0 :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi

/-- The nonzero coordinates of a point of a cube lie in its clique. -/
theorem support_coord_subset {n : ℕ} (e : Cell G n) (x : Cube n) :
    {v | coord e x v ≠ 0} ⊆ Set.range e.1 := fun v hv => by
  by_contra h
  exact hv (coord_of_forall_ne e x fun i hi => h ⟨i, hi⟩)

/-- The nonzero coordinates of an interior point are exactly its clique. -/
theorem support_coord_of_isInterior {n : ℕ} (e : Cell G n) {x : Cube n} (hx : IsInterior x) :
    {v | coord e x v ≠ 0} = Set.range e.1 := by
  refine (support_coord_subset e x).antisymm ?_
  rintro _ ⟨i, rfl⟩
  change coord e x (e.1 i) ≠ 0
  rw [coord_apply]
  exact toCircle_ne_zero (hx i).1 (hx i).2

/-- The characteristic map of a cube. -/
def cubeMap {n : ℕ} (e : Cell G n) : C(Cube n, Space G) where
  toFun x := ⟨coord e x, e.2.subset (support_coord_subset e x)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    by_cases h : ∃ i, e.1 i = v
    · obtain ⟨i, rfl⟩ := h
      simp only [coord_apply]
      exact (AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_subtype_val.comp (continuous_apply i))
    · push Not at h
      simp only [coord_of_forall_ne e _ h]
      exact continuous_const

/-- The characteristic map in coordinates. -/
theorem cubeMap_val {n : ℕ} (e : Cell G n) (x : Cube n) : (cubeMap e x).1 = coord e x :=
  rfl

/-- The face of a cube: the clique without one of its vertices. -/
def face {n : ℕ} (e : Cell G (n + 1)) (i : Fin (n + 1)) : Cell G n :=
  ⟨(Fin.succAboveOrderEmb i).trans e.1, e.2.subset (by
    rintro _ ⟨k, rfl⟩
    exact ⟨i.succAbove k, rfl⟩)⟩

/-- The restriction of a characteristic map to a face is that of the smaller clique. -/
theorem cubeMap_faceInclusion {n : ℕ} (e : Cell G (n + 1)) (i : Fin (n + 1)) (b : Bool)
    (x : Cube n) : cubeMap e (faceInclusion i b x) = cubeMap (face e i) x := by
  refine Subtype.ext (funext fun v => ?_)
  simp only [cubeMap_val]
  by_cases h : ∃ k, e.1 k = v
  · obtain ⟨k, rfl⟩ := h
    rw [coord_apply]
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
    · rw [coord_of_forall_ne (face e k) x fun l hl =>
        k.succAbove_ne l (e.1.injective hl)]
      simp [faceInclusion, toCircle_endPoint]
    · refine Eq.trans ?_ (coord_apply (face e i) x l).symm
      simp [faceInclusion]
  · push Not at h
    rw [coord_of_forall_ne e _ h, coord_of_forall_ne (face e i) x fun l hl => h _ hl]

/-- Two interior points of cubes with one image are the same point of the same cube. -/
theorem eq_of_cubeMap_eq {n m : ℕ} {e : Cell G n} {f : Cell G m} {x : Cube n} {y : Cube m}
    (hx : IsInterior x) (hy : IsInterior y) (h : cubeMap e x = cubeMap f y) :
    (⟨n, e, x⟩ : Σ k, Cell G k × Cube k) = ⟨m, f, y⟩ := by
  have hc : coord e x = coord f y := congrArg Subtype.val h
  have hr : Set.range e.1 = Set.range f.1 := by
    rw [← support_coord_of_isInterior e hx, ← support_coord_of_isInterior f hy, hc]
  have hn : n = m := by
    have h1 : ∀ {k : ℕ} (g : Fin k ↪o V), (Set.range g).ncard = k := fun g => by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ g.injective, Set.ncard_univ,
        Nat.card_fin]
    rw [← h1 e.1, hr, h1]
  subst hn
  obtain rfl : e = f := Subtype.ext (OrderEmbedding.range_inj.1 hr)
  have hxy : x = y := funext fun i => by
    have hi : coord e x (e.1 i) = coord e y (e.1 i) := congrFun hc _
    rw [coord_apply, coord_apply] at hi
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
      ⟨(hx i).1.le, by linarith [(hx i).2]⟩ ⟨(hy i).1.le, by linarith [(hy i).2]⟩).1 hi)
  rw [hxy]

variable [Fintype V] (G)

open scoped Classical in
/-- Every point is the image of an interior point of the cube of its nonzero coordinates. -/
theorem exists_interior_preimage (z : Space G) :
    ∃ (n : ℕ) (e : Cell G n) (x : Cube n), IsInterior x ∧ cubeMap e x = z := by
  set s : Finset V := Finset.univ.filter fun v => z.1 v ≠ 0 with hs
  have hrange : Set.range (s.orderEmbOfFin rfl) = {v | z.1 v ≠ 0} := by
    rw [Finset.range_orderEmbOfFin]
    ext v
    simp [hs]
  let e : Cell G s.card := ⟨s.orderEmbOfFin rfl, hrange ▸ z.2⟩
  have hne : ∀ i, z.1 (e.1 i) ≠ 0 := fun i => by
    have := Set.mem_range_self (f := s.orderEmbOfFin rfl) i
    rw [hrange] at this
    exact this
  let r : Fin s.card → ℝ := fun i => (AddCircle.equivIco 1 0 (z.1 (e.1 i)) : ℝ)
  have hr : ∀ i, ((r i : ℝ) : UnitAddCircle) = z.1 (e.1 i) := fun i =>
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _
  have hr0 : ∀ i, r i ∈ Set.Ico (0 : ℝ) (0 + 1) := fun i =>
    (AddCircle.equivIco (1 : ℝ) 0 (z.1 (e.1 i))).2
  let x : Cube s.card := fun i =>
    ⟨r i, (hr0 i).1, le_of_lt (lt_of_lt_of_eq (hr0 i).2 (zero_add 1))⟩
  refine ⟨_, e, x, fun i => ⟨(hr0 i).1.lt_of_ne fun h => hne i ?_,
    lt_of_lt_of_eq (hr0 i).2 (zero_add 1)⟩, Subtype.ext (funext fun v => ?_)⟩
  · rw [← hr i, ← h]
    simp
  · rw [cubeMap_val]
    by_cases h : ∃ i, e.1 i = v
    · obtain ⟨i, rfl⟩ := h
      rw [coord_apply]
      exact hr i
    · push Not at h
      rw [coord_of_forall_ne e x h]
      by_contra hv
      obtain ⟨i, hi⟩ : v ∈ Set.range (s.orderEmbOfFin rfl) := hrange ▸ fun h' => hv h'.symm
      exact h i hi

/-- The Salvetti complex of a finite graph, as a cube complex. -/
def complex : CubeComplex (Space G) where
  cell := Cell G
  map e := cubeMap e
  exists_face e i b := ⟨face e i, ⟨1, fun _ => false⟩, fun x => cubeMap_faceInclusion e i b x⟩
  existsUnique_interior z := by
    obtain ⟨n, e, x, hx, hz⟩ := exists_interior_preimage G z
    refine ⟨⟨n, e, x⟩, ⟨hx, hz⟩, ?_⟩
    rintro ⟨m, f, y⟩ ⟨hy, hyz⟩
    exact eq_of_cubeMap_eq hy hx (hyz.trans hz.symm)
  isClosed_of_preimage s h := by
    classical
    have hs : s = ⋃ p : Σ n : Fin (Fintype.card V + 1), Cell G n.1,
        cubeMap p.2 '' (cubeMap p.2 ⁻¹' s) := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      refine ⟨fun hz => ?_, fun ⟨p, x, hx, hxz⟩ => hxz ▸ hx⟩
      obtain ⟨n, e, x, -, hxz⟩ := exists_interior_preimage G z
      have hn : n ≤ Fintype.card V := by
        simpa using Fintype.card_le_of_injective _ e.1.injective
      exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, e⟩, x, hxz ▸ hz, hxz⟩
    rw [hs]
    exact isClosed_iUnion_of_finite fun p =>
      ((h p.1 p.2).isCompact.image (cubeMap p.2).continuous).isClosed
  finiteDimensional := ⟨Fintype.card V, fun n hn => ⟨fun e => by
    have := Fintype.card_le_of_injective _ e.1.injective
    simp only [Fintype.card_fin] at this
    omega⟩⟩

/-- The Salvetti complex is compact. -/
theorem compactSpace : CompactSpace (Space G) := by
  classical
  constructor
  have h : (Set.univ : Set (Space G)) = ⋃ p : Σ n : Fin (Fintype.card V + 1), Cell G n.1,
      Set.range (cubeMap p.2) := by
    ext z
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    obtain ⟨n, e, x, -, hxz⟩ := exists_interior_preimage G z
    have hn : n ≤ Fintype.card V := by
      simpa using Fintype.card_le_of_injective _ e.1.injective
    exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, e⟩, x, hxz⟩
  rw [h]
  exact isCompact_iUnion fun p => isCompact_range (cubeMap p.2).continuous

/-- The Salvetti complex is connected by paths. -/
theorem pathConnectedSpace : PathConnectedSpace (Space G) := by
  have key : ∀ z : Space G, Joined ⟨fun _ => 0, by simp⟩ z := by
    intro z
    obtain ⟨n, e, x, -, rfl⟩ := exists_interior_preimage G z
    have h0 : cubeMap e (fun _ => 0) = ⟨fun _ => 0, by simp⟩ := by
      refine Subtype.ext (funext fun v => ?_)
      rw [cubeMap_val]
      by_cases h : ∃ i, e.1 i = v
      · obtain ⟨i, rfl⟩ := h
        simp [toCircle]
      · push Not at h
        exact coord_of_forall_ne e _ h
    rw [← h0]
    refine ⟨⟨(cubeMap e).comp ⟨fun t i => t * x i, continuous_pi fun i =>
      Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _⟩, ?_, ?_⟩⟩ <;> simp
  exact ⟨⟨⟨fun _ => 0, by simp⟩⟩, fun y z => (key y).symm.trans (key z)⟩

variable {G}

/-- The edge of a vertex of the graph. -/
def loopCell (v : V) : Cell G 1 :=
  ⟨OrderEmbedding.ofStrictMono (fun _ => v) fun a b h =>
    absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl b), by
      refine Set.Pairwise.mono (Set.range_subset_iff.2 fun _ => ?_) (Set.pairwise_singleton v _)
      exact Set.mem_singleton v⟩

/-- The end `b` of the edge of the vertex `v`. -/
def endOf (v : V) (b : Bool) : (complex G).End :=
  (loopCell v, b)

/-- The vertex of the graph to which an end belongs. -/
def direction (a : (complex G).End) : V :=
  (a.1 : Cell G 1).1 0

/-- The vertex of `endOf`. -/
@[simp]
theorem direction_endOf (v : V) (b : Bool) : direction (G := G) (endOf v b) = v :=
  rfl

/-- An end is determined by its vertex of the graph and its side. -/
theorem endOf_direction (a : (complex G).End) : endOf (direction a) a.2 = a := by
  refine Prod.ext (Subtype.ext ?_) rfl
  ext i
  rw [Fin.fin_one_eq_zero i]
  rfl

/-- The ends are two for each vertex of the graph. -/
theorem endOf_bijective : Function.Bijective fun p : V × Bool => endOf (G := G) p.1 p.2 := by
  refine ⟨fun p q h => Prod.ext (congrArg direction (h : endOf p.1 p.2 = endOf q.1 q.2))
    (congrArg Prod.snd (h : endOf p.1 p.2 = endOf q.1 q.2) : _), fun a => ⟨(direction a, a.2), ?_⟩⟩
  · exact endOf_direction a

/-- The sides of a cube at a corner are the ends of its vertices on the sides of the corner. -/
theorem isEdgeAt_iff {n : ℕ} (e : Cell G n) (c : Fin n → Bool) (i : Fin n)
    (a : (complex G).End) : (complex G).IsEdgeAt e c i a ↔ a = endOf (e.1 i) (c i) := by
  have h : (complex G).IsEdgeAt e c i (endOf (e.1 i) (c i)) := by
    intro t
    refine Subtype.ext (funext fun v => ?_)
    change coord e (Function.update (corner c) i (if c i then unitInterval.symm t else t)) v =
      coord (loopCell (G := G) (e.1 i)) (fun _ => if c i then unitInterval.symm t else t) v
    by_cases hvi : v = e.1 i
    · subst hvi
      rw [coord_apply, Function.update_self]
      exact (coord_apply (loopCell (G := G) (e.1 i))
        (fun _ => if c i then unitInterval.symm t else t) 0).symm
    · rw [coord_of_forall_ne (loopCell (G := G) (e.1 i)) _ fun _ => Ne.symm hvi]
      by_cases hv : ∃ k, e.1 k = v
      · obtain ⟨k, rfl⟩ := hv
        have hki : k ≠ i := fun hk => hvi (hk ▸ rfl)
        rw [coord_apply, Function.update_of_ne hki]
        exact toCircle_endPoint _
      · push Not at hv
        exact coord_of_forall_ne e _ hv
  exact ⟨fun ha => IsEdgeAt.unique _ ha h, fun ha => ha ▸ h⟩

/-- The ends at a corner of a cube. -/
theorem endsAt_eq {n : ℕ} (e : Cell G n) (c : Fin n → Bool) :
    (complex G).endsAt e c = Set.range fun i => endOf (e.1 i) (c i) := by
  ext a
  exact ⟨fun ⟨i, hi⟩ => ⟨i, ((isEdgeAt_iff e c i a).1 hi).symm⟩,
    fun ⟨i, hi⟩ => ⟨i, (isEdgeAt_iff e c i a).2 hi.symm⟩⟩

/-- Ends with pairwise joined vertices are the ends at a corner of a cube. -/
theorem exists_endsAt_eq (s : Finset (complex G).End)
    (hs : (s : Set (complex G).End).Pairwise fun a b => G.Adj (direction a) (direction b))
    {n : ℕ} (hn : s.card = n) :
    ∃ (e : Cell G n) (c : Fin n → Bool), (complex G).endsAt e c = s := by
  classical
  have hinj : Set.InjOn direction (s : Set (complex G).End) := fun a ha b hb h =>
    by_contra fun hab => (hs ha hb hab).ne h
  set t : Finset V := s.image direction with ht
  have hcard : t.card = n := by rw [ht, Finset.card_image_of_injOn hinj, hn]
  have hrange : Set.range (t.orderEmbOfFin hcard) = direction '' (s : Set (complex G).End) := by
    rw [Finset.range_orderEmbOfFin, ht, Finset.coe_image]
  let e : Cell G n := ⟨t.orderEmbOfFin hcard, by
    rw [hrange]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact hs ha hb fun h => hne (congrArg direction h)⟩
  have hmem : ∀ i, ∃ a ∈ s, direction a = e.1 i := fun i => by
    have := Set.mem_range_self (f := t.orderEmbOfFin hcard) i
    rw [hrange] at this
    obtain ⟨a, ha, h⟩ := this
    exact ⟨a, ha, h⟩
  choose g hgs hgd using hmem
  refine ⟨e, fun i => (g i).2, ?_⟩
  have hg : ∀ i, endOf (e.1 i) (g i).2 = g i := fun i => by rw [← hgd i, endOf_direction]
  rw [endsAt_eq]
  simp only [hg]
  refine Set.Subset.antisymm (Set.range_subset_iff.2 hgs) fun a ha => ?_
  obtain ⟨i, hi⟩ : direction a ∈ Set.range (t.orderEmbOfFin hcard) := hrange ▸ ⟨a, ha, rfl⟩
  exact ⟨i, hinj (hgs i) ha ((hgd i).trans hi)⟩

/-- Two ends span a square exactly when their vertices are joined in the graph. -/
theorem adjacent_iff (a b : (complex G).End) :
    (complex G).Adjacent a b ↔ G.Adj (direction a) (direction b) := by
  classical
  constructor
  · rintro ⟨hne, e, c, h⟩
    replace h := (endsAt_eq (e : Cell G 2) c).symm.trans h
    obtain ⟨i, hi⟩ : a ∈ Set.range fun i => endOf ((e : Cell G 2).1 i) (c i) :=
      h ▸ Set.mem_insert a _
    obtain ⟨j, hj⟩ : b ∈ Set.range fun i => endOf ((e : Cell G 2).1 i) (c i) :=
      h ▸ Set.mem_insert_of_mem a rfl
    subst hi hj
    exact (e : Cell G 2).2 (Set.mem_range_self i) (Set.mem_range_self j)
      fun hij => hne (by rw [(e : Cell G 2).1.injective hij])
  · intro h
    have hne : a ≠ b := fun hab => h.ne (congrArg direction hab)
    obtain ⟨e, c, hec⟩ := exists_endsAt_eq ({a, b} : Finset (complex G).End) (by
      simp only [Finset.coe_insert, Finset.coe_singleton]
      exact Set.pairwise_pair.2 fun _ => ⟨h, h.symm⟩) (Finset.card_pair hne)
    exact ⟨hne, e, c, by simpa using hec⟩

/-- The complex has one vertex. -/
theorem origin_eq (a b : (complex G).End) : End.origin a = End.origin b := by
  have key : ∀ (e : Cell G 1) (d : Bool),
      (cubeMap e fun _ => endPoint d).1 = fun _ => (0 : UnitAddCircle) := fun e d =>
    funext fun v => by
      rw [cubeMap_val]
      by_cases h : ∃ i, e.1 i = v
      · obtain ⟨i, rfl⟩ := h
        rw [coord_apply]
        exact toCircle_endPoint _
      · push Not at h
        exact coord_of_forall_ne _ _ h
  exact Subtype.ext ((key a.1 a.2).trans (key b.1 b.2).symm)

/-- Parallel oriented edges are equal. -/
theorem parallel_iff (a b : (complex G).End) : (complex G).Parallel a b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ Relation.EqvGen.refl a⟩
  induction h with
  | rel a b h =>
    obtain ⟨e, c, i, j, hij, ha, hb⟩ := h
    replace ha := (isEdgeAt_iff (e : Cell G 2) _ _ _).1 ha
    replace hb := (isEdgeAt_iff (e : Cell G 2) _ _ _).1 hb
    rw [ha, hb, Function.update_of_ne hij]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The hyperplanes correspond to the vertices of the graph. -/
theorem sameHyperplane_iff (a b : (complex G).End) :
    (complex G).SameHyperplane a b ↔ direction a = direction b := by
  rw [SameHyperplane, parallel_iff, parallel_iff]
  constructor
  · rintro (rfl | rfl) <;> rfl
  · intro h
    rw [← endOf_direction a, ← endOf_direction b, h]
    generalize a.2 = x
    generalize b.2 = y
    cases x <;> cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Some square is crossed by the hyperplanes of two ends exactly when their vertices are joined
in the graph: the crossing graph of the hyperplanes is the graph. -/
theorem crossing_iff (a b : (complex G).End) :
    (∃ a' b', (complex G).Adjacent a' b' ∧ (complex G).SameHyperplane a a' ∧
      (complex G).SameHyperplane b b') ↔ G.Adj (direction a) (direction b) := by
  constructor
  · rintro ⟨a', b', h, ha, hb⟩
    rw [(sameHyperplane_iff _ _).1 ha, (sameHyperplane_iff _ _).1 hb]
    exact (adjacent_iff _ _).1 h
  · exact fun h => ⟨a, b, (adjacent_iff _ _).2 h, Or.inl (Relation.EqvGen.refl a),
      Or.inl (Relation.EqvGen.refl b)⟩

variable (G)

/-- The Salvetti complex is nonpositively curved. -/
theorem isNonpositivelyCurved : (complex G).IsNonpositivelyCurved := by
  refine ⟨fun n e c i j a hi hj => ?_, fun n e e' c c' h => ?_, fun s _ hp => ?_⟩
  · have := ((isEdgeAt_iff e c i a).1 hi).symm.trans ((isEdgeAt_iff e c j a).1 hj)
    exact (e : Cell G n).1.injective (congrArg direction this)
  · replace h := (endsAt_eq (e : Cell G (n + 1)) c).symm.trans
      (h.trans (endsAt_eq (e' : Cell G (n + 1)) c'))
    have hr : Set.range (e : Cell G (n + 1)).1 = Set.range (e' : Cell G (n + 1)).1 := by
      have := congrArg (Set.image direction) h
      simpa [← Set.range_comp, Function.comp_def] using this
    obtain rfl : e = e' := Subtype.ext (OrderEmbedding.range_inj.1 hr)
    refine ⟨rfl, funext fun i => ?_⟩
    obtain ⟨j, hj⟩ : endOf ((e : Cell G (n + 1)).1 i) (c i) ∈
        Set.range fun k => endOf ((e : Cell G (n + 1)).1 k) (c' k) := h ▸ Set.mem_range_self i
    obtain rfl : j = i := (e : Cell G (n + 1)).1.injective (congrArg direction hj)
    exact (congrArg Prod.snd hj).symm
  · obtain ⟨e, c, h⟩ := exists_endsAt_eq s
      (hp.imp fun a b hab => (adjacent_iff a b).1 hab) rfl
    exact ⟨_, e, c, h⟩

/-- The Salvetti complex of a finite graph is special. -/
theorem isSpecial : (complex G).IsSpecial := by
  refine ⟨isNonpositivelyCurved G, fun a h => ?_, ?_, ?_, ?_⟩
  · have := congrArg Prod.snd ((parallel_iff _ _).1 h)
    revert this
    change a.2 = !a.2 → False
    cases a.2 <;> simp
  · rintro ⟨a, b, hab, hs⟩
    exact ((adjacent_iff a b).1 hab).ne ((sameHyperplane_iff a b).1 hs)
  · rintro ⟨a, b, hne, -, hp, -⟩
    exact hne ((parallel_iff a b).1 hp)
  · rintro ⟨a, b, a', b', -, hc, -, hn⟩
    exact hn ((adjacent_iff a b).2 ((crossing_iff a b).1 ⟨a', b', hc⟩))

omit [LinearOrder V] [Fintype V] in
/-- For the complete graph the Salvetti complex is the whole torus. -/
theorem nonempty_homeomorph_top :
    Nonempty (Space (⊤ : SimpleGraph V) ≃ₜ (V → UnitAddCircle)) :=
  ⟨⟨⟨fun x => x.1, fun x => ⟨x, fun _ _ _ _ h => h⟩, fun _ => rfl, fun _ => rfl⟩,
    continuous_subtype_val, continuous_id.subtype_mk _⟩⟩

omit [LinearOrder V] [Fintype V] in
/-- For the graph without edges the Salvetti complex is the wedge of circles: at most one
coordinate is nonzero. -/
theorem subsingleton_support_bot (x : Space (⊥ : SimpleGraph V)) :
    {v | x.1 v ≠ 0}.Subsingleton :=
  fun _ hv _ hw => by_contra fun h => x.2 hv hw h

end CubeComplex.Salvetti

end
