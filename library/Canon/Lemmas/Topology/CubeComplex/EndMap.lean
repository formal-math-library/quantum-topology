/-
Combinatorial maps on ends of edges.
-/
import Canon.Lemmas.Topology.CubeComplex.Combinatorial
import Canon.Lemmas.Topology.CubeComplex.Sides
import Canon.Topology.CATZeroCubeComplex

/-!
# Combinatorial maps on ends

A combinatorial map carries every end of an edge to one end, a side at a corner of a cube to a
side at the corresponding corner of the image cube, and therefore opposite and parallel edges to
opposite and parallel ones.
-/

universe u v w

namespace CubeComplex

namespace CubeIsometry

variable {n : ℕ}

/-- The corner to which an isometry of the cube sends a corner. -/
def cornerImage (σ : CubeIsometry n) (c : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (σ.flip i) (c (σ.perm i))

/-- An isometry of the cube sends corners to corners. -/
theorem apply_corner (σ : CubeIsometry n) (c : Fin n → Bool) :
    σ.apply (corner c) = corner (σ.cornerImage c) :=
  funext fun i => turn_endPoint (σ.flip i) (c (σ.perm i))

/-- Reflecting a corner in one direction commutes with an isometry. -/
theorem cornerImage_update (σ : CubeIsometry n) (c : Fin n → Bool) (i : Fin n) :
    σ.cornerImage (Function.update c (σ.perm i) (!c (σ.perm i))) =
      Function.update (σ.cornerImage c) i (!σ.cornerImage c i) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [cornerImage]
  · simp [cornerImage, Function.update_of_ne hj, σ.perm.injective.ne hj]

/-- The corner of the inverse image goes to the corner. -/
theorem cornerImage_symm (σ : CubeIsometry n) (c : Fin n → Bool) :
    σ.cornerImage (σ.symm.cornerImage c) = c := by
  funext i
  simp [cornerImage, symm]

/-- An isometry on a point of a side. -/
theorem apply_update (σ : CubeIsometry n) (c : Fin n → Bool) (i : Fin n) (t : unitInterval) :
    σ.apply (Function.update (corner c) (σ.perm i) (turn (c (σ.perm i)) t)) =
      Function.update (corner (σ.cornerImage c)) i (turn (σ.cornerImage c i) t) := by
  funext j
  show turn (σ.flip j) _ = _
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, Function.update_self, cornerImage, turn_xor]
  · rw [Function.update_of_ne (σ.perm.injective.ne hj), Function.update_of_ne hj]
    exact turn_endPoint _ _

end CubeIsometry

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- An end is determined by the parametrised edge that starts there. -/
theorem End.eq_of_map_turn {a b : K.End}
    (h : ∀ t, K.map a.1 (fun _ => turn a.2 t) = K.map b.1 fun _ => turn b.2 t) : a = b := by
  have hu : ∀ t : unitInterval, Function.update (corner fun _ : Fin 1 => a.2) 0 (turn a.2 t) =
      fun _ => turn a.2 t := fun t => funext fun j => by
    rw [Subsingleton.elim j 0, Function.update_self]
  refine IsEdgeAt.unique K (e := a.1) (c := fun _ => a.2) (i := 0) (fun t => ?_) fun t => ?_
  · exact congrArg (K.map a.1) (hu t)
  · exact (congrArg (K.map a.1) (hu t)).trans (h t)

/-- Opposite edges are opposite in either order. -/
theorem IsOpposite.symm {a b : K.End} (h : K.IsOpposite a b) : K.IsOpposite b a := by
  obtain ⟨e, c, i, j, hij, hi, hj⟩ := h
  refine ⟨e, Function.update c j (!c j), i, j, hij, hj, ?_⟩
  simpa using hi

/-- Two ends at one corner start at one vertex. -/
theorem Adjacent.origin_eq {a b : K.End} (h : K.Adjacent a b) : a.origin = b.origin := by
  obtain ⟨-, e, c, hc⟩ := h
  obtain ⟨i, hi⟩ : a ∈ K.endsAt e c := hc ▸ Set.mem_insert a {b}
  obtain ⟨j, hj⟩ : b ∈ K.endsAt e c := hc ▸ Set.mem_insert_of_mem a rfl
  rw [hi.eq_side, hj.eq_side, origin_side, origin_side]

variable {Y : Type v} [TopologicalSpace Y] {L : CubeComplex Y} {f : X → Y}

/-- The parametrised edge of an end goes to that of an end. -/
theorem IsCombinatorialMap.exists_end (hf : K.IsCombinatorialMap L f) (a : K.End) :
    ∃ a' : L.End,
      ∀ t, f (K.map a.1 fun _ => turn a.2 t) = L.map a'.1 fun _ => turn a'.2 t := by
  obtain ⟨e', σ, h⟩ := hf 1 a.1
  refine ⟨(e', xor (σ.flip 0) a.2), fun t => (h _).trans (congrArg (L.map e') ?_)⟩
  funext j
  rw [Subsingleton.elim j 0, turn_xor]
  rfl

/-- The end to which a combinatorial map carries an end. -/
noncomputable def IsCombinatorialMap.mapEnd (hf : K.IsCombinatorialMap L f) (a : K.End) :
    L.End :=
  (hf.exists_end a).choose

namespace IsCombinatorialMap

variable (hf : K.IsCombinatorialMap L f)

/-- The defining property of the image of an end. -/
theorem map_turn (a : K.End) (t : unitInterval) :
    f (K.map a.1 fun _ => turn a.2 t) = L.map (hf.mapEnd a).1 fun _ => turn (hf.mapEnd a).2 t :=
  (hf.exists_end a).choose_spec t

/-- An end with the defining property is the image. -/
theorem mapEnd_eq {a : K.End} {a' : L.End}
    (h : ∀ t, f (K.map a.1 fun _ => turn a.2 t) = L.map a'.1 fun _ => turn a'.2 t) :
    hf.mapEnd a = a' :=
  End.eq_of_map_turn fun t => (hf.map_turn a t).symm.trans (h t)

/-- The vertex of the image of an end is the image of its vertex. -/
theorem origin_mapEnd (a : K.End) : (hf.mapEnd a).origin = f a.origin := by
  have h := hf.map_turn a (endPoint false)
  simpa [End.origin] using h.symm

/-- A reversed end goes to the reversed image. -/
theorem mapEnd_reverse (a : K.End) : hf.mapEnd a.reverse = (hf.mapEnd a).reverse :=
  hf.mapEnd_eq fun t => by
    have h := hf.map_turn a (unitInterval.symm t)
    have e : ∀ b : Bool, turn b (unitInterval.symm t) = turn (!b) t := fun b => by
      cases b <;> simp [turn]
    simpa [End.reverse, e] using h

/-- The image of a side at a corner is the side at the image corner. -/
theorem mapEnd_side {n : ℕ} {e : K.cell n} {e' : L.cell n} {σ : CubeIsometry n}
    (h : ∀ x, f (K.map e x) = L.map e' (σ.apply x)) (c : Fin n → Bool) (i : Fin n) :
    hf.mapEnd (K.side e c (σ.perm i)) = L.side e' (σ.cornerImage c) i :=
  hf.mapEnd_eq fun t => by
    refine Eq.trans ?_ (L.isEdgeAt_side e' (σ.cornerImage c) i t)
    refine Eq.trans (congrArg f (K.isEdgeAt_side e c (σ.perm i) t).symm) ?_
    exact (h _).trans (congrArg (L.map e') (σ.apply_update c i t))

/-- The ends at the image corner are the images of the ends at a corner. -/
theorem image_endsAt {n : ℕ} {e : K.cell n} {e' : L.cell n} {σ : CubeIsometry n}
    (h : ∀ x, f (K.map e x) = L.map e' (σ.apply x)) (c : Fin n → Bool) :
    hf.mapEnd '' K.endsAt e c = L.endsAt e' (σ.cornerImage c) := by
  rw [endsAt_eq_range, endsAt_eq_range, ← Set.range_comp]
  ext b
  simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ => ⟨σ.perm.symm j, by
      rw [← hj, ← hf.mapEnd_side h c, Equiv.apply_symm_apply]⟩,
    fun ⟨i, hi⟩ => ⟨σ.perm i, by rw [hf.mapEnd_side h c i, hi]⟩⟩

/-- The images of opposite edges are opposite. -/
theorem mapEnd_isOpposite {a b : K.End} (hab : K.IsOpposite a b) :
    L.IsOpposite (hf.mapEnd a) (hf.mapEnd b) := by
  obtain ⟨e, c, i, j, hij, ha, hb⟩ := hab
  obtain rfl := ha.eq_side
  obtain rfl := hb.eq_side
  obtain ⟨e', σ, h⟩ := hf 2 e
  refine ⟨e', σ.cornerImage c, σ.perm.symm i, σ.perm.symm j, σ.perm.symm.injective.ne hij,
    ?_, ?_⟩
  · have := hf.mapEnd_side h c (σ.perm.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    exact L.isEdgeAt_side e' _ _
  · have := hf.mapEnd_side h (Function.update c j (!c j)) (σ.perm.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    have hc := σ.cornerImage_update c (σ.perm.symm j)
    rw [Equiv.apply_symm_apply] at hc
    rw [hc]
    exact L.isEdgeAt_side e' _ _

/-- The images of parallel edges are parallel. -/
theorem mapEnd_parallel {a b : K.End} (hab : K.Parallel a b) :
    L.Parallel (hf.mapEnd a) (hf.mapEnd b) := by
  induction hab with
  | rel a b h => exact .rel _ _ (hf.mapEnd_isOpposite h)
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- The images of edges of one hyperplane lie in one hyperplane. -/
theorem mapEnd_sameHyperplane {a b : K.End} (hab : K.SameHyperplane a b) :
    L.SameHyperplane (hf.mapEnd a) (hf.mapEnd b) :=
  hab.imp hf.mapEnd_parallel fun h => hf.mapEnd_reverse b ▸ hf.mapEnd_parallel h

/-- Adjacent ends with different images have adjacent images. -/
theorem mapEnd_adjacent {a b : K.End} (hab : K.Adjacent a b)
    (hne : hf.mapEnd a ≠ hf.mapEnd b) : L.Adjacent (hf.mapEnd a) (hf.mapEnd b) := by
  obtain ⟨-, e, c, hc⟩ := hab
  obtain ⟨e', σ, h⟩ := hf 2 e
  exact ⟨hne, e', σ.cornerImage c, by rw [← hf.image_endsAt h, hc, Set.image_pair]⟩

end IsCombinatorialMap

end CubeComplex
