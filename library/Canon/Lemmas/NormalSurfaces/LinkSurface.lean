/-
The linking surface of a vertex drawn at a fixed level.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellCounts
import Canon.Lemmas.NormalSurface.Gluing.LinkCoordinates
import Canon.Lemmas.NormalSurface.Gluing.SphereCriterion
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# The linking surface of a vertex at level three quarters

The points with coordinate `3 / 4` at a corner at a vertex form a linking surface of that vertex:
one flat triangle in each such corner.  Its cells are connected, as the corners at a vertex are
joined across faces, and their Euler characteristic is two exactly when the vertex is spherical.
So it is a sphere then.

## Main results

* `NormalSurfaces.isVertexLink_linkSet`: the surface is the link.
* `NormalSurfaces.nonempty_homeomorph_linkSet`: it is a sphere at a spherical vertex.
-/

open Set Metric TetrahedralGluing NormalSurface

noncomputable section

namespace NormalSurfaces

/-- The flat triangle at height `3 / 4` in the corner `a`. -/
def cornerTriangle (a : Fin 4) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | (x : Fin 4 → ℝ) a = 3 / 4}

/-- The affine function whose zero set is the triangle at a corner. -/
def cornerFunction (a i : Fin 4) : ℝ :=
  if i = a then -1 / 4 else 3 / 4

/-- The value of that function is `3 / 4` less the coordinate at the corner. -/
theorem affineValue_cornerFunction (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    affineValue (cornerFunction a) x = 3 / 4 - (x : Fin 4 → ℝ) a := by
  have h : ∀ i, cornerFunction a i * (x : Fin 4 → ℝ) i =
      3 / 4 * (x : Fin 4 → ℝ) i - if i = a then (x : Fin 4 → ℝ) i else 0 := fun i => by
    unfold cornerFunction
    split_ifs <;> ring
  rw [affineValue, Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    stdSimplex.sum_eq_one x, Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a), mul_one]

/-- The triangle at a corner cuts that corner off. -/
theorem isDiscSeparating_cornerTriangle (a : Fin 4) : IsDiscSeparating {a} (cornerTriangle a) := by
  refine ⟨Homeomorph.refl _, cornerFunction a, fun _ _ => Iff.rfl, fun i hi => ?_, fun i hi => ?_,
    ?_⟩
  · norm_num [cornerFunction, Finset.mem_singleton.1 hi]
  · norm_num [cornerFunction, Finset.notMem_singleton.1 hi]
  · ext x
    simp [cornerTriangle, affineValue_cornerFunction, sub_eq_zero,
      eq_comm (a := (3 / 4 : ℝ))]

/-- Triangles at different corners are disjoint. -/
theorem disjoint_cornerTriangle {a b : Fin 4} (h : a ≠ b) :
    Disjoint (cornerTriangle a) (cornerTriangle b) :=
  disjoint_left.2 fun x (hx : _ = _) (hy : _ = _) => by
    have := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (x : Fin 4 → ℝ) i)
      (Finset.subset_univ {a, b}) fun i _ _ => x.2.1 i).trans_eq (stdSimplex.sum_eq_one x)
    rw [Finset.sum_pair h, hx, hy] at this
    norm_num at this

variable {τ : Type} (g : TetrahedralGluing τ)

/-- A corner off a face and its image across the face lie at one vertex. -/
theorem vertex_vertexMap {t : τ} {i a : Fin 4} (h : i ≠ a) :
    g.vertex (g.partner (t, i)).1 (g.vertexMap (t, i) a) = g.vertex t a :=
  (g.vertex_eq_vertex_iff ((g.partner (t, i)).1, g.vertexMap (t, i) a) (t, a)).2
    (g.endPair_map h h)

/-- The points with coordinate `3 / 4` at a corner at `v`. -/
def linkSet (v : g.space) : Set g.space :=
  {p | Quot.lift (fun q : Σ _ : τ, stdSimplex ℝ (Fin 4) =>
    ∃ a, g.vertex q.1 a = v ∧ q.2 ∈ cornerTriangle a) (fun p q ⟨i, hi, hq, hc⟩ => propext (by
      have hne : ∀ {a}, p.2 ∈ cornerTriangle a → i ≠ a := fun {a} ha e => by
        subst e
        simp only [cornerTriangle, mem_ofPred_eq, hi] at ha
        norm_num at ha
      have hv : ∀ {a}, i ≠ a → g.vertex q.1 (g.vertexMap (p.1, i) a) = g.vertex p.1 a :=
        fun {a} hia => by
          rw [← hq]
          exact vertex_vertexMap g hia
      constructor
      · rintro ⟨a, hva, ha⟩
        exact ⟨g.vertexMap (p.1, i) a, (hv (hne ha)).trans hva, (hc a).trans ha⟩
      · rintro ⟨b, hvb, hb⟩
        obtain ⟨a, rfl⟩ := (g.vertexMap (p.1, i)).surjective b
        have ha : p.2 ∈ cornerTriangle a := (hc a).symm.trans hb
        exact ⟨a, (hv (hne ha)).symm.trans hvb, ha⟩)) p}

/-- The part of the linking surface in a tetrahedron. -/
theorem mem_tetrahedronPart_linkSet {v : g.space} {t : τ} {x : stdSimplex ℝ (Fin 4)} :
    x ∈ g.tetrahedronPart t (linkSet g v) ↔ ∃ a, g.vertex t a = v ∧ x ∈ cornerTriangle a :=
  Iff.rfl

/-- The surface at level `3 / 4` is the link of its vertex. -/
theorem isVertexLink_linkSet (t : τ) (a : Fin 4) :
    g.IsVertexLink (g.vertex t a) (linkSet g (g.vertex t a)) := by
  classical
  refine ⟨⟨t, a, rfl⟩, fun s => ⟨fun b => if g.vertex s b = g.vertex t a then cornerTriangle b
    else ∅, fun b hb => ?_, fun b hb => if_neg hb, fun b c hbc => ?_, ?_⟩⟩
  · simp only [if_pos hb]
    exact isDiscSeparating_cornerTriangle b
  · dsimp only
    split_ifs <;> simp [disjoint_cornerTriangle hbc]
  · ext x
    rw [mem_tetrahedronPart_linkSet]
    simp only [mem_iUnion, mem_ite_empty_right]

/-- The triangle at a corner at a vertex, as a piece of the cells of the link. -/
def cornerPiece (c : τ × Fin 4) : τ × Fin 10 × ℕ :=
  (c.1, c.2.castLE (by norm_num), 0)

open scoped Classical in
/-- The link coordinate at the type of a triangle. -/
theorem linkCoordinates_castLE (v : g.space) (t : τ) (a : Fin 4) :
    g.linkCoordinates v (t, a.castLE (by norm_num)) = if g.vertex t a = v then 1 else 0 := by
  simp [linkCoordinates]

/-- Glued corners at a vertex have adjacent triangles in both directions. -/
theorem piecesAdjacent_cornerPiece {t : τ} {i a : Fin 4} (h : i ≠ a) {v : g.space}
    (hv : g.vertex t a = v) :
    g.PiecesAdjacent (g.linkCoordinates v) (cornerPiece (t, a))
        (cornerPiece ((g.partner (t, i)).1, g.vertexMap (t, i) a)) := by
  have hv' : g.vertex (g.partner (t, i)).1 (g.vertexMap (t, i) a) = v :=
    (vertex_vertexMap g h).trans hv
  have hne : (g.partner (t, i)).2 ≠ g.vertexMap (t, i) a :=
    g.vertexMap_self (t, i) ▸ (g.vertexMap (t, i)).injective.ne h
  refine ⟨i, a, 0, h, ⟨?_, by simp [cornerPiece, arcNumber, h], by simp [cornerPiece, pieceLayer]⟩,
    rfl, ⟨?_, by simp [cornerPiece, arcNumber, hne], by simp [cornerPiece, pieceLayer]⟩⟩
  · simp [cornerPiece, linkCoordinates_castLE, hv]
  · simp [cornerPiece, linkCoordinates_castLE, hv']

/-- The cells of a link are connected. -/
theorem isConnectedCoordinates_linkCoordinates (t : τ) (a : Fin 4) :
    g.IsConnectedCoordinates (g.linkCoordinates (g.vertex t a)) := by
  classical
  set v := g.vertex t a with hv
  refine ⟨⟨(t, a.castLE (by norm_num)), by simp [linkCoordinates_castLE, hv]⟩, ?_⟩
  let R := Relation.ReflTransGen (g.PiecesAdjacent (g.linkCoordinates v))
  have hjoin : ∀ x y : τ × Fin 4 × Fin 4, g.endPair x = g.endPair y → IsVertexPair x →
      g.vertex x.1 x.2.1 = v → R (cornerPiece (x.1, x.2.1)) (cornerPiece (y.1, y.2.1)) ∧
        R (cornerPiece (y.1, y.2.1)) (cornerPiece (x.1, x.2.1)) := by
    intro x y hxy
    induction (Quot.eqvGen_exact hxy) with
    | rel x y h =>
      intro _ hxv
      obtain ⟨i, hi, -, rfl⟩ := h
      refine ⟨.single (piecesAdjacent_cornerPiece g hi hxv), .single ?_⟩
      have hv' : g.vertex (g.partner (x.1, i)).1 (g.vertexMap (x.1, i) x.2.1) = v :=
        (vertex_vertexMap g hi).trans hxv
      have := piecesAdjacent_cornerPiece g (i := (g.partner (x.1, i)).2)
        (g.vertexMap_self (x.1, i) ▸ (g.vertexMap (x.1, i)).injective.ne hi) hv'
      simpa only [Prod.mk.eta, g.partner_partner, g.vertexMap_partner, Equiv.Perm.coe_inv,
        Equiv.symm_apply_apply] using this
    | refl x => exact fun _ _ => ⟨.refl, .refl⟩
    | symm x y h ih =>
      intro hy hyv
      have he : g.endPair x = g.endPair y := Quot.eqvGen_sound h
      have hx := (g.isVertexPair_iff_of_eq he).2 hy
      have hxv : g.vertex x.1 x.2.1 = v := by
        refine Eq.trans ((g.vertex_eq_vertex_iff (x.1, x.2.1) (y.1, y.2.1)).2 ?_) hyv
        exact congrArg g.tail he
      exact (ih he hx hxv).symm
    | trans x y z h h' ih ih' =>
      intro hx hxv
      have he : g.endPair x = g.endPair y := Quot.eqvGen_sound h
      have hyv : g.vertex y.1 y.2.1 = v := by
        refine Eq.trans ((g.vertex_eq_vertex_iff (y.1, y.2.1) (x.1, x.2.1)).2 ?_) hxv
        exact congrArg g.tail he.symm
      obtain ⟨h1, h2⟩ := ih he hx hxv
      obtain ⟨h3, h4⟩ := ih' (Quot.eqvGen_sound h') ((g.isVertexPair_iff_of_eq he).1 hx) hyv
      exact ⟨h1.trans h3, h4.trans h2⟩
  have hpiece : ∀ p : τ × Fin 10 × ℕ, p.2.2 < g.linkCoordinates v (p.1, p.2.1) →
      ∃ b, p = cornerPiece (p.1, b) ∧ g.vertex p.1 b = v := by
    rintro ⟨s, k, j⟩ hp
    simp only [linkCoordinates] at hp
    split_ifs at hp with h4 hk
    · exact ⟨⟨k.val, h4⟩, Prod.ext rfl (Prod.ext rfl (by simp only [cornerPiece]; omega)), hk⟩
    all_goals simp at hp
  intro p q hp hq
  obtain ⟨b, hb, hbv⟩ := hpiece p hp
  obtain ⟨c, hc, hcv⟩ := hpiece q hq
  rw [hb, hc]
  exact (hjoin (p.1, b, b) (q.1, c, c)
    ((g.vertex_eq_vertex_iff (p.1, b) (q.1, c)).1 (hbv.trans hcv.symm)) rfl hbv).1

/-- The sum of the link coordinates is the number of corners at the vertex. -/
theorem sum_linkCoordinates [Fintype τ] (v : g.space)
    [DecidablePred fun c : τ × Fin 4 => g.vertex c.1 c.2 = v] :
    ∑ p, g.linkCoordinates v p =
      (Finset.univ.filter fun c : τ × Fin 4 => g.vertex c.1 c.2 = v).card := by
  classical
  rw [Fintype.sum_prod_type, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fin.sum_univ_add (a := 4) (b := 6)]
  simp [linkCoordinates]
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun b _ => by congr 1

/-- At a spherical vertex the cells of the link have Euler characteristic two. -/
theorem hasEulerCharacteristic_linkCoordinates [Fintype τ] {t : τ} {a : Fin 4}
    (h : g.IsSphericalVertex (g.cornerClass (t, a))) :
    g.HasEulerCharacteristic (g.linkCoordinates (g.vertex t a)) 2 := by
  classical
  set v := g.vertex t a with hvdef
  have hv : ∀ c : τ × Fin 4, g.vertex c.1 c.2 = v ↔ g.cornerClass c = g.cornerClass (t, a) :=
    fun c => g.vertex_eq_vertex_iff c (t, a)
  let := Fintype.ofFinite g.EdgeClass
  set F := (Finset.univ.filter fun c : τ × Fin 4 => g.vertex c.1 c.2 = v) with hF
  have hF' : Nat.card (g.CornerAt (g.cornerClass (t, a))) = F.card :=
    Nat.subtype_card F fun c => by simp [hF, hv, cornerClass]
  have harcs : ∑ s : τ, ∑ i : Fin 4, ∑ b : Fin 4, arcSum (g.linkCoordinates v) (s, i) b =
      3 * F.card := by
    rw [hF, Finset.card_filter, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : g.vertex s b = v <;>
      simp [arcSum_linkCoordinates_eq, hb, Fin.sum_univ_four]
    fin_cases b <;> rfl
  let first : g.EdgeClass → ℕ := fun C => if g.tail C.1 = g.cornerClass (t, a) then 1 else 0
  have hends : Nat.card (g.EdgeFrom (g.cornerClass (t, a))) = ∑ C, first C := by
    rw [Finset.sum_boole, Nat.cast_id, ← Nat.subtype_card
      (p := fun C : g.EdgeClass => g.tail C.1 = g.cornerClass (t, a)) _ (fun C => by simp)]
    exact Nat.card_congr
      { toFun := fun e => ⟨⟨e.1, fun hh => e.2.2 (hh.symm.trans e.2.1)⟩, e.2.1⟩
        invFun := fun C => ⟨C.1.1, C.2, fun hh => C.1.2 (C.2.trans hh.symm)⟩
        left_inv := fun e => rfl
        right_inv := fun C => rfl }
  have hcount : ∀ C : g.EdgeClass, edgeCount (g.linkCoordinates v) (g.exists_edgeClass C).choose =
      first C + first (g.reverseClass C) := by
    intro C
    generalize ho : (g.exists_edgeClass C).choose = o
    have hC : g.edgeClass o = C := ho ▸ (g.exists_edgeClass C).choose_spec
    subst hC
    rw [edgeCount, arcSum_linkCoordinates_eq, arcSum_linkCoordinates_eq]
    simp only [first, reverseClass_edgeClass, ne_eq, (thirdCorner_ne o.1.2.1 o.1.2.2).1,
      (thirdCorner_ne o.1.2.1 o.1.2.2).2, not_false_iff, true_and]
    congr 1 <;> exact if_congr (hv (o.1.1, _)) rfl rfl
  have hrev : ∑ C, first (g.reverseClass C) = ∑ C, first C := by
    have hinv : Function.Involutive g.reverseClass := fun C => by
      obtain ⟨o, rfl⟩ := g.exists_edgeClass C
      rfl
    exact Equiv.sum_comp (hinv.toPerm _) first
  have hw : g.coordinateWeight (g.linkCoordinates v) =
      Nat.card (g.EdgeFrom (g.cornerClass (t, a))) := by
    rw [hends, coordinateWeight]
    convert_to (∑ C, edgeCount (g.linkCoordinates v) (g.exists_edgeClass C).choose) / 2 = _
    rw [Finset.sum_congr rfl fun C _ => hcount C, Finset.sum_add_distrib, hrev]
    omega
  have hs : 2 * Nat.card (g.EdgeFrom (g.cornerClass (t, a))) = F.card + 4 := hF' ▸ h
  rw [HasEulerCharacteristic, eulerTwice, hw, ← Nat.cast_sum, sum_linkCoordinates g v]
  have harcs' : (∑ s : τ, ∑ i : Fin 4, ∑ b : Fin 4,
      (arcSum (g.linkCoordinates v) (s, i) b : ℤ)) = 3 * (F.card : ℤ) := by exact_mod_cast harcs
  rw [harcs', ← hF]
  omega

/-- The linking surface of a spherical vertex is a sphere. -/
theorem nonempty_homeomorph_linkSet [Fintype τ] (hrev : g.HasNoReversedEdge) {t : τ} {a : Fin 4}
    (h : g.IsSphericalVertex (g.cornerClass (t, a))) :
    Nonempty (linkSet g (g.vertex t a) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ((isVertexLink_linkSet g t a).hasPieceCoordinates.nonempty_homeomorph_sphere_iff hrev
    fun s => by simp [linkCoordinates, show ∀ o : Fin 3, ¬ (7 + o.val < 4) from fun o =>
        by omega]).2
    ⟨isConnectedCoordinates_linkCoordinates g t a, hasEulerCharacteristic_linkCoordinates g h⟩

end NormalSurfaces

end
