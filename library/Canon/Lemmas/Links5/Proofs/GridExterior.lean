/-
The exterior of a grid diagram in the proofs.
-/
import Canon.Lemmas.Links5.Proofs.HalvedCircle
import Canon.Lemmas.Links5.Proofs.HalvedSpace

/-!
# The exterior of a grid diagram in the proofs

The exterior `Published5.gridExterior G` of the link of a grid diagram consists of the simplices of
the second barycentric subdivision that do not meet the link, in Dynnikov's triangulation of the
3-sphere with halved edges.  The proofs do not halve the edges, and they cut the simplices of the
first subdivision half-way between the link and the vertices off the link; this is
`LowDimensionalTopology.GridJoin.exterior`, with the simplices of
`LowDimensionalTopology.halvedComplex (GridJoin.joinFaces n) (GridJoin.arcFaces G)`.

For diagrams of size at least three the two are triangulations of one exterior.  Both correspond to
the set of the points of the 3-sphere that have at most fifteen sixteenths of their weight on each
arc of the link.  A diagram of size two needs the halved edges: without them, the two ends of each
edge of a circle are joined by a second edge with the same vertices.

## Main results

* `Links5.exists_homeomorph_gridExterior`: the homeomorphism of the two exteriors; corresponding
  points lie in the same simplices of the 3-sphere.
-/

open Set Published5 LowDimensionalTopology TriangulationB AbstractSimplicialComplex

noncomputable section

namespace Links5

variable {n : ℕ} [NeZero n]

/-- The two joins of circles have the same simplices. -/
theorem faces_gridSphere : (gridSphere n).faces = GridJoin.joinFaces n := by
  ext σ
  rw [Finset.mem_coe, GridJoin.mem_joinFaces]
  refine and_congr_right fun _ => exists₂_congr fun i j => ?_
  rw [finRotate_apply, finRotate_apply, GridJoin.gapFace, GridJoin.slabFace, Finset.image_insert,
    Finset.image_singleton, Finset.image_insert, Finset.image_singleton, Finset.insert_union,
    Finset.singleton_union]

variable (n) in
/-- The join of two circles, with all its vertices. -/
def joinComplex : AbstractSimplicialComplex (Fin n ⊕ Fin n) where
  toPreAbstractSimplicialComplex := gridSphere n
  singleton_mem v := ⟨Finset.singleton_nonempty v, match v with
    | .inl i => ⟨i, 0, by simp⟩
    | .inr j => ⟨0, j, by simp⟩⟩

/-- A point of the join lies on an edge of each circle. -/
theorem mem_joinComplex {x : Fin n ⊕ Fin n → ℝ} : x ∈ (joinComplex n).stdRealization ↔
    x ∈ stdSimplex ℝ _ ∧ OnEdge (x ∘ Sum.inl) ∧ OnEdge (x ∘ Sum.inr) := by
  constructor
  · intro hx
    obtain ⟨s, ⟨-, i, j, hs⟩, hxs⟩ := mem_iUnion₂.1 hx
    have h : ∀ v, x v ≠ 0 → v ∈ ({.inl i, .inl (finRotate n i), .inr j, .inr (finRotate n j)} :
        Finset (Fin n ⊕ Fin n)) := fun v hv => hs (by_contra fun h => hv (hxs.2 v h))
    simp only [finRotate_apply] at h
    exact ⟨hxs.1, ⟨i, fun c hc => by simpa using h _ hc⟩, j, fun c hc => by simpa using h _ hc⟩
  · rintro ⟨hx, ⟨i, hi⟩, j, hj⟩
    refine mem_iUnion₂.2 ⟨{.inl i, .inl (finRotate n i), .inr j, .inr (finRotate n j)},
      ⟨⟨.inl i, by simp⟩, i, j, subset_rfl⟩, hx, fun v hv => ?_⟩
    by_contra h
    refine hv ?_
    simp only [finRotate_apply]
    rcases v with c | c
    · simpa using hi c h
    · simpa using hj c h

variable (n) in
/-- The map of the join with halved edges to the join. -/
def joinMap : (Fin (2 * n) ⊕ Fin (2 * n) → ℝ) →ₗ[ℝ] Fin n ⊕ Fin n → ℝ where
  toFun x := Sum.elim (halfMap (x ∘ Sum.inl)) (halfMap (x ∘ Sum.inr))
  map_add' x y := funext fun v => by
    rcases v with v | v
    · exact congrFun (halfMap.map_add (x ∘ Sum.inl) (y ∘ Sum.inl)) v
    · exact congrFun (halfMap.map_add (x ∘ Sum.inr) (y ∘ Sum.inr)) v
  map_smul' c x := funext fun v => by
    rcases v with v | v
    · exact congrFun (halfMap.map_smul c (x ∘ Sum.inl)) v
    · exact congrFun (halfMap.map_smul c (x ∘ Sum.inr)) v

theorem sum_joinMap (x : Fin (2 * n) ⊕ Fin (2 * n) → ℝ) : ∑ v, joinMap n x v = ∑ v, x v := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact congrArg₂ _ (sum_halfMap (x ∘ Sum.inl)) (sum_halfMap (x ∘ Sum.inr))

/-- The join with halved edges has the same points. -/
theorem bijOn_joinMap (hn : 3 ≤ n) :
    BijOn (joinMap n) (joinComplex (2 * n)).stdRealization (joinComplex n).stdRealization := by
  refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun x hx => ?_⟩
  · obtain ⟨hx, h1, h2⟩ := mem_joinComplex.1 hx
    refine mem_joinComplex.2
      ⟨⟨?_, (sum_joinMap x).trans hx.2⟩, onEdge_halfMap h1, onEdge_halfMap h2⟩
    rintro (v | v)
    exacts [halfMap_nonneg (fun a => hx.1 _) v, halfMap_nonneg (fun a => hx.1 _) v]
  · obtain ⟨hx, h1, h2⟩ := mem_joinComplex.1 hx
    obtain ⟨hy, h3, h4⟩ := mem_joinComplex.1 hy
    have h5 := halfMap_injOn hn (fun a => hx.1 _) (fun a => hy.1 _) h1 h3
      (congrArg (· ∘ Sum.inl) e)
    have h6 := halfMap_injOn hn (fun a => hx.1 _) (fun a => hy.1 _) h2 h4
      (congrArg (· ∘ Sum.inr) e)
    funext v
    rcases v with v | v
    exacts [congrFun h5 v, congrFun h6 v]
  · obtain ⟨hx, h1, h2⟩ := mem_joinComplex.1 hx
    obtain ⟨z, hz, h3, h4⟩ := exists_halfMap_eq (by omega) (fun a => hx.1 _) h1
    obtain ⟨w, hw, h5, h6⟩ := exists_halfMap_eq (by omega) (fun a => hx.1 _) h2
    have h7 : joinMap n (Sum.elim z w) = x := by
      funext v
      rcases v with v | v
      exacts [congrFun h4 v, congrFun h6 v]
    refine ⟨Sum.elim z w, mem_joinComplex.2 ⟨⟨?_, ?_⟩, h3, h5⟩, h7⟩
    · rintro (v | v)
      exacts [hz v, hw v]
    · rw [← sum_joinMap, h7, hx.2]

/-- The row at the end of an arc from a column. -/
def arcRow (G : Grid.Diagram n) (p : Fin n × Bool) : Fin n := if p.2 then G.O p.1 else G.X p.1

omit [NeZero n] in
theorem exists_arcRow {G : Grid.Diagram n} {i j : Fin n} :
    j = G.O i ∨ j = G.X i ↔ ∃ b, arcRow G (i, b) = j := by
  simp [arcRow, eq_comm (a := j), or_comm]

variable (G : Grid.Diagram n)

/-- The largest weight on an arc. -/
def arcWeight (x : Fin n ⊕ Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(0, true), Finset.mem_univ _⟩
    fun p : Fin n × Bool => x (.inl p.1) + x (.inr (arcRow G p))

theorem le_arcWeight (x : Fin n ⊕ Fin n → ℝ) (p : Fin n × Bool) :
    x (.inl p.1) + x (.inr (arcRow G p)) ≤ arcWeight G x :=
  Finset.le_sup' (fun p : Fin n × Bool => x (.inl p.1) + x (.inr (arcRow G p))) (Finset.mem_univ p)

/-- The largest weight on an arc, less the greater part of the total weight. -/
def arcExcess (x : Fin n ⊕ Fin n → ℝ) : ℝ := arcWeight G x - 15 / 16 * ∑ v, x v

theorem continuous_arcExcess : Continuous (arcExcess G) := by
  refine Continuous.sub (Continuous.finset_sup'_apply _ fun p _ => ?_) ?_ <;> fun_prop

theorem arcExcess_smul (c : ℝ) (x : Fin n ⊕ Fin n → ℝ) (hc : 0 ≤ c) :
    arcExcess G (c • x) = c * arcExcess G x := by
  simp only [arcExcess, arcWeight, Pi.smul_apply, smul_eq_mul, ← mul_add, ← Finset.mul_sum, mul_sub]
  congr 1
  · exact (Finset.apply_sup'_eq_sup'_comp _ (c * ·) fun x y => mul_max_of_nonneg x y hc).symm
  · ring

theorem arcExcess_add (x y : Fin n ⊕ Fin n → ℝ) :
    arcExcess G (x + y) ≤ arcExcess G x + arcExcess G y := by
  have h : arcWeight G (x + y) ≤ arcWeight G x + arcWeight G y := Finset.sup'_le _ _ fun p _ => by
    have h1 := le_arcWeight G x p
    have h2 := le_arcWeight G y p
    simp only [Pi.add_apply]
    linarith
  simp only [arcExcess, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  linarith

/-- A vertex off an arc whose position is half off the arc keeps a barycentre away from it. -/
theorem apply_faceBarycentre_le {V : Type*} [Fintype V] [DecidableEq V] (f : (V → ℝ) →ₗ[ℝ] ℝ)
    (h1 : ∀ v, f (Pi.single v 1) ≤ 1) {σ : Finset V} (hσ : σ.card ≤ 4) {v : V} (hv : v ∈ σ)
    (h2 : f (Pi.single v 1) ≤ 1 / 2) : f (faceBarycentre σ) ≤ 7 / 8 := by
  have h3 : faceBarycentre σ = (σ.card : ℝ)⁻¹ • ∑ u ∈ σ, Pi.single u 1 := funext fun w => by
    simp [faceBarycentre_apply, Finset.sum_apply, Pi.single_apply]
  have h4 : ∑ u ∈ σ.erase v, f (Pi.single u 1) ≤ (σ.erase v).card :=
    (Finset.sum_le_card_nsmul _ _ 1 fun u _ => h1 u).trans_eq (by simp)
  have h5 : ((σ.erase v).card : ℝ) = σ.card - 1 := by
    rw [Finset.card_erase_of_mem hv, Nat.cast_pred (Finset.card_pos.2 ⟨v, hv⟩)]
  have h6 : (0 : ℝ) < σ.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, hv⟩)
  have h7 : (σ.card : ℝ) ≤ 4 := by exact_mod_cast hσ
  rw [h3, map_smul, map_sum, smul_eq_mul, ← Finset.sum_erase_add _ _ hv, inv_mul_le_iff₀ h6]
  linarith

/-- The excess is negative at the barycentre of a simplex that is not one of an arc. -/
theorem arcExcess_faceBarycentre {V : Type*} [Fintype V] [DecidableEq V]
    (B : (V → ℝ) →ₗ[ℝ] Fin n ⊕ Fin n → ℝ) (hB : ∀ x, ∑ w, B x w = ∑ v, x v)
    (h1 : ∀ p u, B (Pi.single u 1) (.inl p.1) + B (Pi.single u 1) (.inr (arcRow G p)) ≤ 1)
    {σ : Finset V} (hne : σ.Nonempty) (hσ : σ.card ≤ 4)
    (h2 : ∀ p, ∃ v ∈ σ,
      B (Pi.single v 1) (.inl p.1) + B (Pi.single v 1) (.inr (arcRow G p)) ≤ 1 / 2) :
    arcExcess G (B (faceBarycentre σ)) < 0 := by
  have h3 : arcWeight G (B (faceBarycentre σ)) ≤ 7 / 8 := Finset.sup'_le _ _ fun p _ => by
    obtain ⟨v, hv, h⟩ := h2 p
    exact apply_faceBarycentre_le ((LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (.inl p.1) +
      LinearMap.proj (.inr (arcRow G p))) ∘ₗ B) (h1 p) hσ hv h
  rw [arcExcess, hB, (faceBarycentre_mem_closedFace hne).1.2]
  linarith

/-- The simplices of the join have at most four vertices. -/
theorem card_le_four {σ : Finset (Fin n ⊕ Fin n)} (hσ : σ ∈ GridJoin.joinFaces n) : σ.card ≤ 4 := by
  obtain ⟨-, s, k, h⟩ := GridJoin.mem_joinFaces.1 hσ
  have h2 : ∀ {a b : Fin n} {f : Fin n → Fin n ⊕ Fin n}, (Finset.image f {a, b}).card ≤ 2 :=
    Finset.card_image_le.trans Finset.card_le_two
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h2 h2))

/-- The excess is positive on the arcs. -/
theorem arcExcess_pos (p : Fin n × Bool) {x : Fin n ⊕ Fin n → ℝ} (hx : ∑ v, x v = 1)
    (h : 1 ≤ x (.inl p.1) + x (.inr (arcRow G p))) : 0 < arcExcess G x := by
  have := le_arcWeight G x p
  rw [arcExcess, hx]
  linarith

/-- The weight of a point on an edge. -/
theorem sum_eq_add {V : Type*} [Fintype V] [DecidableEq V] {x : V → ℝ} {a b : V} (hab : a ≠ b)
    {σ : Finset V} (hσ : σ ⊆ {a, b}) (hx : x ∈ closedFace σ) : x a + x b = 1 := by
  rw [← hx.1.2, ← Finset.sum_pair hab]
  exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hx.2 v fun h => hv (hσ h)

/-- **The exterior in the proofs** as a sublevel set of the join. -/
theorem exists_homeomorph_exterior_sublevel :
    ∃ e : ↥(Canon.geometricRealization (halvedComplex (GridJoin.joinFaces n)
        (GridJoin.arcFaces G))) ≃ₜ ↥{x ∈ (joinComplex n).stdRealization | arcExcess G x ≤ 0},
      ∀ x w, (e x).1 w ≠ 0 ↔ ∃ v, x.1 v ≠ 0 ∧ w ∈ (GridJoin.vertexPair G v).2 := by
  have h1 : ∀ (p : Fin n × Bool) (u : Fin n ⊕ Fin n), (Pi.single u 1 : Fin n ⊕ Fin n → ℝ)
      (.inl p.1) + (Pi.single u 1 : Fin n ⊕ Fin n → ℝ) (.inr (arcRow G p)) ≤ 1 := fun p u => by
    rcases u with u | u <;> simp [Pi.single_apply] <;> split_ifs <;> norm_num
  have hoff : ∀ σ ∈ GridJoin.joinFaces n, σ ∉ GridJoin.arcFaces G →
      arcExcess G (LinearMap.id (R := ℝ) (faceBarycentre σ)) < 0 := fun σ hσ hσL => by
    have hne := (GridJoin.mem_joinFaces.1 hσ).1
    refine arcExcess_faceBarycentre G _ (fun x => rfl) h1 hne (card_le_four hσ) fun p => ?_
    by_contra! h
    refine hσL (GridJoin.mem_arcFaces.2 ⟨hne, p.1, arcRow G p, exists_arcRow.2 ⟨p.2, rfl⟩,
      fun v hv => ?_⟩)
    by_contra hv'
    have h2 := h v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    simp [Ne.symm hv'.1, Ne.symm hv'.2] at h2
    norm_num at h2
  have hon : ∀ σ ∈ GridJoin.arcFaces G, ∀ x ∈ closedFace σ,
      0 < arcExcess G (LinearMap.id (R := ℝ) x) := fun σ hσ x hx => by
    obtain ⟨-, s, r, hr, hσ⟩ := GridJoin.mem_arcFaces.1 hσ
    obtain ⟨b, rfl⟩ := exists_arcRow.1 hr
    exact arcExcess_pos G (s, b) hx.1.2 (sum_eq_add Sum.inl_ne_inr hσ hx).ge
  obtain ⟨e, he⟩ := exists_homeomorph_halved (joinComplex n) faces_gridSphere
    (GridJoin.arcFaces_subset G) (fun σ hσ τ hτ h => GridJoin.arcFaces_down hσ hτ h)
    LinearMap.id (fun u w => by simp only [LinearMap.id_apply, Pi.single_apply]; positivity)
    (bijOn_id _) (continuous_arcExcess G) (arcExcess_smul G) (arcExcess_add G) hoff hon
  refine ⟨e, fun x w => (he x w).trans (exists_congr fun v => and_congr_right fun _ => ?_)⟩
  simp [Pi.single_apply, GridJoin.vertexPair]

theorem joinMap_single_inl (a : Fin (2 * n)) :
    joinMap n (Pi.single (.inl a) 1) = Sum.elim (halfMap (Pi.single a 1)) 0 := by
  have h1 : (Pi.single (.inl a) 1 : Fin (2 * n) ⊕ Fin (2 * n) → ℝ) ∘ Sum.inl = Pi.single a 1 := by
    funext v; simp [Pi.single_apply]
  have h2 : (Pi.single (.inl a) 1 : Fin (2 * n) ⊕ Fin (2 * n) → ℝ) ∘ Sum.inr = 0 := by
    funext v; simp
  change Sum.elim _ _ = _
  rw [h1, h2, map_zero]

theorem joinMap_single_inr (a : Fin (2 * n)) :
    joinMap n (Pi.single (.inr a) 1) = Sum.elim (0 : Fin n → ℝ) (halfMap (Pi.single a 1)) := by
  have h1 : (Pi.single (.inr a) 1 : Fin (2 * n) ⊕ Fin (2 * n) → ℝ) ∘ Sum.inr = Pi.single a 1 := by
    funext v; simp [Pi.single_apply]
  have h2 : (Pi.single (.inr a) 1 : Fin (2 * n) ⊕ Fin (2 * n) → ℝ) ∘ Sum.inl = 0 := by
    funext v; simp
  change Sum.elim _ _ = _
  rw [h1, h2, map_zero]

theorem halfMap_single_le (hn : 2 ≤ n) (a : Fin (2 * n)) (i : Fin n) :
    halfMap (Pi.single a 1) i ≤ 1 ∧ (a ≠ oldVertex i → halfMap (Pi.single a 1) i ≤ 1 / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl | rfl⟩ := exists_vertex_eq a
  · rw [halfMap_single_oldVertex, oldVertex_injective.ne_iff, Pi.single_apply]
    split_ifs with h
    · exact ⟨le_rfl, fun h' => (h' h.symm).elim⟩
    · norm_num
  · rw [halfMap_single_midVertex, Pi.add_apply, Pi.single_apply, Pi.single_apply]
    split_ifs with h h' <;> norm_num
    subst h
    simp at h'

/-- The faces of the arcs of a grid diagram after the edges of the circles are halved. -/
def halvedArcs : Finset (Finset (Fin (2 * n) ⊕ Fin (2 * n))) :=
  (GridJoin.arcFaces G).image (Finset.image (Sum.map oldVertex oldVertex))

omit [NeZero n] in
theorem mem_halvedArcs {σ : Finset (Fin (2 * n) ⊕ Fin (2 * n))} :
    σ ∈ halvedArcs G ↔ σ.Nonempty ∧ ∃ p,
      σ ⊆ {.inl (oldVertex p.1), .inr (oldVertex (arcRow G p))} := by
  rw [halvedArcs, Finset.mem_image]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨hne, s, r, hr, h⟩ := GridJoin.mem_arcFaces.1 hτ
    obtain ⟨b, rfl⟩ := exists_arcRow.1 hr
    exact ⟨hne.image _, (s, b), (Finset.image_subset_image h).trans (by simp [Finset.image_insert])⟩
  · rintro ⟨hne, p, h⟩
    obtain ⟨τ, hτ, rfl⟩ := Finset.subset_image_iff (s := {.inl p.1, .inr (arcRow G p)})
      (f := Sum.map oldVertex oldVertex) |>.1 (by simpa [Finset.image_insert] using h)
    exact ⟨τ, GridJoin.mem_arcFaces.2 ⟨Finset.image_nonempty.1 hne, p.1, _,
      exists_arcRow.2 ⟨p.2, rfl⟩, by simpa using hτ⟩, rfl⟩

omit [NeZero n] in
/-- The halved link has these simplices. -/
theorem faces_map_gridLink :
    ((gridLink G).map (Sum.map oldVertex oldVertex)).faces = halvedArcs G := by
  have h : (gridLink G).faces = GridJoin.arcFaces G := by
    ext σ
    rw [Finset.mem_coe, GridJoin.mem_arcFaces]
    rfl
  simp [halvedArcs, PreAbstractSimplicialComplex.map, h]

/-- The halved link lies in the join. -/
theorem halvedArcs_subset : halvedArcs G ⊆ GridJoin.joinFaces (2 * n) := fun σ hσ => by
  obtain ⟨hne, p, h⟩ := (mem_halvedArcs G).1 hσ
  exact GridJoin.mem_joinFaces.2 ⟨hne, oldVertex p.1, oldVertex (arcRow G p), h.trans (by
    simp [Finset.insert_subset_iff, GridJoin.gapFace, GridJoin.slabFace])⟩

/-- The complex that the proofs attach to the link in the join with halved edges, as the same
sublevel set. -/
theorem exists_homeomorph_halved_sublevel (hn : 3 ≤ n) :
    ∃ e : ↥(Canon.geometricRealization (halvedComplex (GridJoin.joinFaces (2 * n))
        (halvedArcs G))) ≃ₜ ↥{x ∈ (joinComplex n).stdRealization | arcExcess G x ≤ 0},
      ∀ x w, (e x).1 w ≠ 0 ↔
        ∃ v, x.1 v ≠ 0 ∧ ∃ u ∈ (halvedPair (GridJoin.joinFaces (2 * n)) (halvedArcs G) v).2,
          joinMap n (Pi.single u 1) w ≠ 0 := by
  have h1 : ∀ (p : Fin n × Bool) (u : Fin (2 * n) ⊕ Fin (2 * n)),
      joinMap n (Pi.single u 1) (.inl p.1) + joinMap n (Pi.single u 1) (.inr (arcRow G p)) ≤ 1 :=
    fun p u => by
      rcases u with u | u
      · simpa [joinMap_single_inl] using (halfMap_single_le (by omega) u p.1).1
      · simpa [joinMap_single_inr] using (halfMap_single_le (by omega) u (arcRow G p)).1
  have hoff : ∀ σ ∈ GridJoin.joinFaces (2 * n), σ ∉ halvedArcs G →
      arcExcess G (joinMap n (faceBarycentre σ)) < 0 := fun σ hσ hσL => by
    have hne := (GridJoin.mem_joinFaces.1 hσ).1
    refine arcExcess_faceBarycentre G _ sum_joinMap h1 hne (card_le_four hσ) fun p => ?_
    by_contra! h
    refine hσL ((mem_halvedArcs G).2 ⟨hne, p, fun v hv => ?_⟩)
    by_contra hv'
    have h2 := h v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rcases v with v | v
    · have h3 := (halfMap_single_le (by omega) v p.1).2 fun e => hv'.1 (e ▸ rfl)
      simp [joinMap_single_inl] at h2
      linarith
    · have h3 := (halfMap_single_le (by omega) v (arcRow G p)).2 fun e => hv'.2 (e ▸ rfl)
      simp [joinMap_single_inr] at h2
      linarith
  have hon : ∀ σ ∈ halvedArcs G, ∀ x ∈ closedFace σ, 0 < arcExcess G (joinMap n x) :=
    fun σ hσ x hx => by
      obtain ⟨-, p, hσ⟩ := (mem_halvedArcs G).1 hσ
      refine arcExcess_pos G p ((sum_joinMap x).trans hx.1.2)
        ((sum_eq_add Sum.inl_ne_inr hσ hx).ge.trans (add_le_add ?_ ?_))
      · exact le_add_of_nonneg_right (div_nonneg (add_nonneg (hx.1.1 _) (hx.1.1 _)) zero_le_two)
      · exact le_add_of_nonneg_right (div_nonneg (add_nonneg (hx.1.1 _) (hx.1.1 _)) zero_le_two)
  refine exists_homeomorph_halved (joinComplex (2 * n)) faces_gridSphere (halvedArcs_subset G)
    (fun σ hσ τ hτ h => ?_) (joinMap n) (fun u w => ?_) (bijOn_joinMap hn) (continuous_arcExcess G)
    (arcExcess_smul G) (arcExcess_add G) hoff hon
  · obtain ⟨-, p, hσ⟩ := (mem_halvedArcs G).1 hσ
    exact (mem_halvedArcs G).2 ⟨(GridJoin.mem_joinFaces.1 hτ).1, p, h.trans hσ⟩
  · have h2 : ∀ a v : Fin (2 * n), 0 ≤ (Pi.single a 1 : Fin (2 * n) → ℝ) v := fun a v => by
      rw [Pi.single_apply]
      positivity
    rcases u with u | u <;> rcases w with w | w <;>
      simp [joinMap_single_inl, joinMap_single_inr, halfMap_nonneg, h2]

/-- **The two exteriors of a grid diagram are homeomorphic**, and corresponding points lie in the
same simplices of the 3-sphere. -/
theorem exists_homeomorph_gridExterior (hn : 3 ≤ n) :
    ∃ h : ↥(⋃ c ∈ (gridExterior G).faces, closedFace c) ≃ₜ
        ↥(Canon.geometricRealization (halvedComplex (GridJoin.joinFaces n) (GridJoin.arcFaces G))),
      ∀ (x : ↥(⋃ c ∈ (gridExterior G).faces, closedFace c)) (σ : Finset (Fin n ⊕ Fin n)),
        (∀ c, x.1 c ≠ 0 → ∀ τ ∈ c, ∀ u ∈ τ, ∀ w, joinMap n (Pi.single u 1) w ≠ 0 → w ∈ σ) ↔
          ∀ v, (h x).1 v ≠ 0 → (GridJoin.vertexPair G v).2 ⊆ σ := by
  obtain ⟨h₁, he₁⟩ := exists_homeomorph_exterior faces_gridSphere (faces_map_gridLink G)
    (halvedArcs_subset G)
  obtain ⟨h₂, he₂⟩ := exists_homeomorph_halved_sublevel G hn
  obtain ⟨h₃, he₃⟩ := exists_homeomorph_exterior_sublevel G
  refine ⟨h₁.trans (h₂.trans h₃.symm), fun x σ => ?_⟩
  have h4 := he₁ x (Finset.univ.filter fun u => ∀ w, joinMap n (Pi.single u 1) w ≠ 0 → w ∈ σ)
  simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and] at h4
  rw [h4]
  trans ∀ w, (h₂ (h₁ x)).1 w ≠ 0 → w ∈ σ
  · simp only [he₂]
    exact ⟨fun h w ⟨v, hv, u, hu, hw⟩ => h v hv hu w hw,
      fun h v hv u hu w hw => h w ⟨v, hv, u, hu, hw⟩⟩
  · have h5 : h₂ (h₁ x) = h₃ (h₃.symm (h₂ (h₁ x))) := (h₃.apply_symm_apply _).symm
    rw [h5]
    simp only [he₃]
    exact ⟨fun h v hv w hw => h w ⟨v, hv, hw⟩, fun h w ⟨v, hv, hw⟩ => h v hv hw⟩

end Links5
