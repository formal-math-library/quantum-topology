/-
A combinatorial 3-manifold with a new vertex on an edge is a combinatorial 3-manifold.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.CutEdges
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Gluing

/-!
# The manifold with a new vertex on an edge

When an edge of a combinatorial 3-manifold is cut in two by a new vertex, the links of the old
vertices stay the same. Two oriented edges start at the new vertex, and its link is a sphere, or a
disc when the edge lies on the boundary.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.subdivide`: the manifold with the new vertex.
* `TuraevViro.CombinatorialThreeManifold.subdivideMVertex`: its vertices.
-/

namespace TuraevViro.CombinatorialThreeManifold

open Equiv CombinatorialMapB Function

variable (M : CombinatorialThreeManifold) (e : M.toCellGluing.MEdge)

/-- The darts of the gluing after the cut. -/
def subdivideDarts : (Σ p, M.Dart p) ⊕ M.DartAlong e ≃ Σ p, (M.subdivideGluing e).Dart p :=
  M.subdivideDart e

/-- An old dart is interior when it was. -/
theorem isInterior_subdivideDarts_inl (d : Σ p, M.Dart p) :
    (M.subdivideGluing e).IsInterior (M.subdivideDarts e (Sum.inl d)) ↔
      M.toCellGluing.IsInterior d := by
  refine not_congr (Iff.trans ?_ (glueAlong_inl_eq_iff (e := e) d))
  rw [← (M.subdivideDart e).injective.eq_iff, ← subdivideGlue_subdivideDart]
  rfl

/-- A new dart is interior when the other end of its old dart was. -/
theorem isInterior_subdivideDarts_inr (d : M.DartAlong e) :
    (M.subdivideGluing e).IsInterior (M.subdivideDarts e (Sum.inr d)) ↔
      M.toCellGluing.IsInterior d.flip.1 := by
  refine not_congr (Iff.trans ?_ (glueAlong_inr_eq_iff (e := e) d))
  rw [← (M.subdivideDart e).injective.eq_iff, ← subdivideGlue_subdivideDart]
  rfl

/-- The other end of an edge after the cut. -/
theorem flip_subdivideDarts (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    (M.subdivideGluing e).flip (M.subdivideDarts e z) = M.subdivideDarts e (M.flipAlong e z) :=
  M.sigmaMap_flip_subdivideDart e z

/-- The next side after the cut. -/
theorem step_subdivideDarts (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    (M.subdivideGluing e).step (M.subdivideDarts e z) = M.subdivideDarts e (M.stepAlong e z) :=
  M.sigmaMap_step_subdivideDart e z

/-- The gluing after the cut. -/
theorem glue_subdivideDarts (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    (M.subdivideGluing e).glue (M.subdivideDarts e z) = M.subdivideDarts e (M.glueAlong e z) :=
  M.subdivideGlue_subdivideDart e z

/-- Old oriented edges are continued as before. -/
theorem flip_glue_subdivideDarts_inl {d : Σ p, M.Dart p} (hd : M.toCellGluing.IsInterior d) :
    (M.subdivideGluing e).flip ((M.subdivideGluing e).glue (M.subdivideDarts e (Sum.inl d))) =
      M.subdivideDarts e (Sum.inl (M.toCellGluing.flip (M.glue d))) := by
  rw [glue_subdivideDarts, flip_subdivideDarts]
  refine congrArg _ ?_
  by_cases he : M.toCellGluing.edgeOf d = e
  · rw [glueAlong_inl_of_eq ⟨d, he⟩ hd]
    rfl
  · rw [glueAlong_inl_of_ne he, flipAlong_inl_of_ne (by rwa [M.edgeOf_glue hd])]

/-- New oriented edges are continued along the edge. -/
theorem flip_glue_subdivideDarts_inr {d : M.DartAlong e}
    (hd : M.toCellGluing.IsInterior d.flip.1) :
    (M.subdivideGluing e).flip ((M.subdivideGluing e).glue (M.subdivideDarts e (Sum.inr d))) =
      M.subdivideDarts e (Sum.inr (d.flip.glue hd)) := by
  rw [glue_subdivideDarts, flip_subdivideDarts, glueAlong_inr hd]
  exact congrArg _ (flipAlong_inl_of_eq (d.flip.glue hd))

/-- The vertex of the spheres at which a dart starts after the cut. -/
def startAlong : (Σ p, M.Dart p) ⊕ M.DartAlong e → Σ p, (M.subdivideGluing e).Vertex p :=
  Sum.elim (fun d => ⟨d.1, Sum.inl ((M.sphere d.1).vert d.2)⟩)
    fun d => ⟨d.1.1, Sum.inr ⟨(M.sphere d.1.1).edge d.1.2, d.2⟩⟩

/-- The vertex of the spheres at which a dart starts after the cut, on all darts. -/
theorem sigmaMap_vert_subdivideDarts (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    Sigma.map id (fun p => ((M.subdivideGluing e).sphere p).vert) (M.subdivideDarts e z) =
      M.startAlong e z := by
  cases z <;> rfl

/-- Two vertices of the spheres that are identified after the cut. -/
theorem sameVertex_subdivideGluing_iff (v w : Σ p, (M.subdivideGluing e).Vertex p) :
    (M.subdivideGluing e).SameVertex v w ↔
      (∃ d, M.toCellGluing.IsInterior d ∧ v = M.startAlong e (Sum.inl d) ∧
        w = M.startAlong e (Sum.inl (M.toCellGluing.flip (M.glue d)))) ∨
      ∃ d : M.DartAlong e, ∃ hd : M.toCellGluing.IsInterior d.flip.1,
        v = M.startAlong e (Sum.inr d) ∧ w = M.startAlong e (Sum.inr (d.flip.glue hd)) := by
  have hl {d : Σ p, M.Dart p} (hd : M.toCellGluing.IsInterior d) :=
    (congrArg (Sigma.map id fun p => ((M.subdivideGluing e).sphere p).vert)
      (M.flip_glue_subdivideDarts_inl e hd)).trans (M.sigmaMap_vert_subdivideDarts e _)
  have hr {d : M.DartAlong e} (hd : M.toCellGluing.IsInterior d.flip.1) :=
    (congrArg (Sigma.map id fun p => ((M.subdivideGluing e).sphere p).vert)
      (M.flip_glue_subdivideDarts_inr e hd)).trans (M.sigmaMap_vert_subdivideDarts e _)
  constructor
  · rintro ⟨d, hd, hv, hw⟩
    obtain ⟨d | d, rfl⟩ := (M.subdivideDarts e).surjective d
    · rw [M.isInterior_subdivideDarts_inl] at hd
      exact Or.inl ⟨d, hd, hv, hw.trans (hl hd)⟩
    · rw [M.isInterior_subdivideDarts_inr] at hd
      exact Or.inr ⟨d, hd, hv, hw.trans (hr hd)⟩
  · rintro (⟨d, hd, hv, hw⟩ | ⟨d, hd, hv, hw⟩)
    · exact ⟨_, (M.isInterior_subdivideDarts_inl e d).2 hd, hv, hw.trans (hl hd).symm⟩
    · exact ⟨_, (M.isInterior_subdivideDarts_inr e d).2 hd, hv, hw.trans (hr hd).symm⟩

open Classical in
/-- The new vertex, seen from an edge of the spheres. -/
noncomputable def newVertex (x : Σ p, M.Edge p) : Option (M.subdivideGluing e).MVertex :=
  if h : Quot.mk M.toCellGluing.SameEdge x = e then some (Quot.mk _ ⟨x.1, Sum.inr ⟨x.2, h⟩⟩)
  else none

variable {e}

/-- The new vertex, seen from an edge that belongs to the cut edge. -/
theorem newVertex_of_eq {x : Σ p, M.Edge p} (h : Quot.mk M.toCellGluing.SameEdge x = e) :
    M.newVertex e x = some (Quot.mk _ ⟨x.1, Sum.inr ⟨x.2, h⟩⟩) :=
  dif_pos h

/-- Other edges do not see the new vertex. -/
theorem newVertex_of_ne {x : Σ p, M.Edge p} (h : Quot.mk M.toCellGluing.SameEdge x ≠ e) :
    M.newVertex e x = none :=
  dif_neg h

variable (e)

/-- There is only one new vertex. -/
theorem newVertex_eq_of_sameEdge {x y : Σ p, M.Edge p} (h : M.toCellGluing.SameEdge x y) :
    M.newVertex e x = M.newVertex e y := by
  have hxy := Quot.sound h
  obtain ⟨d, hd, rfl, rfl⟩ := h
  by_cases he : M.toCellGluing.edgeOf d = e
  · have he' : M.toCellGluing.edgeOf (M.glue d) = e := hxy.symm.trans he
    rw [M.newVertex_of_eq he, M.newVertex_of_eq he']
    refine congrArg some (Quot.sound ((M.sameVertex_subdivideGluing_iff e _ _).2 (Or.inr ?_)))
    refine ⟨DartAlong.flip ⟨d, he⟩, by rwa [DartAlong.flip_flip], ?_, ?_⟩
    · exact congrArg (Sigma.mk d.1) (congrArg Sum.inr
        (Subtype.ext ((M.sphere d.1).edge_flip_eq d.2).symm))
    · exact congrArg (fun x : M.DartAlong e => M.startAlong e (Sum.inr x))
        (Subtype.ext (a1 := ⟨M.glue d, he'⟩) (congrArg M.glue (M.flip_flip' d).symm))
  · rw [M.newVertex_of_ne he, M.newVertex_of_ne fun h => he (hxy.trans h)]

/-- The vertices after the cut: the old ones and the new one. -/
noncomputable def subdivideMVertex :
    Option M.toCellGluing.MVertex ≃ (M.subdivideGluing e).MVertex where
  toFun v := v.elim (Quot.mk _ ⟨e.out.1, Sum.inr ⟨e.out.2, Quot.out_eq e⟩⟩) <|
    Quot.map (fun v => ⟨v.1, Sum.inl v.2⟩) fun v w h => by
      obtain ⟨d, hd, rfl, rfl⟩ := h
      exact (M.sameVertex_subdivideGluing_iff e _ _).2 (Or.inl ⟨d, hd, rfl, rfl⟩)
  invFun := Quot.lift (fun v => Sum.elim (fun w => some (Quot.mk _ ⟨v.1, w⟩)) (fun _ => none) v.2)
    fun v w h => by
      obtain ⟨d, hd, rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩ := (M.sameVertex_subdivideGluing_iff e v w).1 h
      · exact congrArg some (Quot.sound ⟨d, hd, rfl, rfl⟩)
      · rfl
  left_inv := by
    rintro (_ | v)
    · rfl
    · obtain ⟨v, rfl⟩ := Quot.exists_rep v
      rfl
  right_inv v := by
    obtain ⟨⟨p, v | ⟨x, hx⟩⟩, rfl⟩ := Quot.exists_rep v
    · rfl
    · have h := congrArg (Quot.lift (M.newVertex e) fun _ _ => M.newVertex_eq_of_sameEdge e)
        ((Quot.out_eq e).trans hx.symm)
      exact Option.some_injective _ ((M.newVertex_of_eq (Quot.out_eq e)).symm.trans
        (h.trans (M.newVertex_of_eq hx)))

/-- The vertex at which an old dart starts after the cut. -/
theorem subdivideMVertex_some (d : Σ p, M.Dart p) :
    M.subdivideMVertex e (some (M.toCellGluing.vertexOf d)) =
      (M.subdivideGluing e).vertexOf (M.subdivideDarts e (Sum.inl d)) :=
  rfl

/-- The new darts start at the new vertex. -/
theorem subdivideMVertex_none (d : M.DartAlong e) :
    M.subdivideMVertex e none =
      (M.subdivideGluing e).vertexOf (M.subdivideDarts e (Sum.inr d)) :=
  (M.subdivideMVertex e).symm.injective ((Equiv.symm_apply_apply _ _).trans rfl)

/-- The oriented edges of the manifold before the cut, for old and new darts. -/
def orientedEdgeAlong : Quot (M.subdivideGluing e).SameDirection →
    Quot M.toCellGluing.SameDirection ⊕ Quot M.toCellGluing.SameDirection :=
  Quot.lift (fun d => Sum.map (Quot.mk _) (fun d => Quot.mk _ d.flip.1)
    ((M.subdivideDarts e).symm d)) fun d d' h => by
      obtain ⟨hd, rfl⟩ := h
      obtain ⟨d | d, rfl⟩ := (M.subdivideDarts e).surjective d
      · rw [M.isInterior_subdivideDarts_inl] at hd
        rw [M.flip_glue_subdivideDarts_inl e hd, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact congrArg Sum.inl (Quot.sound ⟨hd, rfl⟩)
      · rw [M.isInterior_subdivideDarts_inr] at hd
        rw [M.flip_glue_subdivideDarts_inr e hd, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact congrArg Sum.inr (Quot.sound ⟨hd, rfl⟩)

/-- The oriented edges of the manifold before the cut, on all darts. -/
theorem orientedEdgeAlong_mk (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    M.orientedEdgeAlong e (Quot.mk _ (M.subdivideDarts e z)) =
      Sum.map (Quot.mk _) (fun d => Quot.mk _ d.flip.1) z :=
  congrArg _ ((M.subdivideDarts e).symm_apply_apply z)

/-- An oriented edge of the manifold after the cut. -/
def cutOrientedEdgeMap :
    Quot M.toCellGluing.SameDirection → Quot (M.subdivideGluing e).SameDirection :=
  Quot.map (fun d => M.subdivideDarts e (Sum.inl d)) fun d _ h =>
    ⟨(M.isInterior_subdivideDarts_inl e d).2 h.1, by
      rw [h.2, M.flip_glue_subdivideDarts_inl e h.1]⟩

/-- Different oriented edges stay different. -/
theorem cutOrientedEdgeMap_injective : Injective (M.cutOrientedEdgeMap e) := fun ω ω' h => by
  obtain ⟨d, rfl⟩ := Quot.exists_rep ω
  obtain ⟨d', rfl⟩ := Quot.exists_rep ω'
  exact Sum.inl_injective ((M.orientedEdgeAlong_mk e (Sum.inl d)).symm.trans
    ((congrArg _ h).trans (M.orientedEdgeAlong_mk e (Sum.inl d'))))

open Classical in
/-- The oriented edge from the new vertex that ends as a given dart along the edge does. -/
noncomputable def newOrientedEdge (d : Σ p, M.Dart p) :
    Option (Quot (M.subdivideGluing e).SameDirection) :=
  if h : M.toCellGluing.edgeOf d = e then
    some (Quot.mk _ (M.subdivideDarts e (Sum.inr (DartAlong.flip ⟨d, h⟩))))
  else none

/-- The oriented edge from the new vertex depends on the oriented edge. -/
theorem newOrientedEdge_eq {d d' : Σ p, M.Dart p} (h : M.toCellGluing.SameDirection d d') :
    M.newOrientedEdge e d = M.newOrientedEdge e d' := by
  obtain ⟨hd, rfl⟩ := h
  have h₁ : M.toCellGluing.edgeOf (M.toCellGluing.flip (M.glue d)) = M.toCellGluing.edgeOf d :=
    (M.edgeOf_flip _).trans (M.edgeOf_glue hd)
  by_cases he : M.toCellGluing.edgeOf d = e
  · refine (dif_pos he).trans (Eq.trans ?_ (dif_pos (h₁.trans he)).symm)
    have hd' : M.toCellGluing.IsInterior (DartAlong.flip ⟨d, he⟩).flip.1 := by
      rwa [DartAlong.flip_flip]
    refine congrArg some (Quot.sound ⟨(M.isInterior_subdivideDarts_inr e _).2 hd', ?_⟩)
    rw [M.flip_glue_subdivideDarts_inr e hd']
    refine congrArg (fun x => M.subdivideDarts e (Sum.inr x)) (Subtype.ext ?_)
    exact (M.flip_flip' _).trans (congrArg M.glue (M.flip_flip' d).symm)
  · have hn {x : Σ p, M.Dart p} (hx : M.toCellGluing.edgeOf x ≠ e) :
        M.newOrientedEdge e x = none := dif_neg hx
    exact (hn he).trans (hn fun h => he (h₁.symm.trans h)).symm

/-- New darts are on one oriented edge when the other ends of their old darts were. -/
theorem mk_subdivideDarts_inr_iff (d d' : M.DartAlong e) :
    Quot.mk (M.subdivideGluing e).SameDirection (M.subdivideDarts e (Sum.inr d)) =
        Quot.mk _ (M.subdivideDarts e (Sum.inr d')) ↔
      Quot.mk M.toCellGluing.SameDirection d.flip.1 = Quot.mk _ d'.flip.1 := by
  constructor
  · intro h
    exact Sum.inr_injective ((M.orientedEdgeAlong_mk e (Sum.inr d)).symm.trans
      ((congrArg _ h).trans (M.orientedEdgeAlong_mk e (Sum.inr d'))))
  · intro h
    have h₁ := congrArg (Quot.lift (M.newOrientedEdge e) fun _ _ => M.newOrientedEdge_eq e) h
    have h₂ (d : M.DartAlong e) : M.newOrientedEdge e d.flip.1 =
        some (Quot.mk _ (M.subdivideDarts e (Sum.inr d))) :=
      (dif_pos d.flip.2).trans
        (congrArg (fun x => some (Quot.mk _ (M.subdivideDarts e (Sum.inr x)))) d.flip_flip)
    exact Option.some_injective _ ((h₂ d).symm.trans (h₁.trans (h₂ d')))

/-- The free side at the other end of a free side. -/
theorem exists_free_eqvGen_flip {d : Σ p, M.Dart p} (hd : ¬ M.toCellGluing.IsInterior d) :
    ∃ d', ¬ M.toCellGluing.IsInterior d' ∧
      Relation.EqvGen M.toCellGluing.SameDirection (M.toCellGluing.flip d) d' := by
  by_contra! h
  let g : Perm (Σ p, M.Dart p) := M.toCellGluing.flip * M.glue
  have hg (n : ℕ) : Relation.EqvGen M.toCellGluing.SameDirection (M.toCellGluing.flip d)
      ((g ^ n) (M.toCellGluing.flip d)) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [pow_succ']
      exact ih.trans _ _ _ (.rel _ _ ⟨not_not.1 (mt (h _) (not_not.2 ih)), rfl⟩)
  obtain ⟨n, hn⟩ : ∃ n, orderOf g = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (orderOf_pos g)).symm⟩
  have h₁ : (g ^ (n + 1)) (M.toCellGluing.flip d) = M.toCellGluing.flip d := by
    rw [← hn, pow_orderOf_eq_one, Perm.one_apply]
  rw [pow_succ'] at h₁
  have h₂ : M.glue ((g ^ n) (M.toCellGluing.flip d)) = d := M.toCellGluing.flip.injective h₁
  refine hd ?_
  rw [← h₂, CellGluing.IsInterior, M.glue_glue]
  exact Ne.symm (not_not.1 (mt (h _) (not_not.2 (hg n))))

/-- An edge on the boundary has two free sides. -/
theorem ncard_free_of_isBoundaryEdge (he : M.toCellGluing.IsBoundaryEdge e) :
    {d | M.toCellGluing.edgeOf d = e ∧ ¬ M.toCellGluing.IsInterior d}.ncard = 2 := by
  obtain ⟨d, hd, rfl⟩ := he
  obtain ⟨d', hd', h⟩ := M.exists_free_eqvGen_flip hd
  have hne : d ≠ d' := fun h' => M.not_eqvGen_flip d (h' ▸ h.symm)
  refine (congrArg Set.ncard (Set.ext fun x => ?_)).trans (Set.ncard_pair hne)
  constructor
  · rintro ⟨hx, hx'⟩
    rcases M.eqvGen_or_of_edgeOf_eq hx with h₁ | h₁
    · exact Or.inl (congrArg Subtype.val
        (M.freeDart_eq_of_eqvGen (x := ⟨x, hx'⟩) (y := ⟨d, hd⟩) h₁))
    · exact Or.inr (congrArg Subtype.val (M.freeDart_eq_of_eqvGen (x := ⟨x, hx'⟩) (y := ⟨d', hd'⟩)
        (h₁.trans _ _ _ h)))
  · rintro (rfl | rfl)
    · exact ⟨rfl, hd⟩
    · exact ⟨(M.edgeOf_eq_of_eqvGen h).symm.trans (M.edgeOf_flip d), hd'⟩

/-- The darts along the edge are two for each edge of the spheres that belongs to it. -/
theorem card_dartAlong :
    Nat.card (M.DartAlong e) = 2 * {x | Quot.mk M.toCellGluing.SameEdge x = e}.ncard := by
  have := Fintype.ofFinite M.Cell
  have h₁ : M.DartAlong e ≃ Σ p, {d // (M.sphere p).edge d ∈ M.edgesAlong e p} :=
    ⟨fun d => ⟨d.1.1, d.1.2, d.2⟩, fun d => ⟨⟨d.1, d.2.1⟩, d.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have h₂ : {x | Quot.mk M.toCellGluing.SameEdge x = e} ≃ Σ p, M.edgesAlong e p :=
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr h₁, ← Nat.card_coe_set_eq, Nat.card_congr h₂, Nat.card_sigma, Nat.card_sigma,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => card_edge_mem _ _

/-- The vertices of the spheres after the cut: the old ones and one for each cut edge. -/
def subdivideVertex : (Σ p, M.Vertex p) ⊕ {x | Quot.mk M.toCellGluing.SameEdge x = e} ≃
    Σ p, (M.subdivideGluing e).Vertex p where
  toFun := Sum.elim (fun v => ⟨v.1, Sum.inl v.2⟩) fun x => ⟨x.1.1, Sum.inr ⟨x.1.2, x.2⟩⟩
  invFun v := match v with
    | ⟨p, Sum.inl v⟩ => Sum.inl ⟨p, v⟩
    | ⟨p, Sum.inr x⟩ => Sum.inr ⟨⟨p, x.1⟩, x.2⟩
  left_inv := by rintro (v | x) <;> rfl
  right_inv := by rintro ⟨p, v | x⟩ <;> rfl

/-- The spheres have finitely many vertices. -/
theorem finite_vertex : Finite (Σ p, M.Vertex p) :=
  have := fun p => Finite.of_surjective _ (M.sphere p).vert_surjective
  inferInstance

/-- The link of an old vertex keeps its Euler characteristic. -/
theorem twiceLinkEulerChar_subdivideMVertex_some (v : M.toCellGluing.MVertex) :
    (M.subdivideGluing e).twiceLinkEulerChar (M.subdivideMVertex e (some v)) =
      M.toCellGluing.twiceLinkEulerChar v := by
  have hl (d : Σ p, M.Dart p) : (M.subdivideGluing e).vertexOf (M.subdivideDarts e (Sum.inl d)) =
      M.subdivideMVertex e (some v) ↔ M.toCellGluing.vertexOf d = v := by
    rw [← M.subdivideMVertex_some e, Equiv.apply_eq_iff_eq, Option.some_inj]
  have hr (d : M.DartAlong e) : (M.subdivideGluing e).vertexOf (M.subdivideDarts e (Sum.inr d)) ≠
      M.subdivideMVertex e (some v) := by
    rw [← M.subdivideMVertex_none e, Ne, Equiv.apply_eq_iff_eq]
    exact (Option.some_ne_none v).symm
  have h₁ : Quot.mk (M.subdivideGluing e).SameDirection ''
      {d | (M.subdivideGluing e).vertexOf d = M.subdivideMVertex e (some v)} =
      M.cutOrientedEdgeMap e '' (Quot.mk _ '' {d | M.toCellGluing.vertexOf d = v}) := by
    ext ω
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨d | d, rfl⟩ := (M.subdivideDarts e).surjective d
      · exact ⟨_, ⟨d, (hl d).1 hd, rfl⟩, rfl⟩
      · exact absurd hd (hr d)
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨_, (hl d).2 hd, rfl⟩
  have key (P : (Σ p, (M.subdivideGluing e).Dart p) → Prop) (Q : (Σ p, M.Dart p) → Prop)
      (hPQ : ∀ d, P (M.subdivideDarts e (Sum.inl d)) ↔ Q d) :
      {d | (M.subdivideGluing e).vertexOf d = M.subdivideMVertex e (some v) ∧ P d}.ncard =
        {d | M.toCellGluing.vertexOf d = v ∧ Q d}.ncard := by
    rw [← ncard_preimage_equiv (M.subdivideDarts e), ncard_sum]
    refine (congrArg₂ (· + ·) (congrArg Set.ncard ?_) ((Set.ncard_eq_zero).2 ?_)).trans (add_zero _)
    · ext d
      exact and_congr (hl d) (hPQ d)
    · ext d
      exact iff_of_false (fun h => hr d h.1) id
  have h₄ : {w | Quot.mk (M.subdivideGluing e).SameVertex w =
      M.subdivideMVertex e (some v)}.ncard =
        {w | Quot.mk M.toCellGluing.SameVertex w = v}.ncard := by
    have := M.finite_vertex
    have := M.finiteEdge
    rw [← ncard_preimage_equiv (M.subdivideVertex e), ncard_sum]
    refine (congrArg₂ (· + ·) (congrArg Set.ncard ?_) ((Set.ncard_eq_zero).2 ?_)).trans (add_zero _)
    · ext w
      exact (M.subdivideMVertex e).apply_eq_iff_eq (x := some (Quot.mk _ w)).trans
        Option.some_inj
    · ext x
      exact iff_of_false (fun h => Option.some_ne_none v
        (((M.subdivideMVertex e).symm_apply_apply (some v)).symm.trans (congrArg _ h.symm))) id
  rw [CellGluing.twiceLinkEulerChar, CellGluing.twiceLinkEulerChar, h₁,
    Set.ncard_image_of_injective _ (M.cutOrientedEdgeMap_injective e), h₄,
    key _ _ (M.isInterior_subdivideDarts_inl e),
    key _ _ fun d => not_congr (M.isInterior_subdivideDarts_inl e d)]

/-- The darts at the new vertex are the new ones. -/
theorem vertexOf_eq_subdivideMVertex_none (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    (M.subdivideGluing e).vertexOf (M.subdivideDarts e z) = M.subdivideMVertex e none ↔
      z.isRight := by
  rcases z with d | d
  · rw [← M.subdivideMVertex_some e, Equiv.apply_eq_iff_eq]
    simp
  · exact iff_of_true (M.subdivideMVertex_none e d).symm rfl

/-- Two oriented edges start at the new vertex. -/
theorem ncard_orientedEdge_none : (Quot.mk (M.subdivideGluing e).SameDirection ''
    {d | (M.subdivideGluing e).vertexOf d = M.subdivideMVertex e none}).ncard = 2 := by
  obtain ⟨d, hd⟩ := M.edgeOf_surjective e
  let a : M.DartAlong e := ⟨d, hd⟩
  have hne : Quot.mk (M.subdivideGluing e).SameDirection (M.subdivideDarts e (Sum.inr a)) ≠
      Quot.mk _ (M.subdivideDarts e (Sum.inr a.flip)) := fun h =>
    M.not_eqvGen_flip a.flip.1 (Quot.eqvGen_exact ((M.mk_subdivideDarts_inr_iff e a a.flip).1 h))
  refine (congrArg Set.ncard (Set.ext fun ω => ?_)).trans (Set.ncard_pair hne)
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨x | x, rfl⟩ := (M.subdivideDarts e).surjective d
    · exact absurd ((M.vertexOf_eq_subdivideMVertex_none e _).1 hd) (by simp)
    · rcases M.eqvGen_or_of_edgeOf_eq (x.flip.2.trans a.flip.2.symm) with h | h
      · exact Or.inl ((M.mk_subdivideDarts_inr_iff e _ _).2 (Quot.eqvGen_sound h))
      · exact Or.inr ((M.mk_subdivideDarts_inr_iff e _ _).2 (Quot.eqvGen_sound h))
  · rintro (rfl | rfl)
    · exact ⟨_, (M.vertexOf_eq_subdivideMVertex_none e (Sum.inr a)).2 rfl, rfl⟩
    · exact ⟨_, (M.vertexOf_eq_subdivideMVertex_none e (Sum.inr a.flip)).2 rfl, rfl⟩

/-- The darts at the new vertex with a property, counted along the edge. -/
theorem ncard_vertexOf_none (P : (Σ p, (M.subdivideGluing e).Dart p) → Prop)
    (Q : (Σ p, M.Dart p) → Prop)
    (hPQ : ∀ d : M.DartAlong e, P (M.subdivideDarts e (Sum.inr d)) ↔ Q d.flip.1) :
    {d | (M.subdivideGluing e).vertexOf d = M.subdivideMVertex e none ∧ P d}.ncard =
      {d : M.DartAlong e | Q d.1}.ncard := by
  have hf : Involutive (DartAlong.flip (M := M) (e := e)) := DartAlong.flip_flip
  rw [← ncard_preimage_equiv (M.subdivideDarts e), ncard_sum,
    ← ncard_preimage_equiv hf.toPerm {d : M.DartAlong e | Q d.1}]
  refine (congrArg₂ (· + ·) ((Set.ncard_eq_zero).2 ?_) (congrArg Set.ncard ?_)).trans (zero_add _)
  · ext d
    refine iff_of_false (fun h => ?_) id
    exact absurd ((M.vertexOf_eq_subdivideMVertex_none e (Sum.inl d)).1 h.1) (by simp)
  · ext d
    exact (and_iff_right ((M.vertexOf_eq_subdivideMVertex_none e (Sum.inr d)).2 rfl)).trans (hPQ d)

/-- The link of the new vertex. -/
theorem twiceLinkEulerChar_subdivideMVertex_none :
    (M.subdivideGluing e).twiceLinkEulerChar (M.subdivideMVertex e none) =
      4 - {d | M.toCellGluing.edgeOf d = e ∧ ¬ M.toCellGluing.IsInterior d}.ncard := by
  have h₁ : {d | M.toCellGluing.edgeOf d = e ∧ ¬ M.toCellGluing.IsInterior d}.ncard =
      {d : M.DartAlong e | ¬ M.toCellGluing.IsInterior d.1}.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext d
    simp [and_comm]
  have h₂ : {d : M.DartAlong e | M.toCellGluing.IsInterior d.1}.ncard +
      {d : M.DartAlong e | ¬ M.toCellGluing.IsInterior d.1}.ncard =
        2 * {x | Quot.mk M.toCellGluing.SameEdge x = e}.ncard := by
    rw [← M.card_dartAlong e]
    exact Set.ncard_add_ncard_compl _
  have h₃ : {w | Quot.mk (M.subdivideGluing e).SameVertex w = M.subdivideMVertex e none}.ncard =
      {x | Quot.mk M.toCellGluing.SameEdge x = e}.ncard := by
    have := M.finite_vertex
    have := M.finiteEdge
    rw [← ncard_preimage_equiv (M.subdivideVertex e), ncard_sum]
    refine (congrArg₂ (· + ·) ((Set.ncard_eq_zero).2 ?_) (congrArg Set.ncard ?_)).trans
      ((zero_add _).trans (Set.ncard_univ _))
    · ext w
      exact iff_of_false (fun h => Option.some_ne_none _
        (((M.subdivideMVertex e).symm_apply_apply none).symm.trans (congrArg _ h.symm)).symm) id
    · ext x
      exact iff_of_true ((M.subdivideMVertex e).symm.injective
        ((Equiv.symm_apply_apply _ none).trans rfl).symm) trivial
  rw [CellGluing.twiceLinkEulerChar, M.ncard_orientedEdge_none e, h₃, h₁,
    M.ncard_vertexOf_none e _ _ (M.isInterior_subdivideDarts_inr e),
    M.ncard_vertexOf_none e _ (fun d => ¬ M.toCellGluing.IsInterior d) fun d =>
      not_congr (M.isInterior_subdivideDarts_inr e d)]
  have h₄ := congrArg (Nat.cast (R := ℤ)) h₂
  push_cast at h₄ ⊢
  linarith

/-- The old vertices on the boundary. -/
theorem isBoundaryVertex_subdivideMVertex_some (v : M.toCellGluing.MVertex) :
    (M.subdivideGluing e).IsBoundaryVertex (M.subdivideMVertex e (some v)) ↔
      M.toCellGluing.IsBoundaryVertex v := by
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨d | d, rfl⟩ := (M.subdivideDarts e).surjective d
    · rw [← M.subdivideMVertex_some e, Equiv.apply_eq_iff_eq, Option.some_inj] at h
      exact ⟨d, mt (M.isInterior_subdivideDarts_inl e d).2 hd, h⟩
    · rw [← M.subdivideMVertex_none e, Equiv.apply_eq_iff_eq] at h
      exact absurd h.symm (Option.some_ne_none v)
  · rintro ⟨d, hd, rfl⟩
    exact ⟨_, mt (M.isInterior_subdivideDarts_inl e d).1 hd, rfl⟩

/-- The new vertex is on the boundary when the edge is. -/
theorem isBoundaryVertex_subdivideMVertex_none :
    (M.subdivideGluing e).IsBoundaryVertex (M.subdivideMVertex e none) ↔
      M.toCellGluing.IsBoundaryEdge e := by
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨d | d, rfl⟩ := (M.subdivideDarts e).surjective d
    · exact absurd ((M.vertexOf_eq_subdivideMVertex_none e _).1 h) (by simp)
    · exact ⟨d.flip.1, mt (M.isInterior_subdivideDarts_inr e d).2 hd, d.flip.2⟩
  · rintro ⟨d, hd, he⟩
    refine ⟨M.subdivideDarts e (Sum.inr (DartAlong.flip ⟨d, he⟩)), fun h => hd ?_,
      (M.vertexOf_eq_subdivideMVertex_none e _).2 rfl⟩
    rw [M.isInterior_subdivideDarts_inr, DartAlong.flip_flip] at h
    exact h

/-- A combinatorial 3-manifold after its edge `e` was cut in two by a new vertex. -/
noncomputable def subdivide : CombinatorialThreeManifold where
  toCellGluing := M.subdivideGluing e
  twiceLinkEulerChar_eq v := by
    obtain ⟨_ | v, rfl⟩ := (M.subdivideMVertex e).surjective v
    · rw [M.isBoundaryVertex_subdivideMVertex_none, M.twiceLinkEulerChar_subdivideMVertex_none]
      refine ⟨fun he => by rw [M.ncard_free_of_isBoundaryEdge e he]; norm_num, fun he => ?_⟩
      have h : {d | M.toCellGluing.edgeOf d = e ∧ ¬ M.toCellGluing.IsInterior d} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun d hd => he ⟨d, hd.2, hd.1⟩
      rw [h, Set.ncard_empty]
      norm_num
    · rw [M.isBoundaryVertex_subdivideMVertex_some, M.twiceLinkEulerChar_subdivideMVertex_some]
      exact M.twiceLinkEulerChar_eq v

/-- A new vertex on an edge on the boundary counts once in the doubled vertex number. -/
theorem twiceVertexNumber_subdivide (he : M.toCellGluing.IsBoundaryEdge e) :
    (M.subdivide e).twiceVertexNumber = M.twiceVertexNumber + 1 := by
  have hfin : Finite M.toCellGluing.MVertex :=
    have := M.finite_vertex
    Finite.of_surjective _ Quot.exists_rep
  let f : M.toCellGluing.MVertex ⊕ Unit ≃ (M.subdivide e).toCellGluing.MVertex :=
    (Equiv.optionEquivSumPUnit _).symm.trans (M.subdivideMVertex e)
  have h₁ : f ⁻¹' {v | ¬ (M.subdivide e).toCellGluing.IsBoundaryVertex v} =
      Sum.inl '' {v | ¬ M.toCellGluing.IsBoundaryVertex v} := by
    ext (v | v)
    · rw [Sum.inl_injective.mem_set_image]
      exact not_congr (M.isBoundaryVertex_subdivideMVertex_some e v)
    · exact iff_of_false (fun h => h ((M.isBoundaryVertex_subdivideMVertex_none e).2 he)) (by simp)
  have h₂ : f ⁻¹' {v | (M.subdivide e).toCellGluing.IsBoundaryVertex v} =
      insert (Sum.inr ()) (Sum.inl '' {v | M.toCellGluing.IsBoundaryVertex v}) := by
    ext (v | v)
    · rw [Set.mem_insert_iff, or_iff_right Sum.inl_ne_inr, Sum.inl_injective.mem_set_image]
      exact M.isBoundaryVertex_subdivideMVertex_some e v
    · exact iff_of_true ((M.isBoundaryVertex_subdivideMVertex_none e).2 he) (Set.mem_insert _ _)
  rw [twiceVertexNumber, twiceVertexNumber, ← ncard_preimage_equiv f, ← ncard_preimage_equiv f, h₁,
    h₂, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_image_of_injective _ Sum.inl_injective, add_assoc]

end TuraevViro.CombinatorialThreeManifold
