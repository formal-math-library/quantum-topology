/-
A combinatorial 3-manifold with a new edge across a free 2-cell is a combinatorial 3-manifold.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.CutGluing

/-!
# The manifold with a free 2-cell cut in two

A new edge across a free 2-cell adds two darts, which are free and start at two oriented edges of
their own. So the Euler characteristics of the links of the vertices stay the same.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.cutFace`: the manifold with the new edge.
-/

namespace TuraevViro.CombinatorialThreeManifold

open Equiv CombinatorialMapB Function

variable (M : CombinatorialThreeManifold) (p : M.Cell) {x y : M.Dart p}
  (hx : ¬ M.toCellGluing.IsInterior ⟨p, x⟩) (hf : (M.sphere p).face x = (M.sphere p).face y)
  (hv : (M.sphere p).vert x ≠ (M.sphere p).vert y)

/-- A set in a sum of two types has as many elements as its two parts. -/
theorem ncard_sum {α β : Type*} [Finite α] [Finite β] (S : Set (α ⊕ β)) :
    S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  conv_lhs => rw [← Set.image_preimage_inl_union_image_preimage_inr S]
  rw [Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
  exact Sum.inr_ne_inl hb

/-- A bijection keeps the number of elements. -/
theorem ncard_preimage_equiv {α β : Type*} (e : α ≃ β) (S : Set β) : (e ⁻¹' S).ncard = S.ncard :=
  Set.ncard_preimage_of_injective_subset_range e.injective (by simp)

open Classical in
/-- The vertices of the spheres after the cut are the old ones. -/
noncomputable def cutVertex : (Σ q, (M.cutGluing p hx hf hv).Vertex q) ≃ Σ q, M.Vertex q :=
  Equiv.ofBijective (fun v => match v with
    | ⟨Sum.inl q, v⟩ => ⟨q.1, v⟩
    | ⟨Sum.inr _, v⟩ => ⟨p, (chordMap_isEdgeErasure (M.sphere p) hf hv).vertEquiv.symm v⟩) <| by
    constructor
    · rintro ⟨q | _, v⟩ ⟨q' | _, v'⟩ h
      · have h₁ : q = q' := Subtype.ext (congrArg Sigma.fst h)
        subst h₁
        exact congrArg (Sigma.mk (β := (M.cutGluing p hx hf hv).Vertex) (Sum.inl q))
          (eq_of_heq (Sigma.mk.inj h).2)
      · exact absurd (congrArg Sigma.fst h) q.2
      · exact absurd (congrArg Sigma.fst h).symm q'.2
      · exact congrArg (Sigma.mk (β := (M.cutGluing p hx hf hv).Vertex) (Sum.inr ()))
          (Equiv.injective _ (eq_of_heq (Sigma.mk.inj h).2))
    · rintro ⟨q, v⟩
      by_cases hq : q = p
      · subst hq
        exact ⟨⟨Sum.inr (), (chordMap_isEdgeErasure (M.sphere q) hf hv).vertEquiv v⟩,
          congrArg (Sigma.mk q) (Equiv.symm_apply_apply _ v)⟩
      · exact ⟨⟨Sum.inl ⟨q, hq⟩, v⟩, rfl⟩

/-- The vertex of the sphere at which a dart starts, for old and new darts. -/
def startVertex (x y : M.Dart p) : (Σ q, M.Dart q) ⊕ Bool → Σ q, M.Vertex q :=
  Sum.elim (fun d => ⟨d.1, (M.sphere d.1).vert d.2⟩)
    fun b => ⟨p, (M.sphere p).vert (bif b then y else x)⟩

/-- The darts of the gluing after the cut. -/
noncomputable def cutDarts : (Σ q, M.Dart q) ⊕ Bool ≃ Σ q, (M.cutGluing p hx hf hv).Dart q :=
  M.cutDart p

/-- The vertex at which a dart starts after the cut. -/
theorem cutVertex_vert (z : (Σ q, M.Dart q) ⊕ Bool) :
    M.cutVertex p hx hf hv (Sigma.map id (fun q => ((M.cutGluing p hx hf hv).sphere q).vert)
      (M.cutDarts p hx hf hv z)) = M.startVertex p x y z := by
  classical
  have hxy : x ≠ y := fun e => hv (congrArg _ e)
  have key (b : M.Dart p ⊕ Bool) (v : M.Vertex p)
      (h : (chordMap (M.sphere p) x y).vert b = (chordMap_isEdgeErasure _ hf hv).vertEquiv v) :
      M.cutVertex p hx hf hv ⟨Sum.inr (), (chordMap (M.sphere p) x y).vert b⟩ = ⟨p, v⟩ :=
    congrArg (Sigma.mk p) ((Equiv.symm_apply_eq _).2 h)
  rcases z with ⟨q, d⟩ | b
  · by_cases hq : q = p
    · subst hq
      refine (congrArg (fun e => M.cutVertex q hx hf hv (Sigma.map id _ e))
        (M.cutDart_inl q d)).trans (key _ _ ?_)
      exact ((chordMap_isEdgeErasure _ hf hv).vertEquiv_vert d).symm
    · exact congrArg (fun e => M.cutVertex p hx hf hv (Sigma.map id _ e))
        (M.cutDart_of_ne p ⟨q, hq⟩ d)
  · refine key _ _ ?_
    cases b
    · refine Eq.trans ?_ ((chordMap_isEdgeErasure _ hf hv).vertEquiv_vert x).symm
      exact (congrArg _ (chordRot_inl_left (M.sphere p) hxy)).symm.trans
        ((chordMap (M.sphere p) x y).vert_rot_eq _)
    · refine Eq.trans ?_ ((chordMap_isEdgeErasure _ hf hv).vertEquiv_vert y).symm
      exact (congrArg _ (chordRot_inl_right (M.sphere p))).symm.trans
        ((chordMap (M.sphere p) x y).vert_rot_eq _)

/-- An old dart is interior after the cut when it was. -/
theorem isInterior_cutDart_inl (d : Σ q, M.Dart q) :
    (M.cutGluing p hx hf hv).IsInterior (M.cutDarts p hx hf hv (Sum.inl d)) ↔
      M.toCellGluing.IsInterior d :=
  not_congr (M.cutGlue_inl_eq_iff p d)

/-- The new darts are not interior. -/
theorem not_isInterior_cutDart_inr (b : Bool) :
    ¬ (M.cutGluing p hx hf hv).IsInterior (M.cutDarts p hx hf hv (Sum.inr b)) :=
  not_not.2 (M.cutGlue_inr p b)

/-- The dart that runs along the edge of an old interior dart, on the 2-cell glued to its own. -/
theorem flip_glue_cutDart (d : Σ q, M.Dart q) :
    (M.cutGluing p hx hf hv).flip
        ((M.cutGluing p hx hf hv).glue (M.cutDarts p hx hf hv (Sum.inl d))) =
      M.cutDarts p hx hf hv (Sum.inl (M.toCellGluing.flip (M.glue d))) :=
  (congrArg (M.cutFlip p x y) (M.cutGlue_inl p d)).trans (M.cutFlip_cutDart p x y _)

/-- Vertices of the spheres are identified as before the cut. -/
theorem sameVertex_cutVertex_iff (v w : Σ q, (M.cutGluing p hx hf hv).Vertex q) :
    (M.cutGluing p hx hf hv).SameVertex v w ↔
      M.toCellGluing.SameVertex (M.cutVertex p hx hf hv v) (M.cutVertex p hx hf hv w) := by
  constructor
  · rintro ⟨d, hd, rfl, rfl⟩
    obtain ⟨d | b, rfl⟩ := (M.cutDarts p hx hf hv).surjective d
    · refine ⟨d, (M.isInterior_cutDart_inl p hx hf hv d).1 hd,
        M.cutVertex_vert p hx hf hv (Sum.inl d), ?_⟩
      exact (congrArg (fun e => M.cutVertex p hx hf hv (Sigma.map id
        (fun q => ((M.cutGluing p hx hf hv).sphere q).vert) e))
        (M.flip_glue_cutDart p hx hf hv d)).trans (M.cutVertex_vert p hx hf hv (Sum.inl _))
    · exact absurd hd (M.not_isInterior_cutDart_inr p hx hf hv b)
  · rintro ⟨d, hd, hv₁, hw⟩
    refine ⟨M.cutDarts p hx hf hv (Sum.inl d), (M.isInterior_cutDart_inl p hx hf hv d).2 hd,
      (M.cutVertex p hx hf hv).injective (hv₁.trans (M.cutVertex_vert p hx hf hv (Sum.inl d)).symm),
      (M.cutVertex p hx hf hv).injective (hw.trans ?_)⟩
    exact ((congrArg (fun e => M.cutVertex p hx hf hv (Sigma.map id
      (fun q => ((M.cutGluing p hx hf hv).sphere q).vert) e))
      (M.flip_glue_cutDart p hx hf hv d)).trans (M.cutVertex_vert p hx hf hv (Sum.inl _))).symm

/-- The vertices of the manifold after the cut are the old ones. -/
noncomputable def cutMVertex : (M.cutGluing p hx hf hv).MVertex ≃ M.toCellGluing.MVertex :=
  Quot.congr (M.cutVertex p hx hf hv) (M.sameVertex_cutVertex_iff p hx hf hv)

/-- The vertex of the manifold at which a dart starts after the cut. -/
theorem cutMVertex_vertexOf (z : (Σ q, M.Dart q) ⊕ Bool) :
    M.cutMVertex p hx hf hv ((M.cutGluing p hx hf hv).vertexOf (M.cutDarts p hx hf hv z)) =
      Quot.mk _ (M.startVertex p x y z) :=
  congrArg (Quot.mk _) (M.cutVertex_vert p hx hf hv z)

/-- The oriented edges after the cut: the old ones and one for each new dart. -/
noncomputable def cutOrientedEdge :
    Quot M.toCellGluing.SameDirection ⊕ Bool ≃ Quot (M.cutGluing p hx hf hv).SameDirection where
  toFun := Sum.elim (Quot.map (fun d => M.cutDarts p hx hf hv (Sum.inl d)) fun d d' h =>
      ⟨(M.isInterior_cutDart_inl p hx hf hv d).2 h.1, by
        rw [h.2, M.flip_glue_cutDart p hx hf hv]⟩)
    fun b => Quot.mk _ (M.cutDarts p hx hf hv (Sum.inr b))
  invFun := Quot.lift (fun d => Sum.map (Quot.mk _) id
      ((M.cutDarts p hx hf hv).symm d)) fun d d' h => by
    obtain ⟨hd, rfl⟩ := h
    obtain ⟨d | b, rfl⟩ := (M.cutDarts p hx hf hv).surjective d
    · rw [M.flip_glue_cutDart p hx hf hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg Sum.inl (Quot.sound ⟨(M.isInterior_cutDart_inl p hx hf hv d).1 hd, rfl⟩)
    · exact absurd hd (M.not_isInterior_cutDart_inr p hx hf hv b)
  left_inv := by
    rintro (d | b)
    · obtain ⟨d, rfl⟩ := Quot.exists_rep d
      exact congrArg (Sum.map (Quot.mk _) id) ((M.cutDarts p hx hf hv).symm_apply_apply (Sum.inl d))
    · exact congrArg (Sum.map (Quot.mk _) id) ((M.cutDarts p hx hf hv).symm_apply_apply (Sum.inr b))
  right_inv := by
    intro d
    obtain ⟨d, rfl⟩ := Quot.exists_rep d
    obtain ⟨d | b, rfl⟩ := (M.cutDarts p hx hf hv).surjective d
    · exact congrArg (Sum.elim _ _) (congrArg (Sum.map (Quot.mk _) id)
        ((M.cutDarts p hx hf hv).symm_apply_apply (Sum.inl d)))
    · exact congrArg (Sum.elim _ _) (congrArg (Sum.map (Quot.mk _) id)
        ((M.cutDarts p hx hf hv).symm_apply_apply (Sum.inr b)))

/-- The oriented edge of a dart after the cut. -/
theorem cutOrientedEdge_mk (z : (Σ q, M.Dart q) ⊕ Bool) :
    M.cutOrientedEdge p hx hf hv (Sum.map (Quot.mk _) id z) =
      Quot.mk _ (M.cutDarts p hx hf hv z) := by
  cases z <;> rfl

/-- The links of the vertices keep their Euler characteristics. -/
theorem twiceLinkEulerChar_cutGluing (v : (M.cutGluing p hx hf hv).MVertex) :
    (M.cutGluing p hx hf hv).twiceLinkEulerChar v =
      M.toCellGluing.twiceLinkEulerChar (M.cutMVertex p hx hf hv v) := by
  set w := M.cutMVertex p hx hf hv v
  have hz (z : (Σ q, M.Dart q) ⊕ Bool) :
      (M.cutGluing p hx hf hv).vertexOf (M.cutDarts p hx hf hv z) = v ↔
        (Quot.mk _ (M.startVertex p x y z) : M.toCellGluing.MVertex) = w :=
    (M.cutMVertex p hx hf hv).apply_eq_iff_eq.symm.trans
      (Eq.congr_left (M.cutMVertex_vertexOf p hx hf hv z))
  let T : Set Bool := {b | Quot.mk _ (M.startVertex p x y (Sum.inr b)) = w}
  have h₁ : (Quot.mk (M.cutGluing p hx hf hv).SameDirection ''
      {d | (M.cutGluing p hx hf hv).vertexOf d = v}).ncard =
      (Quot.mk M.toCellGluing.SameDirection '' {d | M.toCellGluing.vertexOf d = w}).ncard +
        T.ncard := by
    rw [← ncard_preimage_equiv (M.cutOrientedEdge p hx hf hv), ncard_sum]
    congr 2
    · ext ω
      constructor
      · rintro ⟨d, hd, hω⟩
        obtain ⟨z, rfl⟩ := (M.cutDarts p hx hf hv).surjective d
        rw [← M.cutOrientedEdge_mk p hx hf hv, Equiv.apply_eq_iff_eq] at hω
        rcases z with d | b
        · exact ⟨d, (hz _).1 hd, Sum.inl_injective hω⟩
        · exact absurd hω Sum.inr_ne_inl
      · rintro ⟨d, hd, rfl⟩
        exact ⟨M.cutDarts p hx hf hv (Sum.inl d), (hz _).2 hd, rfl⟩
    · ext b
      constructor
      · rintro ⟨d, hd, hω⟩
        obtain ⟨z, rfl⟩ := (M.cutDarts p hx hf hv).surjective d
        rw [← M.cutOrientedEdge_mk p hx hf hv, Equiv.apply_eq_iff_eq] at hω
        rcases z with d | c
        · exact absurd hω Sum.inl_ne_inr
        · obtain rfl : c = b := Sum.inr_injective hω
          exact (hz _).1 hd
      · intro hb
        exact ⟨M.cutDarts p hx hf hv (Sum.inr b), (hz _).2 hb, rfl⟩
  have h₂ : {d | (M.cutGluing p hx hf hv).vertexOf d = v ∧
      (M.cutGluing p hx hf hv).IsInterior d}.ncard =
      {d | M.toCellGluing.vertexOf d = w ∧ M.toCellGluing.IsInterior d}.ncard := by
    rw [← ncard_preimage_equiv (M.cutDarts p hx hf hv), ncard_sum]
    refine (congrArg₂ (· + ·) (congrArg Set.ncard ?_) ((Set.ncard_eq_zero).2 ?_)).trans (add_zero _)
    · ext d
      exact and_congr (hz _) (M.isInterior_cutDart_inl p hx hf hv d)
    · ext b
      exact iff_of_false (fun h => M.not_isInterior_cutDart_inr p hx hf hv b h.2) id
  have h₃ : {d | (M.cutGluing p hx hf hv).vertexOf d = v ∧
      ¬ (M.cutGluing p hx hf hv).IsInterior d}.ncard =
      {d | M.toCellGluing.vertexOf d = w ∧ ¬ M.toCellGluing.IsInterior d}.ncard + T.ncard := by
    rw [← ncard_preimage_equiv (M.cutDarts p hx hf hv), ncard_sum]
    congr 2
    · ext d
      exact and_congr (hz _) (not_congr (M.isInterior_cutDart_inl p hx hf hv d))
    · ext b
      exact (and_iff_left (M.not_isInterior_cutDart_inr p hx hf hv b)).trans (hz _)
  have h₄ : {u : Σ q, (M.cutGluing p hx hf hv).Vertex q |
      Quot.mk (M.cutGluing p hx hf hv).SameVertex u = v}.ncard =
      {u : Σ q, M.Vertex q | Quot.mk M.toCellGluing.SameVertex u = w}.ncard := by
    rw [← ncard_preimage_equiv (M.cutVertex p hx hf hv)]
    congr 1
    ext u
    exact (M.cutMVertex p hx hf hv).apply_eq_iff_eq.symm
  rw [CellGluing.twiceLinkEulerChar, CellGluing.twiceLinkEulerChar, h₁, h₂, h₃, h₄]
  push_cast
  ring

/-- The vertices on the boundary are the old ones. -/
theorem isBoundaryVertex_cutGluing (v : (M.cutGluing p hx hf hv).MVertex) :
    (M.cutGluing p hx hf hv).IsBoundaryVertex v ↔
      M.toCellGluing.IsBoundaryVertex (M.cutMVertex p hx hf hv v) := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨d | (_ | _), rfl⟩ := (M.cutDarts p hx hf hv).surjective d
    · exact ⟨d, mt (M.isInterior_cutDart_inl p hx hf hv d).2 hd,
        (M.cutMVertex_vertexOf p hx hf hv (Sum.inl d)).symm⟩
    · exact ⟨⟨p, x⟩, hx, (M.cutMVertex_vertexOf p hx hf hv (Sum.inr false)).symm⟩
    · exact ⟨⟨p, y⟩, mt (M.isInterior_corner p hf).2 hx,
        (M.cutMVertex_vertexOf p hx hf hv (Sum.inr true)).symm⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨M.cutDarts p hx hf hv (Sum.inl d), mt (M.isInterior_cutDart_inl p hx hf hv d).1 hd,
      (M.cutMVertex p hx hf hv).injective
        ((M.cutMVertex_vertexOf p hx hf hv (Sum.inl d)).trans h)⟩

/-- A combinatorial 3-manifold after a free 2-cell of the cell `p` was cut from the corner of `x`
to the corner of `y`. -/
noncomputable def cutFace : CombinatorialThreeManifold where
  toCellGluing := M.cutGluing p hx hf hv
  twiceLinkEulerChar_eq v := by
    rw [M.isBoundaryVertex_cutGluing p hx hf hv, M.twiceLinkEulerChar_cutGluing p hx hf hv]
    exact M.twiceLinkEulerChar_eq _

end TuraevViro.CombinatorialThreeManifold
