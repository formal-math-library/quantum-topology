/-
Edges and vertices of a combinatorial 3-manifold after a free 2-cell was cut in two.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.CutCobordism

/-!
# Edges and vertices after the cut

After a free 2-cell of a combinatorial 3-manifold was cut in two, the manifold has one more edge,
which lies on its boundary. The other edges and the vertices are the old ones.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.cutMEdge`: the edges after the cut.
-/

namespace TuraevViro

open Equiv CombinatorialMapB Function

namespace CombinatorialThreeManifold

variable (M : CombinatorialThreeManifold) (p : M.Cell) {x y : M.Dart p}
  (hx : ¬ M.toCellGluing.IsInterior ⟨p, x⟩) (hf : (M.sphere p).face x = (M.sphere p).face y)
  (hv : (M.sphere p).vert x ≠ (M.sphere p).vert y)

/-- Every edge of the manifold runs along a dart. -/
theorem edgeOf_surjective : Surjective M.toCellGluing.edgeOf := fun e => by
  obtain ⟨⟨p, e⟩, rfl⟩ := Quot.exists_rep e
  obtain ⟨d, rfl⟩ := (M.sphere p).edge_surjective e
  exact ⟨⟨p, d⟩, rfl⟩

/-- Old darts run along one edge after the cut when they did before. -/
theorem edgeOf_cutDarts_inl_iff (d d' : Σ q, M.Dart q) :
    (M.cutGluing p hx hf hv).edgeOf (M.cutDarts p hx hf hv (Sum.inl d)) =
        (M.cutGluing p hx hf hv).edgeOf (M.cutDarts p hx hf hv (Sum.inl d')) ↔
      M.toCellGluing.edgeOf d = M.toCellGluing.edgeOf d' := by
  have hm {e e' : Σ q, M.Dart q} : (Quot.mk (M.cutGluing p hx hf hv).SameDirection
      (M.cutDarts p hx hf hv (Sum.inl e)) = Quot.mk _ (M.cutDarts p hx hf hv (Sum.inl e'))) ↔
      Quot.mk M.toCellGluing.SameDirection e = Quot.mk _ e' := by
    rw [← M.cutOrientedEdge_mk p hx hf hv, ← M.cutOrientedEdge_mk p hx hf hv,
      Equiv.apply_eq_iff_eq]
    exact Sum.inl_injective.eq_iff
  have hflip (e : Σ q, M.Dart q) : (M.cutGluing p hx hf hv).flip
      (M.cutDarts p hx hf hv (Sum.inl e)) =
        M.cutDarts p hx hf hv (Sum.inl (M.toCellGluing.flip e)) :=
    M.cutFlip_cutDart p x y (Sum.inl e)
  constructor
  · intro h
    rcases (M.cutFace p hx hf hv).eqvGen_or_of_edgeOf_eq h with h | h
    · exact M.edgeOf_eq_of_eqvGen (Quot.eqvGen_exact (hm.1 (Quot.eqvGen_sound h)))
    · exact (M.edgeOf_eq_of_eqvGen (Quot.eqvGen_exact (hm.1 ((Quot.eqvGen_sound h).trans
        (congrArg _ (hflip d')))))).trans (M.edgeOf_flip d')
  · intro h
    rcases M.eqvGen_or_of_edgeOf_eq h with h | h
    · exact (M.cutFace p hx hf hv).edgeOf_eq_of_eqvGen
        (Quot.eqvGen_exact (hm.2 (Quot.eqvGen_sound h)))
    · exact ((M.cutFace p hx hf hv).edgeOf_eq_of_eqvGen (Quot.eqvGen_exact
        ((hm.2 (Quot.eqvGen_sound h)).trans (congrArg _ (hflip d')).symm))).trans
          ((M.cutFace p hx hf hv).edgeOf_flip _)

/-- The two new darts run along one edge. -/
theorem edgeOf_cutDarts_inr (b : Bool) :
    (M.cutGluing p hx hf hv).edgeOf (M.cutDarts p hx hf hv (Sum.inr b)) =
      (M.cutGluing p hx hf hv).edgeOf (M.cutDarts p hx hf hv (Sum.inr false)) := by
  cases b
  · rfl
  · exact (congrArg _ (M.cutFlip_cutDart p x y (Sum.inr false)).symm).trans
      ((M.cutFace p hx hf hv).edgeOf_flip _)

/-- Old and new darts run along different edges. -/
theorem edgeOf_cutDarts_ne (d : Σ q, M.Dart q) (b : Bool) :
    (M.cutGluing p hx hf hv).edgeOf (M.cutDarts p hx hf hv (Sum.inl d)) ≠
      (M.cutGluing p hx hf hv).edgeOf (M.cutDarts p hx hf hv (Sum.inr b)) := fun h => by
  have hm {e : Σ q, M.Dart q} {c : Bool} : Quot.mk (M.cutGluing p hx hf hv).SameDirection
      (M.cutDarts p hx hf hv (Sum.inl e)) ≠ Quot.mk _ (M.cutDarts p hx hf hv (Sum.inr c)) := by
    rw [← M.cutOrientedEdge_mk p hx hf hv, ← M.cutOrientedEdge_mk p hx hf hv]
    exact fun h => Sum.inl_ne_inr ((M.cutOrientedEdge p hx hf hv).injective h)
  rcases (M.cutFace p hx hf hv).eqvGen_or_of_edgeOf_eq h with h | h
  · exact hm (Quot.eqvGen_sound h)
  · exact hm ((Quot.eqvGen_sound h).trans
      (congrArg _ (M.cutFlip_cutDart p x y (Sum.inr b))))

/-- The edges after the cut: the old ones and the new one. -/
noncomputable def cutMEdge :
    Option M.toCellGluing.MEdge ≃ (M.cutGluing p hx hf hv).MEdge :=
  Equiv.ofBijective (fun e => (M.cutGluing p hx hf hv).edgeOf (M.cutDarts p hx hf hv
    (e.elim (Sum.inr false) fun e => Sum.inl (surjInv M.edgeOf_surjective e)))) <| by
    constructor
    · rintro (_ | e) (_ | e') h
      · rfl
      · exact absurd h.symm (M.edgeOf_cutDarts_ne p hx hf hv _ _)
      · exact absurd h (M.edgeOf_cutDarts_ne p hx hf hv _ _)
      · exact congrArg some ((surjInv_eq M.edgeOf_surjective e).symm.trans
          (((M.edgeOf_cutDarts_inl_iff p hx hf hv _ _).1 h).trans
            (surjInv_eq M.edgeOf_surjective e')))
    · intro e
      obtain ⟨d, rfl⟩ := (M.cutFace p hx hf hv).edgeOf_surjective e
      obtain ⟨d | b, rfl⟩ := (M.cutDarts p hx hf hv).surjective d
      · exact ⟨some (M.toCellGluing.edgeOf d),
          (M.edgeOf_cutDarts_inl_iff p hx hf hv _ _).2 (surjInv_eq M.edgeOf_surjective _)⟩
      · exact ⟨none, (M.edgeOf_cutDarts_inr p hx hf hv b).symm⟩

/-- The edge of an old dart after the cut. -/
theorem cutMEdge_some (d : Σ q, M.Dart q) :
    M.cutMEdge p hx hf hv (some (M.toCellGluing.edgeOf d)) =
      (M.cutGluing p hx hf hv).edgeOf (M.cutDarts p hx hf hv (Sum.inl d)) :=
  (M.edgeOf_cutDarts_inl_iff p hx hf hv _ _).2 (surjInv_eq M.edgeOf_surjective _)

/-- The edge of the new darts. -/
theorem cutMEdge_none (b : Bool) :
    M.cutMEdge p hx hf hv none =
      (M.cutGluing p hx hf hv).edgeOf (M.cutDarts p hx hf hv (Sum.inr b)) :=
  (M.edgeOf_cutDarts_inr p hx hf hv b).symm

/-- The old edges on the boundary are on the boundary after the cut. -/
theorem isBoundaryEdge_cutMEdge_some (e : M.toCellGluing.MEdge) :
    (M.cutGluing p hx hf hv).IsBoundaryEdge (M.cutMEdge p hx hf hv (some e)) ↔
      M.toCellGluing.IsBoundaryEdge e := by
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨d | b, rfl⟩ := (M.cutDarts p hx hf hv).surjective d
    · rw [← M.cutMEdge_some p hx hf hv, Equiv.apply_eq_iff_eq, Option.some_inj] at h
      exact ⟨d, mt (M.isInterior_cutDart_inl p hx hf hv d).2 hd, h⟩
    · rw [← M.cutMEdge_none p hx hf hv, Equiv.apply_eq_iff_eq] at h
      exact absurd h.symm (Option.some_ne_none e)
  · rintro ⟨d, hd, rfl⟩
    exact ⟨_, mt (M.isInterior_cutDart_inl p hx hf hv d).1 hd, (M.cutMEdge_some p hx hf hv d).symm⟩

/-- The new edge is on the boundary. -/
theorem isBoundaryEdge_cutMEdge_none :
    (M.cutGluing p hx hf hv).IsBoundaryEdge (M.cutMEdge p hx hf hv none) :=
  ⟨_, M.not_isInterior_cutDart_inr p hx hf hv false, (M.cutMEdge_none p hx hf hv false).symm⟩

/-- The cut keeps the vertex number. -/
theorem twiceVertexNumber_cutFace :
    (M.cutFace p hx hf hv).twiceVertexNumber = M.twiceVertexNumber := by
  rw [twiceVertexNumber, twiceVertexNumber,
    ← ncard_preimage_equiv (M.cutMVertex p hx hf hv) {v | M.toCellGluing.IsBoundaryVertex v},
    ← ncard_preimage_equiv (M.cutMVertex p hx hf hv) {v | ¬ M.toCellGluing.IsBoundaryVertex v}]
  congr 2
  · congr 1
    ext v
    exact not_congr (M.isBoundaryVertex_cutGluing p hx hf hv v)
  · ext v
    exact M.isBoundaryVertex_cutGluing p hx hf hv v

end CombinatorialThreeManifold

namespace CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type} [Finite D₁] [Finite D₂] [Finite D']
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N' : CombinatorialMapB D' V' E' F'} (M : CombinatorialCobordism N₁ N₂)

/-- The sides of the second surface with a new edge. -/
theorem cutTarget_target_side {ι : D₂ → D'} {d : D'} (h : N'.IsEdgeErasure N₂ ι d)
    (z : D₂ ⊕ Bool) : ((M.cutTarget h).target.side (h.dartEquiv z)).1 =
      M.manifold.cutDart (M.target.cutCell h) (Sum.map (fun a => (M.target.side a).1) id z) :=
  (congrArg Subtype.val (M.cutTargetSide_inr h _)).trans (M.target.cutSide_dartEquiv h _ z)

/-- The sides of the first surface when the second one has a new edge. -/
theorem cutTarget_source_side {ι : D₂ → D'} {d : D'} (h : N'.IsEdgeErasure N₂ ι d) (a : D₁) :
    ((M.cutTarget h).source.side a).1 =
      M.manifold.cutDart (M.target.cutCell h) (Sum.inl (M.source.side a).1) :=
  rfl

/-- The sides of the first surface with a new edge. -/
theorem cutSource_source_side {ι : D₁ → D'} {d : D'} (h : N'.IsEdgeErasure N₁ ι d)
    (z : D₁ ⊕ Bool) : ((M.cutSource h).source.side (h.mirror.dartEquiv z)).1 =
      M.manifold.cutDart (M.source.cutCell h.mirror)
        (Sum.map (fun a => (M.source.side a).1) id z) :=
  (congrArg Subtype.val (M.cutSourceSide_inl h _)).trans
    (M.source.cutSide_dartEquiv h.mirror _ z)

/-- The sides of the second surface when the first one has a new edge. -/
theorem cutSource_target_side {ι : D₁ → D'} {d : D'} (h : N'.IsEdgeErasure N₁ ι d) (a : D₂) :
    ((M.cutSource h).target.side a).1 =
      M.manifold.cutDart (M.source.cutCell h.mirror) (Sum.inl (M.target.side a).1) :=
  rfl

end CombinatorialCobordism

end TuraevViro
