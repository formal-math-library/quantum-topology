import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Other.Proofs.Knot.Tangle.CodeMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso

/-!
# Moves of tangle codes without boundary points

A tangle code without boundary points is the code of a link diagram, and the isomorphisms and
Reidemeister moves of the two kinds of codes are the same.
-/

namespace Canon.VirtualTangleDiagram

open Sum

variable {D D' : VirtualTangleDiagram 0}

/-- The edge at a slot of a closed code is the edge of its link diagram. -/
theorem edge_inl_toLinkDiagram (D : VirtualTangleDiagram 0) (x : Fin D.numCrossings × Fin 4) :
    D.edge (inl x) = inl (D.toLinkDiagram.edge x) := by
  change D.edge (inl x) = inl (Equiv.sumEmpty _ _ (D.edge (inl x)))
  cases D.edge (inl x) with
  | inl y => rfl
  | inr i => exact i.elim0

/-- The link diagram of the code of a link diagram is that diagram. -/
theorem toLinkDiagram_ofLinkDiagram (L : LinkDiagram) : (ofLinkDiagram L).toLinkDiagram = L := by
  obtain ⟨⟨n, k, e, h₁, h₂⟩, p, h₃⟩ := L
  simp only [toLinkDiagram, ofLinkDiagram, UnorientedVirtualTangleDiagram.toUnorientedDiagram,
    LinkDiagram.mk.injEq, UnorientedDiagram.mk.injEq, heq_eq_eq, true_and, and_true]
  exact Equiv.ext fun _ => rfl

/-- Closed codes are isomorphic exactly when their link diagrams are. -/
theorem toLinkDiagram_isIso_iff : D.toLinkDiagram.IsIso D'.toLinkDiagram ↔ D.IsIso D' := by
  constructor
  · rintro ⟨hfree, e, hsign, hedge⟩
    refine ⟨hfree, funext fun i => i.elim0, e, hsign, ?_⟩
    rintro (x | i)
    · rw [edge_inl_toLinkDiagram]
      show inl (Prod.map e id (D.toLinkDiagram.edge x)) = D'.edge (inl (Prod.map e id x))
      rw [edge_inl_toLinkDiagram]
      exact congrArg inl (hedge x)
    · exact i.elim0
  · rintro ⟨hfree, -, e, hsign, hedge⟩
    refine ⟨hfree, e, hsign, fun x => inl_injective (β := Fin 0) ?_⟩
    exact ((congrArg (Sum.map (Prod.map e id) id) (edge_inl_toLinkDiagram D x)).symm.trans
      (hedge (inl x))).trans (edge_inl_toLinkDiagram D' _)

/-- Kinks of a closed code are the kinks of its link diagram. -/
theorem toLinkDiagram_isKink_iff {c : Fin D.numCrossings} {s : Fin 4} :
    D.toLinkDiagram.IsKink c s ↔ D.IsKink c s := by
  rw [UnorientedVirtualTangleDiagram.IsKink, edge_inl_toLinkDiagram]
  exact ⟨fun h => congrArg inl h, fun h => inl_injective h⟩

/-- Bigons of a closed code are the bigons of its link diagram. -/
theorem toLinkDiagram_isBigon_iff {c d : Fin D.numCrossings} {s t : Fin 4} :
    D.toLinkDiagram.IsBigon c d s t ↔ D.IsBigon c d s t :=
  ⟨fun ⟨h, h₁, h₂, h₃⟩ => ⟨h, (edge_inl_toLinkDiagram D _).trans (congrArg inl h₁),
      (edge_inl_toLinkDiagram D _).trans (congrArg inl h₂), h₃⟩,
    fun ⟨h, h₁, h₂, h₃⟩ => ⟨h, inl_injective ((edge_inl_toLinkDiagram D _).symm.trans h₁),
      inl_injective ((edge_inl_toLinkDiagram D _).symm.trans h₂), h₃⟩⟩

/-- Triangles of a closed code are the triangles of its link diagram. -/
theorem toLinkDiagram_isTriangle_iff {a d c : Fin D.numCrossings} {s t u : Fin 4} :
    D.toLinkDiagram.IsTriangle a d c s t u ↔ D.IsTriangle a d c s t u :=
  ⟨fun ⟨h, h', h'', h₁, h₂, h₃, h₄⟩ => ⟨h, h', h'',
      (edge_inl_toLinkDiagram D _).trans (congrArg inl h₁),
      (edge_inl_toLinkDiagram D _).trans (congrArg inl h₂),
      (edge_inl_toLinkDiagram D _).trans (congrArg inl h₃), h₄⟩,
    fun ⟨h, h', h'', h₁, h₂, h₃, h₄⟩ => ⟨h, h', h'',
      inl_injective ((edge_inl_toLinkDiagram D _).symm.trans h₁),
      inl_injective ((edge_inl_toLinkDiagram D _).symm.trans h₂),
      inl_injective ((edge_inl_toLinkDiagram D _).symm.trans h₃), h₄⟩⟩

/-- Erasures in a closed code are the erasures in its link diagram. -/
theorem toLinkDiagram_isErasure_iff {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings} :
    D.toLinkDiagram.IsErasure S D'.toLinkDiagram.toUnorientedDiagram e ↔
      D.IsErasure S D'.toUnorientedVirtualTangleDiagram e := by
  let φ : (Fin D.numCrossings × Fin 4) ⊕ Fin 0 ≃
      Fin D.toLinkDiagram.numCrossings × Fin 4 :=
    Equiv.sumEmpty (Fin D.numCrossings × Fin 4) (Fin 0)
  have hpass : ∀ x, φ (D.passThrough S x) = D.toLinkDiagram.passThrough S (φ x) := by
    rintro (⟨c, s⟩ | i)
    · show φ (if c ∈ S then D.opposite (inl (c, s)) else inl (c, s)) =
        if c ∈ S then D.toLinkDiagram.opposite (c, s) else (c, s)
      exact (apply_ite φ _ _ _).trans rfl
    · exact i.elim0
  have hedge : ∀ x, φ (D.edge x) = D.toLinkDiagram.edge (φ x) := by
    rintro (y | i)
    · rfl
    · exact i.elim0
  have hmem : ∀ x y, y ∈ closureUnder D.edge (D.passThrough S) x ↔
      φ y ∈ closureUnder D.toLinkDiagram.edge (D.toLinkDiagram.passThrough S) (φ x) := fun x y =>
    (φ.injective.mem_finset_image).symm.trans
      (iff_of_eq (congrArg (φ y ∈ ·) (closureUnder_map φ hedge hpass x)))
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ⟨?_, fun h x => ?_⟩ ?_
  · rintro h (x | i)
    · rw [show D'.edge (inl x) = inl (D'.toLinkDiagram.edge x) from edge_inl_toLinkDiagram D' x]
      exact (hmem _ _).2 (h x)
    · exact i.elim0
  · exact (hmem _ _).1 (edge_inl_toLinkDiagram D' x ▸ h (inl x))
  · rw [show D'.toLinkDiagram.numComponents = D'.numComponents from
      UnorientedVirtualTangleDiagram.numComponents_toUnorientedDiagram _,
      show D.toLinkDiagram.numComponents = D.numComponents from
      UnorientedVirtualTangleDiagram.numComponents_toUnorientedDiagram _]

/-- The first move of closed codes is that of their link diagrams. -/
theorem toLinkDiagram_isReidemeisterOne_iff :
    D.toLinkDiagram.IsReidemeisterOne D'.toLinkDiagram ↔ D.IsReidemeisterOne D' :=
  ⟨fun ⟨c, s, e, hk, he, hs⟩ => ⟨funext fun i => i.elim0, c, s, e,
      toLinkDiagram_isKink_iff.1 hk, toLinkDiagram_isErasure_iff.1 he, hs⟩,
    fun ⟨_, c, s, e, hk, he, hs⟩ => ⟨c, s, e,
      toLinkDiagram_isKink_iff.2 hk, toLinkDiagram_isErasure_iff.2 he, hs⟩⟩

/-- The second move of closed codes is that of their link diagrams. -/
theorem toLinkDiagram_isReidemeisterTwo_iff :
    D.toLinkDiagram.IsReidemeisterTwo D'.toLinkDiagram ↔ D.IsReidemeisterTwo D' :=
  ⟨fun ⟨c, d, s, t, e, hb, he, hs⟩ => ⟨funext fun i => i.elim0, c, d, s, t, e,
      toLinkDiagram_isBigon_iff.1 hb, toLinkDiagram_isErasure_iff.1 he, hs⟩,
    fun ⟨_, c, d, s, t, e, hb, he, hs⟩ => ⟨c, d, s, t, e,
      toLinkDiagram_isBigon_iff.2 hb, toLinkDiagram_isErasure_iff.2 he, hs⟩⟩

/-- The third move of closed codes is that of their link diagrams. -/
theorem toLinkDiagram_isReidemeisterThree_iff :
    D.toLinkDiagram.IsReidemeisterThree D'.toLinkDiagram ↔ D.IsReidemeisterThree D' := by
  constructor
  · rintro ⟨hfree, a, d, c, s, t, u, e, ht, hs, hedge⟩
    refine ⟨hfree, funext fun i => i.elim0, a, d, c, s, t, u, e,
      toLinkDiagram_isTriangle_iff.1 ht, hs, ?_⟩
    rintro (x | i)
    · refine (congrArg (fun z => Sum.map (Prod.map e id) id (D.triangleSlide a d c s t u z))
        (edge_inl_toLinkDiagram D x)).trans ?_
      exact (congrArg inl (hedge x)).trans (edge_inl_toLinkDiagram D' _).symm
    · exact i.elim0
  · rintro ⟨hfree, -, a, d, c, s, t, u, e, ht, hs, hedge⟩
    refine ⟨hfree, a, d, c, s, t, u, e, toLinkDiagram_isTriangle_iff.2 ht, hs,
      fun x => inl_injective (β := Fin 0) ?_⟩
    exact ((congrArg (fun z => Sum.map (Prod.map e id) id (D.triangleSlide a d c s t u z))
      (edge_inl_toLinkDiagram D x)).symm.trans (hedge (inl x))).trans
      (edge_inl_toLinkDiagram D' _)

/-- A closed code is planar exactly when its link diagram is. -/
theorem toLinkDiagram_isPlanar_iff : D.toLinkDiagram.IsPlanar ↔ D.IsPlanar :=
  UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram _

/-- One move of closed codes is one move of their link diagrams. -/
theorem toLinkDiagram_reidemeisterStep_iff :
    D.toLinkDiagram.ReidemeisterStep D'.toLinkDiagram ↔ D.ReidemeisterStep D' := by
  constructor
  · rintro ⟨L, L', h, h', p, p', hR⟩
    rw [← toLinkDiagram_ofLinkDiagram L] at h p hR
    rw [← toLinkDiagram_ofLinkDiagram L'] at h' p' hR
    simp only [toLinkDiagram_isReidemeisterOne_iff, toLinkDiagram_isReidemeisterTwo_iff,
      toLinkDiagram_isReidemeisterThree_iff] at hR
    exact ⟨_, _, toLinkDiagram_isIso_iff.1 h, toLinkDiagram_isIso_iff.1 h',
      toLinkDiagram_isPlanar_iff.1 p, toLinkDiagram_isPlanar_iff.1 p', by tauto⟩
  · rintro ⟨D₁, D₂, h, h', p, p', hR⟩
    refine ⟨_, _, toLinkDiagram_isIso_iff.2 h, toLinkDiagram_isIso_iff.2 h',
      toLinkDiagram_isPlanar_iff.2 p, toLinkDiagram_isPlanar_iff.2 p', ?_⟩
    simp only [toLinkDiagram_isReidemeisterOne_iff, toLinkDiagram_isReidemeisterTwo_iff,
      toLinkDiagram_isReidemeisterThree_iff]
    tauto

end Canon.VirtualTangleDiagram
