/-
The trivalent fat graph dual to an ideal triangulation.
-/
import Canon.Lemmas.Surface.FatGraph.Represents
import Canon.Surface.IdealTriangulation

/-!
# The fat graph of an ideal triangulation

An ideal triangulation without boundary edges has a dual fat graph: the darts are the sides of
the faces, the reversal exchanges the two sides of an edge, and the rotation runs clockwise
through the sides of a face.  It has no marked vertices and all valences are three.

* `Surface.FatGraph.ofTriangulation`: the graph.
* `Surface.FatGraph.isNormal_ofTriangulation`: it is normal.
-/

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S F E : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E}

/-- An edge which is no boundary edge has a second side. -/
theorem exists_other_side (hT : ∀ e, ¬ T.IsBoundaryEdge e) (p : F × Fin 3) :
    ∃ q : F × Fin 3, q ≠ p ∧ T.side q.1 q.2 = T.side p.1 p.2 := by
  by_contra h
  push Not at h
  exact hT _ ⟨p, rfl, fun q hq => by_contra fun hne => h q hne hq⟩

/-- The second side of an edge, which is no boundary edge. -/
def otherSide (hT : ∀ e, ¬ T.IsBoundaryEdge e) (p : F × Fin 3) : F × Fin 3 :=
  (exists_other_side hT p).choose

/-- The second side is a different one. -/
theorem otherSide_ne (hT : ∀ e, ¬ T.IsBoundaryEdge e) (p : F × Fin 3) : otherSide hT p ≠ p :=
  (exists_other_side hT p).choose_spec.1

/-- The second side lies on the same edge. -/
theorem side_otherSide (hT : ∀ e, ¬ T.IsBoundaryEdge e) (p : F × Fin 3) :
    T.side (otherSide hT p).1 (otherSide hT p).2 = T.side p.1 p.2 :=
  (exists_other_side hT p).choose_spec.2

/-- The second side is the only other one. -/
theorem eq_otherSide (hT : ∀ e, ¬ T.IsBoundaryEdge e) {p q : F × Fin 3} (hne : q ≠ p)
    (h : T.side q.1 q.2 = T.side p.1 p.2) : q = otherSide hT p := by
  rcases T.side_le_two q p (otherSide hT p) h (side_otherSide hT p).symm with e | e | e
  exacts [absurd e hne, absurd e.symm (otherSide_ne hT p), e]

/-- The second side of the second side is the side. -/
theorem otherSide_otherSide (hT : ∀ e, ¬ T.IsBoundaryEdge e) (p : F × Fin 3) :
    otherSide hT (otherSide hT p) = p :=
  (eq_otherSide hT (otherSide_ne hT p).symm (side_otherSide hT p).symm).symm

end IdealTriangulation

namespace FatGraph

variable {S E : Type*} [TopologicalSpace S] {F : Type}

/-- The fat graph dual to an ideal triangulation without boundary edges: a dart leaves a face
through one of its sides; the rotation is clockwise, from the side `k` to the side `k + 2`. -/
def ofTriangulation (T : IdealTriangulation S F E) (hT : ∀ e, ¬ T.IsBoundaryEdge e) : FatGraph where
  Dart := F × Fin 3
  finite_dart := haveI := T.finite_faces; inferInstance
  σ := Equiv.prodCongr (Equiv.refl F) (Equiv.addRight 2)
  τ := T.otherSide hT
  τ_τ := T.otherSide_otherSide hT
  τ_ne := T.otherSide_ne hT
  marked := ∅
  σ_mem_marked := fun _ => Iff.rfl

variable {T : IdealTriangulation S F E} {hT : ∀ e, ¬ T.IsBoundaryEdge e}

/-- The rotation of the dual graph. -/
theorem ofTriangulation_σ (f : F) (k : Fin 3) :
    (ofTriangulation T hT).σ (f, k) = (f, k + 2) :=
  rfl

/-- The darts of one vertex of the dual graph are the sides of one face. -/
theorem ofTriangulation_sameVertex {p q : F × Fin 3} :
    (ofTriangulation T hT).SameVertex p q ↔ p.1 = q.1 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    subst hi
    clear h
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ']
      exact ih.trans rfl
  · rintro h
    obtain ⟨f, k⟩ := p
    obtain ⟨g, l⟩ := q
    obtain rfl : f = g := h
    have h₁ : ∀ k l : Fin 3, l = k ∨ l = k + 2 ∨ l = k + 2 + 2 := by decide
    rcases h₁ k l with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The dual graph has no marked vertices. -/
theorem ofTriangulation_marked : (ofTriangulation T hT).marked = ∅ :=
  rfl

/-- The dual graph is trivalent, so normal. -/
theorem isNormal_ofTriangulation : (ofTriangulation T hT).IsNormal := by
  rintro ⟨f, k⟩ - h
  exact (show ∀ l : Fin 3, l + 2 + 2 ≠ l by decide) k (congrArg Prod.snd h)

end FatGraph

end Surface

end
