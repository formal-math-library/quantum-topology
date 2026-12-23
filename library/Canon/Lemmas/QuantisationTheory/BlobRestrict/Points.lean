/-
Restriction of labelled points to an embedded piece.
-/
import Canon.Lemmas.BlobComplex.CircleGluing
import Canon.Lemmas.BlobComplex.PointModel

/-!
# Restriction of labelled points to a piece

In the system of fields of labelled points in curves, a configuration restricts to a piece of a
curve exactly through the labels it carries there: a cut inside the rest is not asked to avoid the
points, a point on the edge of the piece forbids every restriction.

## Main results

* `QuantisationTheory.BlobRestrict.proj_mem_boundary`: a boundary point that a gluing decomposition
  identifies with no other stays a boundary point.
* `QuantisationTheory.BlobRestrict.restrictsTo_of_forall_eq`: the labels on a piece are a restriction.
* `QuantisationTheory.BlobRestrict.eq_of_restrictsTo`: they are the only one.
* `QuantisationTheory.BlobRestrict.not_restrictsTo_of_edge`: with a point at its edge there is none.
-/

open Set BlobComplex

noncomputable section

namespace QuantisationTheory.BlobRestrict

/-- A boundary point that a gluing decomposition identifies with no other stays a boundary
point. -/
theorem proj_mem_boundary : ∀ {k : ℕ} {X W : Manifold (k + 1)} (h : GluingSequence X W) {x : X},
    x ∈ TopManifold.boundary (k + 1) X → (∀ y, h.proj y = h.proj x → y = x) →
      h.proj x ∈ TopManifold.boundary (k + 1) W
  | _, _, _, .homeo e, x, hx, _ =>
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding x).2 hx
  | _, _, _, .glue g h, x, hx, hu => by
    have hseam : ∀ p, x ≠ (g.fst p).1 ∧ x ≠ (g.snd p).1 := fun p => by
      have he : g.proj (g.fst p).1 = g.proj (g.snd p).1 :=
        (g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩)
      have hne : g.fst p ≠ g.snd p := fun e =>
        disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨p, e.symm⟩
      constructor <;> rintro rfl
      · exact hne (Subtype.ext (hu _ (congrArg h.proj he.symm)).symm)
      · exact hne (Subtype.ext (hu _ (congrArg h.proj he)))
    refine proj_mem_boundary h
      ((g.mem_boundary_proj_iff (fun p => (hseam p).1) fun p => (hseam p).2).2 hx) fun y hy => ?_
    obtain ⟨y, rfl⟩ := g.proj_surjective y
    exact congrArg g.proj (hu y hy)

variable {L : Type} {W Z : Manifold 1}

/-- A configuration restricts to the labels it carries on a piece, provided that none of them lies
on the edge of the piece. -/
theorem restrictsTo_of_forall_eq (w : (PointModel.points L).Field W) (i : C(Z, W))
    (a : (PointModel.points L).Field Z) (ha : ∀ z, a.1 z = w.1 (i z)) :
    FieldOps.RestrictsTo (PointModel.points L).map (PointModel.points L).glue
      (PointModel.points L).sumEquiv w i a := by
  intro R h hi hR
  refine ⟨⟨fun r => w.1 (h.proj (Sum.inr r)), le_rfl, w.2.2.1.preimage hR.injOn,
    fun r hr hb => hr ?_⟩, (PointModel.glueAlong_eq_some h _ _).2 fun p => ?_⟩
  · have hb' : (Sum.inr r : Z.sum R) ∈ TopManifold.boundary 1 (Z.sum R) :=
      (Manifold.inr_mem_boundarySet r).2 hb
    by_cases hu : ∀ y, h.proj y = h.proj (Sum.inr r) → y = Sum.inr r
    · exact PointModel.eq_none_of_boundary w ⟨_, proj_mem_boundary h hb' hu⟩
    · push Not at hu
      obtain ⟨z | r', hy, hne⟩ := hu
      · have hz : z ∈ TopManifold.boundary 1 Z := by
          by_contra hz
          exact hne (h.eq_of_proj_eq
            (fun hz' => hz ((Manifold.inl_mem_boundarySet z).1 hz')) hy)
        show w.1 (h.proj (Sum.inr r)) = none
        rw [← hy, hi, ← ha]
        exact PointModel.eq_none_of_boundary a ⟨z, hz⟩
      · exact absurd (congrArg Sum.inr (hR hy)) hne
  · rcases p with z | r
    · exact (congrArg w.1 (hi z)).trans (ha z).symm
    · rfl

/-- A restriction to a piece with an embedded rest consists of the labels carried there. -/
theorem eq_of_restrictsTo (w : (PointModel.points L).Field W) (i : C(Z, W))
    (a : (PointModel.points L).Field Z) (R : Manifold 1) (h : GluingSequence (Z.sum R) W)
    (hi : ∀ z, h.proj (Sum.inl z) = i z) (hR : Function.Injective fun r => h.proj (Sum.inr r))
    (ha : FieldOps.RestrictsTo (PointModel.points L).map (PointModel.points L).glue
      (PointModel.points L).sumEquiv w i a) (z : Z) : a.1 z = w.1 (i z) := by
  obtain ⟨r, hr⟩ := ha R h hi hR
  exact hi z ▸ ((PointModel.glueAlong_eq_some h _ _).1 hr (Sum.inl z)).symm

/-- A configuration with a point on the edge of a piece restricts to no field on it. -/
theorem not_restrictsTo_of_edge (w : (PointModel.points L).Field W) (i : C(Z, W))
    (R : Manifold 1) (h : GluingSequence (Z.sum R) W) (hi : ∀ z, h.proj (Sum.inl z) = i z)
    (hR : Function.Injective fun r => h.proj (Sum.inr r)) (z : Z.boundary)
    (hz : w.1 (i z.1) ≠ none) (a : (PointModel.points L).Field Z) :
    ¬FieldOps.RestrictsTo (PointModel.points L).map (PointModel.points L).glue
      (PointModel.points L).sumEquiv w i a := fun ha =>
  hz ((eq_of_restrictsTo w i a R h hi hR ha z.1).symm.trans
    (PointModel.eq_none_of_boundary a z))

open ManifoldSanity

/-- Every configuration on the circle restricts to the empty piece: no cut inside the rest is
asked to avoid its points. -/
theorem restrictsTo_isEmpty (w : (PointModel.points L).Field circle) (E : Manifold 1) [IsEmpty E]
    (i : C(E, circle)) :
    FieldOps.RestrictsTo (PointModel.points L).map (PointModel.points L).glue
      (PointModel.points L).sumEquiv w i (PointModel.blank E le_rfl) :=
  restrictsTo_of_forall_eq w i _ isEmptyElim

/-- A configuration with a point at the cut of the circle restricts to no field on the interval
closed up there. -/
theorem not_restrictsTo_closeUp (E : Manifold 1) [IsEmpty E]
    (w : (PointModel.points L).Field circle)
    (hw : w.1 (closeUp.proj (closeUp.fst PUnit.unit).1) ≠ none)
    (a : (PointModel.points L).Field interval) :
    ¬FieldOps.RestrictsTo (PointModel.points L).map (PointModel.points L).glue
      (PointModel.points L).sumEquiv w closeUp.proj a :=
  not_restrictsTo_of_edge w _ E (.glue (closeUp.precomp (Homeomorph.sumEmpty interval E))
    (.homeo (Homeomorph.refl circle))) (fun _ => rfl) (fun r => isEmptyElim r)
    (closeUp.fst PUnit.unit) hw a

end QuantisationTheory.BlobRestrict

end
