import Canon.Lemmas.SatakeTheory.Tori.Scalars.LocalSystemFormula
import Canon.Lemmas.SatakeTheory.Tori.Scalars.OutputReading

/-!
# Spectral points with the tuple of a colour

A point of the spectral spaces of the factorisation operad is one of the spectral spaces of Hecke
actions, over any operation with the same colour as output.  Moved to one operation all these points
are the same.

## Main definitions and results

* `SatakeTheory.HasTuple`: a tuple of Hecke actions has the points of one of the factorisation operad.
* `SatakeTheory.eq_of_hasTuple`: spectral points of one point of the factorisation operad agree when
  they are moved to one operation.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad SSet
open LanglandsTheory.SpectralFibration (tupleChains tupleChains_π)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A tuple of Hecke actions has the points of one of the factorisation operad, in their order. -/
structure HasTuple (e : (heckeTupleFunctor X).Elements) (e' : (operationTupleFunctor X).Elements) :
    Prop where
  algebra : e.1.2 = e'.1.2
  labels : (outputSlot e.1.1).labels = (FactorisationOperation.colour e'.1.1).size + 1
  point : ∀ i i', i.val = i'.val → HEq (e.2.down.1 i) (e'.2.down.1 i')

namespace HasTuple

/-- Such a tuple over a given operation is unique. -/
theorem unique {e₁ e₂ : (heckeTupleFunctor X).Elements} {e' : (operationTupleFunctor X).Elements}
    (h₁ : HasTuple e₁ e') (h₂ : HasTuple e₂ e') (h : e₁.1.1 = e₂.1.1) : e₁ = e₂ := by
  obtain ⟨⟨ρ₁, R₁⟩, ⟨x₁⟩⟩ := e₁
  obtain ⟨⟨ρ₂, R₂⟩, ⟨x₂⟩⟩ := e₂
  obtain rfl : ρ₁ = ρ₂ := h
  obtain rfl : R₁ = R₂ := h₁.algebra.trans h₂.algebra.symm
  refine tuple_element_ext rfl fun i i' hi => ?_
  exact eq_of_heq ((h₁.point i (Fin.cast h₁.labels i) rfl).trans
    (h₂.point i' (Fin.cast h₁.labels i) hi.symm).symm)

/-- The tuple over an operation whose output is a colour. -/
theorem of_colour (p : ColourOperationWithAlgebra k)
    (x : HeckeTuple X ((colourToHecke (k := k)).obj p)) :
    HasTuple ⟨(colourToHecke (k := k)).obj p, ⟨x⟩⟩
      ⟨(colourToFactorisation (k := k)).obj p, ⟨colourTupleEquiv X p x⟩⟩ where
  algebra := rfl
  labels := congrArg Slot.labels p.1.outputSlot_whole'
  point _ _ hi := heq_of_eq (congrArg x.1 (Fin.ext hi))

end HasTuple

variable {W : Prestack k} {K : SSet.{u + 1}}

/-- The tuples over operations whose output is a colour. -/
theorem hasTuple_colourTuples (τ : K ⟶ (colourTuples X).left) (v : K _⦋0⦌) :
    HasTuple (nerveEquiv ((τ ≫ colourTuples.toHecke X ≫ tupleChains X).app _ v))
      (nerveEquiv ((τ ≫ colourTuples.toOperationTuples X ≫
        LanglandsSpectral.tupleChains X).app _ v)) := by
  have h : colourTuples.toHecke X ≫ tupleChains X = pullback.snd _ _ ≫ nerveMap
    (Functor.Elements.precomp colourToHecke (heckeTupleFunctor X)) := pullback.lift_snd _ _ _
  have h' : colourTuples.toOperationTuples X ≫ LanglandsSpectral.tupleChains X =
    pullback.snd _ _ ≫ nerveMap (NatTrans.mapElements (colourTupleIso X).hom ⋙
      Functor.Elements.precomp colourToFactorisation (operationTupleFunctor X)) :=
    pullback.lift_snd _ _ _
  rw [h, h']
  exact .of_colour (nerveEquiv ((τ ≫ pullback.snd _ _).app _ v)).1
    (nerveEquiv ((τ ≫ pullback.snd _ _).app _ v)).2.down

/-- The tuples of the spectral points of Hecke actions that points of the factorisation operad
give. -/
theorem hasTuple_representationPoints (z : K ⟶ pullback (nerveMap (KeptOperation.toKept
      HeckeActionOperad.algebraEmbedding.{u + 1})) (representationPoints.toOperation X W))
    (v : K _⦋0⦌) :
    HasTuple (nerveEquiv ((((z ≫ representationPointsToLocalSystemPoints X W) ≫
        (localSystemPoints X W).hom) ≫ tupleChains X).app _ v))
      (nerveEquiv ((((z ≫ pullback.snd _ _) ≫ (representationPoints X W).hom) ≫
        LanglandsSpectral.tupleChains X).app _ v)) := by
  have h : ((z ≫ representationPointsToLocalSystemPoints X W) ≫ (localSystemPoints X W).hom) ≫
      tupleChains X = (z ≫ keptPointTuple X W) ≫ colourTuples.toHecke X ≫ tupleChains X := by
    rw [Category.assoc z, representationPointsToLocalSystemPoints_hom]
    simp only [Category.assoc]
  have h' : ((z ≫ pullback.snd _ _) ≫ (representationPoints X W).hom) ≫
      LanglandsSpectral.tupleChains X = (z ≫ keptPointTuple X W) ≫
        colourTuples.toOperationTuples X ≫ LanglandsSpectral.tupleChains X := by
    rw [Category.assoc z, ← keptPointTuple_toOperationTuples]
    simp only [Category.assoc]
  rw [h, h']
  exact hasTuple_colourTuples _ v

variable (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {C : Type (u + 1)} [Category.{0} C]
  {part whole : C ⥤ HeckeOperation.{u}} (r : OutputReading part whole)

/-- Reading all labels in their order keeps the points. -/
theorem HasTuple.read {c : C} {R : CommAlgCat.{u} k} {e' : (operationTupleFunctor X).Elements}
    {x : HeckeTuple X ((operationOver k part).obj (c, R))}
    (h : HasTuple ⟨(operationOver k part).obj (c, R), ⟨x⟩⟩ e')
    (hl : (outputSlot (whole.obj c)).labels = (outputSlot (part.obj c)).labels)
    (hr : ∀ i, r.label c i = some (Fin.cast hl i)) :
    HasTuple ⟨(operationOver k whole).obj (c, R), ⟨r.tuple x₀ (c, R) x⟩⟩ e' where
  algebra := h.algebra
  labels := hl.trans h.labels
  point i i' hi := (heq_of_eq (r.point_eq (hr i))).trans (h.point (Fin.cast hl i) i' hi)

/-- **Spectral points of one point of the factorisation operad agree when they are moved to one
operation.** -/
theorem eq_of_hasTuple {z z' : K ⟶ pullback (nerveMap (KeptOperation.toKept
      HeckeActionOperad.algebraEmbedding.{u + 1})) (representationPoints.toOperation X W)}
    (h : z ≫ pullback.snd _ _ = z' ≫ pullback.snd _ _) {v v' : K ⟶ (localSystemPoints X W).left}
    (hv : IsMove (z ≫ representationPointsToLocalSystemPoints X W) v)
    (hv' : IsMove (z' ≫ representationPointsToLocalSystemPoints X W) v')
    (ho : v ≫ localSystemPoints.toOperation X W = v' ≫ localSystemPoints.toOperation X W)
    (ha : v ≫ localSystemPoints.toAlgebras X W = v' ≫ localSystemPoints.toAlgebras X W)
    (ht : ∀ t : K _⦋0⦌, HasTuple
      (nerveEquiv (((v ≫ (localSystemPoints X W).hom) ≫ tupleChains X).app _ t))
      (nerveEquiv ((((z ≫ pullback.snd _ _) ≫ (representationPoints X W).hom) ≫
        LanglandsSpectral.tupleChains X).app _ t)))
    (ht' : ∀ t : K _⦋0⦌, HasTuple
      (nerveEquiv (((v' ≫ (localSystemPoints X W).hom) ≫ tupleChains X).app _ t))
      (nerveEquiv ((((z' ≫ pullback.snd _ _) ≫ (representationPoints X W).hom) ≫
        LanglandsSpectral.tupleChains X).app _ t))) : v = v' := by
  have hb : (v ≫ (localSystemPoints X W).hom) ≫ (heckeTuples X).hom =
      (v' ≫ (localSystemPoints X W).hom) ≫ (heckeTuples X).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simpa only [localSystemPoints.toOperation, Category.assoc] using ho
    · simpa only [localSystemPoints.toAlgebras, Category.assoc] using ha
  refine eq_of_isMove_representationPoints h hv hv' (tuples_hom_ext hb fun t => ?_)
  refine (ht t).unique (h ▸ ht' t) ?_
  have e (q : K ⟶ (heckeTuples X).left) : (nerveEquiv ((q ≫ tupleChains X).app _ t)).1 =
      nerveEquiv (((q ≫ (heckeTuples X).hom) ≫ reducedHeckeChains).app _ t) := by
    rw [Category.assoc, ← tupleChains_π, ← Category.assoc]
    rfl
  rw [e, e, hb]

end SatakeTheory
