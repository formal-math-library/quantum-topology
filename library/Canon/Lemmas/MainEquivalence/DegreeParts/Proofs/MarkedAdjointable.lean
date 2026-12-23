import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Isomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AdjointableFamilies
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedCouniversal
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadTuples

/-!
# The Ran space with marked points is adjointable over the Ran space

For a proper curve, pullback along the map that forgets the marks of a finite subset has universal
left adjoints: the tuples reach all finite subsets with marks, over the Ran space they are
adjointable, and they are so over the finite subsets with marks, as graphs of their marks.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main results

* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_marksRange`
* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_subset`
* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_toSpread`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral SSet
  Opposite LanglandsStatement
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable algebraPoints)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  {ι κ : Type u} [Finite ι] [Finite κ] [Nonempty κ]

/-- Choosing entries of tuples of points by a surjection of labels is universally left
adjointable. -/
theorem isUniversallyLeftAdjointable_marks (φ : ι → κ) (hφ : Function.Surjective φ) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map ({ app _ := ↾fun x => x ∘ φ } :
      marks (algebraPoints X) κ ⟶ marks (algebraPoints X) ι)) := by
  have : Nonempty ι := ⟨(hφ (Classical.arbitrary κ)).choose⟩
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine (isUniversallyLeftAdjointable_tuplesDiagonal X
    (AsSmall.up.map (⟨φ, hφ⟩ : (⟨ι⟩ : FiniteSurjections.{u}) ⟶ ⟨κ⟩))).of_square
      (Prestack.isPointwiseEquivalence_of_isIso (tuplesMarks X κ).inv)
      (Prestack.isPointwiseEquivalence_of_isIso (tuplesMarks X ι).inv) ?_
  exact (Iso.inv_comp_eq _).2 (((Iso.comp_inv_eq _).2
    (tuplesDiagonal_tuplesMarks X φ).symm).symm.trans (Category.assoc _ _ _))

/-- The graph of a choice of marks is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_marksGraph (f : ι → κ) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map (FunctorToTypes.prod.lift (𝟙 _)
      { app _ := ↾fun x => x ∘ f } : marks (algebraPoints X) κ ⟶
        FunctorToTypes.prod (marks (algebraPoints X) κ) (marks (algebraPoints X) ι))) := by
  let δ : marks (algebraPoints X) κ ⟶ marks (algebraPoints X) (κ ⊕ ι) :=
    { app _ := ↾fun x => x ∘ Sum.elim id f }
  have e : (FunctorToTypes.prod.lift (𝟙 _) { app _ := ↾fun x => x ∘ f } :
      marks (algebraPoints X) κ ⟶
        FunctorToTypes.prod (marks (algebraPoints X) κ) (marks (algebraPoints X) ι)) =
      δ ≫ (SubsetFamily.marksSum (algebraPoints X) κ ι).inv := by
    ext R x <;> rfl
  rw [e]
  exact isUniversallyLeftAdjointable_functorDeRham_comp (isUniversallyLeftAdjointable_marks X
    (Sum.elim id f : κ ⊕ ι → κ) fun i => ⟨Sum.inl i, rfl⟩)
      (isUniversallyLeftAdjointable_functorDeRham_of_isIso
        (SubsetFamily.marksSum (algebraPoints X) κ ι).inv)

/-- **Tuples are universally left adjointable over the finite subsets with marks.** -/
theorem isUniversallyLeftAdjointable_marksRange (f : ι → κ) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map (marksRange X f)) := by
  refine isUniversallyLeftAdjointable_functorDeRham_of_isPullback (a := 𝟙 _)
    (g := (subsetsWithMarks (algebraPoints X) ι).ι)
    (isUniversallyLeftAdjointable_functorDeRham_comp
      (isUniversallyLeftAdjointable_marksGraph X f)
      (isUniversallyLeftAdjointable_functorDeRham_prodLeft
        (isUniversallyLeftAdjointable_rangeMarks X κ) _))
    (IsPullback.of_forall_isPullback_app fun _ => (Types.isPullback_iff _ _ _ _).2
      ⟨rfl, fun _ _ h => h.1, fun p _ h => ⟨p, rfl, Subtype.ext h⟩⟩)

omit [CharZero k] [IsProper X.hom] [Finite ι] in
/-- Finite subsets with marks are sets of entries of tuples, with entries as marks. -/
theorem exists_marksRange (R : CommAlgCat.{u} k)
    (S : (subsetsWithMarks (algebraPoints X) ι).toFunctor.obj R) :
    ∃ (n : ULift.{u} ℕ) (f : ι → ULift.{u} (Fin (n.down + 1)))
      (y : (marks (algebraPoints X) (ULift.{u} (Fin (n.down + 1)))).obj R),
      (marksRange X f).app R y = S := by
  obtain ⟨n, y, hy⟩ := SubsetFamily.exists_tuples_subset X R S.1.1
  have h (i : ι) : S.1.2 i ∈ Set.range y := by
    have := S.2 (Set.mem_range_self i)
    rwa [← hy] at this
  choose f hf using h
  exact ⟨n, f, y, Subtype.ext (Prod.ext hy (funext hf))⟩

variable (ι) in
/-- **The finite subsets with marks are universally left adjointable over the Ran space.** -/
theorem isUniversallyLeftAdjointable_subset :
    IsUniversallyLeftAdjointable (markedRan.subset X ι) := by
  refine isUniversallyLeftAdjointable_of_pieces
    (fun a : Σ n : ULift.{u} ℕ, ι → ULift.{u} (Fin (n.down + 1)) => marksRange X a.2) _
    (fun a => isUniversallyLeftAdjointable_marksRange X a.2) (fun a => ?_) fun R _ S => ?_
  · have e : (functorDeRham k).map (marksRange X a.2) ≫ markedRan.subset X ι =
        (functorDeRham k).map (rangeMarks X (ULift.{u} (Fin (a.1.down + 1)))) :=
      ((functorDeRham k).map_comp (marksRange X a.2) _).symm
    rw [e]
    exact isUniversallyLeftAdjointable_rangeMarks X _
  · obtain ⟨n, f, y, h⟩ := exists_marksRange X R S
    exact ⟨⟨n, f⟩, y, h⟩

variable (ι) in
/-- **Forgetting marks is universally left adjointable** on the prestack of maps out of
neighbourhoods of finite subsets. -/
theorem isUniversallyLeftAdjointable_toSpread (W : Prestack k) :
    IsUniversallyLeftAdjointable (markedSpread.toSpread X W ι) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (isUniversallyLeftAdjointable_subset X ι).of_isPullback
    (leftFibrations_markedRan_subset X ι) (markedSpread.isPullback X W ι).flip

variable (ι) in
/-- **Forgetting marks is universally left adjointable** on products with the Ran space. -/
theorem isUniversallyLeftAdjointable_prodMap_subset (S : Prestack k) :
    IsUniversallyLeftAdjointable (Prestack.prod.map (𝟙 S) (markedRan.subset X ι)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (isUniversallyLeftAdjointable_subset X ι).of_isPullback
    (leftFibrations_markedRan_subset X ι)
    (Tori.isPullback_prodMap_id S (markedRan.subset X ι)).flip

end SatakeTheory.MainEquivalence

end
