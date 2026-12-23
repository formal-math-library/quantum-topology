import Canon.Lemmas.LanglandsSpectral.SL.Ran.Enlargements

/-!
# Finite subsets with marks, and their enlargements

The pairs of a non-empty finite subset and a tuple of marks map to the finite subsets that contain
the marks, by adding the marks to the subset, and this map is a retraction.  Adding the marks is an
enlargement of the subset, trivial where the marks are already in it.

See more: Gaitsgory, *Contractibility of the space of rational maps*, 2.5.

## Main definitions

* `SatakeTheory.subsetsWithMarks P ι`: the finite subsets that contain `ι`-tuples of marks.
* `SatakeTheory.addMarks P ι`: adding the marks.
* `SatakeTheory.enlargeByMarks P ι`: the enlargement by the marks.
-/

universe w v u

open CategoryTheory DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {C : Type w} [Category.{v} C] (P : C ⥤ Type u) (ι : Type u)

/-- The pairs of a finite subset and a tuple of marks. -/
abbrev subsetsAndMarks : C ⥤ Type u :=
  FunctorToTypes.prod (finiteSubsets P) (marks P ι)

/-- The finite subsets that contain a tuple of marks. -/
def subsetsWithMarks : Subfunctor (subsetsAndMarks P ι) where
  obj _ := {p | Set.range p.2 ⊆ p.1.1}
  map f p hp := by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_image_of_mem _ (hp (Set.mem_range_self i))

/-- The enlargements of a finite subset, with a tuple of marks. -/
abbrev enlargementsAndMarks : C ⥤ Type u :=
  FunctorToTypes.prod (subsetEnlargements P).toFunctor (marks P ι)

variable [Finite ι]

variable {P ι} in
/-- The finite subset with the marks added. -/
def unionWithMarks {S : C} (p : (subsetsAndMarks P ι).obj S) : (finiteSubsets P).obj S :=
  ⟨p.1.1 ∪ Set.range p.2, p.1.2.1.union (Set.finite_range _), p.1.2.2.mono Set.subset_union_left⟩

variable {P ι} in
/-- Adding the marks commutes with change of the ring. -/
theorem unionWithMarks_map {S S' : C} (f : S ⟶ S') (p : (subsetsAndMarks P ι).obj S) :
    unionWithMarks ((subsetsAndMarks P ι).map f p) =
      (finiteSubsets P).map f (unionWithMarks p) := by
  refine Subtype.ext ?_
  change P.map f '' p.1.1 ∪ Set.range (⇑(P.map f) ∘ p.2) = P.map f '' (p.1.1 ∪ Set.range p.2)
  rw [Set.image_union]
  exact congrArg _ (Set.range_comp _ _)

/-- Adding the marks to a finite subset. -/
def addMarks : subsetsAndMarks P ι ⟶ (subsetsWithMarks P ι).toFunctor where
  app S := ↾fun p => ⟨(unionWithMarks p, p.2), Set.subset_union_right⟩
  naturality S S' f := by
    ext p
    exact Subtype.ext (Prod.ext (unionWithMarks_map f p) rfl)

/-- The enlargement of a finite subset by the marks. -/
def enlargeByMarks : subsetsAndMarks P ι ⟶ enlargementsAndMarks P ι where
  app S := ↾fun p => (⟨(p.1, unionWithMarks p), Set.subset_union_left⟩, p.2)
  naturality S S' f := by
    ext p
    · exact Subtype.ext (Prod.ext rfl (unionWithMarks_map f p))
    · rfl

/-- Marks that are in the subset add nothing. -/
theorem ι_addMarks : (subsetsWithMarks P ι).ι ≫ addMarks P ι = 𝟙 _ := by
  ext S p
  exact Subtype.ext (Prod.ext (Subtype.ext (Set.union_eq_self_of_subset_right p.2)) rfl)

end SatakeTheory

end
