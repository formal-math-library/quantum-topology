import Canon.Lemmas.SatakeTheory.Existence.AgreementLocus

/-!
# Where maps to a separated scheme have different values

Finitely many maps to a separated scheme have pairwise different values on an open part of their
source.  Its points are the points whose images have disjoint graphs.

## Main definitions and results

* `SatakeTheory.apartPart`: the open part.
* `SatakeTheory.exists_comp_apartPartι`, `SatakeTheory.liesOffGraphs_apartPart`: its points.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands

namespace SatakeTheory

variable {S : Scheme.{u}} {X Z : Over S} {ι : Type*} (x : ι → (Z ⟶ X))

/-- The points at which two maps to a scheme have different values. -/
def apartSet (i j : ι) : Set Z.left :=
  pullback.lift (x i).left (x j).left ((Over.w (x i)).trans (Over.w (x j)).symm) ⁻¹'
    (Set.range (pullback.diagonal X.hom))ᶜ

variable [IsSeparated X.hom] [Finite ι]

/-- The points at which maps to a separated scheme have different values. -/
def apartOpen : Z.left.Opens where
  carrier := ⋂ (i) (j) (_ : i ≠ j), apartSet x i j
  is_open' := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ =>
      (pullback.diagonal X.hom).isClosedEmbedding.isClosed_range.isOpen_compl.preimage
        (pullback.lift (x i).left (x j).left _).continuous

/-- **A point has disjoint values** exactly when it lies there. -/
theorem range_subset_apartOpen_iff {T : Over S} (w : T ⟶ Z) :
    Set.range w.left ⊆ apartOpen x ↔ ∀ i j, i ≠ j →
      LiesOffGraphs (fun _ : PUnit.{1} => (w ≫ x i).left) (𝟙 _) (w ≫ x j).left := by
  have key (i j : ι) : Set.range w.left ⊆ apartSet x i j ↔
      LiesOffGraphs (fun _ : PUnit.{1} => (w ≫ x i).left) (𝟙 _) (w ≫ x j).left := by
    rw [liesOffGraphs_iff_range_subset X.hom
      ((Over.w (w ≫ x i)).trans (Over.w (w ≫ x j)).symm)]
    have e : pullback.lift (w ≫ x i).left (w ≫ x j).left
        ((Over.w (w ≫ x i)).trans (Over.w (w ≫ x j)).symm) = w.left ≫ pullback.lift (x i).left
          (x j).left ((Over.w (x i)).trans (Over.w (x j)).symm) :=
      pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (w.left ≫ ·) (pullback.lift_fst _ _ _))).symm)
        ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (w.left ≫ ·) (pullback.lift_snd _ _ _))).symm)
    rw [e]
    simp only [Set.range_subset_iff]
    rfl
  simp only [← key]
  exact ⟨fun h i j hij => h.trans (Set.iInter_subset_of_subset i (Set.iInter_subset_of_subset j
    (Set.iInter_subset _ hij))), fun h => Set.subset_iInter fun i => Set.subset_iInter fun j =>
      Set.subset_iInter fun hij => h i j hij⟩

/-- The part of the source where maps have different values. -/
@[reducible] def apartPart : Over S := Over.mk ((apartOpen x).ι ≫ Z.hom)

/-- Its inclusion. -/
@[reducible] def apartPartι : apartPart x ⟶ Z := Over.homMk (apartOpen x).ι

/-- Points with disjoint values are points of the part. -/
theorem exists_comp_apartPartι {T : Over S} (w : T ⟶ Z)
    (h : ∀ i j, i ≠ j →
      LiesOffGraphs (fun _ : PUnit.{1} => (w ≫ x i).left) (𝟙 _) (w ≫ x j).left) :
    ∃ w' : T ⟶ apartPart x, w' ≫ apartPartι x = w := by
  have hr : Set.range w.left ⊆ Set.range (apartOpen x).ι := by
    rw [Scheme.Opens.range_ι]
    exact (range_subset_apartOpen_iff x w).2 h
  have e := IsOpenImmersion.lift_fac (apartOpen x).ι w.left hr
  exact ⟨Over.homMk (IsOpenImmersion.lift _ w.left hr) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Z.hom) e).trans (Over.w w))), Over.OverMorphism.ext e⟩

/-- Its points have disjoint values. -/
theorem liesOffGraphs_apartPart {T : Over S} (w : T ⟶ apartPart x) {i j : ι} (h : i ≠ j) :
    LiesOffGraphs (fun _ : PUnit.{1} => (w ≫ apartPartι x ≫ x i).left) (𝟙 _)
      (w ≫ apartPartι x ≫ x j).left := by
  have := (range_subset_apartOpen_iff x (w ≫ apartPartι x)).1 (by
    rintro _ ⟨t, rfl⟩
    exact (w.left t).2) i j h
  rwa [Category.assoc, Category.assoc] at this

end SatakeTheory

end
