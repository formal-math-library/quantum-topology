import Canon.Lemmas.MainEquivalence.DegreeParts.SpreadsMap
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleLabels

/-!
# Finite subsets of points with marks

The finite subsets of points with marks in them are a family of finite subsets.  The part of `W_Ran`
over it maps to the one over the tuples of marks.  Maps of targets keep this, and they are over any
family base changes of those over the Ran space.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.SubsetFamily.markedSubsets X ι`: finite subsets with marks that `ι`
  labels.
* `MainEquivalence.restrictToMarks`: restriction to the marks.
* `MainEquivalence.isPullback_spreadOverMap`: base change over a family.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral FurtherNotions SatakeTheory SatakeTheory.CoarseFunctor

noncomputable section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι κ μ : Type u}

namespace SatakeTheory.CoarseFunctor.SubsetFamily

variable (X ι) in
/-- The finite subsets of points with marks in them. -/
def markedSubsets : SubsetFamily X :=
  ⟨(subsetsWithMarks (Prestack.algebraPoints X) ι).toFunctor,
    (subsetsWithMarks (Prestack.algebraPoints X) ι).ι ≫ FunctorToTypes.prod.fst⟩

/-- The choice of marks among given ones. -/
def relabelMarked (f : ι → κ) : markedSubsets X κ ⟶ markedSubsets X ι where
  index := { app _ := ↾fun p =>
    ⟨(p.1.1, p.1.2 ∘ f), (Set.range_comp_subset_range f p.1.2).trans p.2⟩ }
  subset_le _ _ := subset_rfl

variable [Finite ι] [Nonempty ι]

/-- The marks alone. -/
def onlyMarks : markedSubsets X ι ⟶ .tuples X ι where
  index := (subsetsWithMarks (Prestack.algebraPoints X) ι).ι ≫ FunctorToTypes.prod.snd
  subset_le _ n := n.2

variable [Finite κ] [Nonempty κ]

omit [Finite ι] [Nonempty ι] in
/-- The set of entries of a tuple, with some of them as marks. -/
def chosenMarks (f : ι → κ) : .tuples X κ ⟶ markedSubsets X ι where
  index := marksRange X f
  subset_le _ _ := subset_rfl

theorem relabelMarked_onlyMarks (f : ι → κ) :
    relabelMarked (X := X) f ≫ onlyMarks = onlyMarks ≫ relabel f :=
  rfl

theorem chosenMarks_onlyMarks (f : ι → κ) : chosenMarks (X := X) f ≫ onlyMarks = relabel f :=
  rfl

end SatakeTheory.CoarseFunctor.SubsetFamily

namespace MainEquivalence

open SatakeTheory.CoarseFunctor.SubsetFamily

variable (X) in
/-- Families with the same subsets have the same points of `W_Ran`. -/
theorem spreads_map_toRan (W : Prestack k) {A B : SubsetFamily X} (φ : A ⟶ B)
    (h : φ.index ≫ B.subset = A.subset) :
    (spreads X W).map φ ≫ spreadOver.toRan X W _ = spreadOver.toRan X W _ := by
  have e : (functorDeRham k).map φ.index ≫ familyMap X B.subset = familyMap X A.subset :=
    ((functorDeRham k).map_comp φ.index B.subset).symm.trans (congrArg (functorDeRham k).map h)
  suffices hm : (spreads X W).map φ = spreadOver.map W ((functorDeRham k).map φ.index) e by
    rw [hm]
    exact spreadOver.map_toRan W _ e
  refine spreadOver.hom_ext_of_isRestriction W
    (spreadOver.isRestriction_shrink W φ.index φ.subset_le (𝟙 _)) ?_
      ((spreadOver.shrink_toBase W φ.index φ.subset_le).trans (spreadOver.map_toBase W _ e).symm)
  exact Eq.mpr (congrArg₂ IsRestriction (Category.id_comp _) (congrArg Prestack.Hom.points
    (spreadOver.map_toRan W _ e))) (IsRestriction.refl _)

variable (X) (W : Prestack k) {W' : Prestack k} (g : W ⟶ W') (f : ι → κ)

/-- Restriction to the marks. -/
def restrictToMarks (ι : Type u) [Finite ι] [Nonempty ι] :
    (spreads X W).obj (markedSubsets X ι) ⟶ spreadPrestack X W ι :=
  (spreads X W).map onlyMarks ≫ (tuplesSpreadIso X W ι).hom

variable [Finite ι] [Nonempty ι]

variable {W} in
/-- Restriction to the marks commutes with maps of targets. -/
theorem restrictToMarks_spreadMap : restrictToMarks X W ι ≫ spreadMap X g ι =
    spreadOverMap X g (markedSubsets X ι) ≫ restrictToMarks X W' ι := by
  rw [restrictToMarks, Category.assoc, ← spreadOverMap_tuplesSpreadIso, restrictToMarks,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) ((spreadsMap X g).naturality _)

variable [Finite κ] [Nonempty κ]

/-- Restriction to chosen marks. -/
theorem map_relabelMarked_restrictToMarks :
    (spreads X W).map (relabelMarked f) ≫ restrictToMarks X W ι =
      restrictToMarks X W κ ≫ spreadDiagonal X W f := by
  rw [restrictToMarks, restrictToMarks, Category.assoc, ← map_relabel_comp_tuplesSpreadIso,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  rfl

omit [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ] in
variable {W} in
/-- **Over a family of finite subsets** maps of targets are base changes of those over the Ran
space. -/
theorem isPullback_spreadOverMap (A : SubsetFamily X) :
    IsPullback (spreadOverMap X g A).hom.left (spreadOver.toRan X W _).hom.left
      (spreadOver.toRan X W' _).hom.left (ranSpreadMap X g).hom.left := by
  have h := spreadOver.isPullback X W (familyMap X A.subset)
  have e₁ : (ranSpreadMap X g).hom.left ≫ (ranSpreadProj X W').hom.left =
    (ranSpreadProj X W).hom.left := congrArg Prestack.Hom.points (ranSpreadMap_proj X g)
  have e₂ : (spreadOverMap X g A).hom.left ≫ (spreadOver.toBase X W' _).hom.left =
    (spreadOver.toBase X W _).hom.left := congrArg Prestack.Hom.points (spreadOverMap_toBase X g A)
  refine (IsPullback.of_bot (h₁₁ := (spreadOver.toRan X W _).hom.left)
    (v₁₁ := (spreadOverMap X g A).hom.left) (v₁₂ := (ranSpreadMap X g).hom.left) ?_
      (congrArg Prestack.Hom.points (spreadOverMap_toRan X g A)).symm
        (spreadOver.isPullback X W' (familyMap X A.subset))).flip
  exact (congrArg₂ (fun a b => IsPullback _ a b _) e₂ e₁).mpr h

end MainEquivalence

end
