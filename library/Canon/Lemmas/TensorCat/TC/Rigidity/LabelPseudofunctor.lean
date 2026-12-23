/-
The labels of the 1-morphisms out of the unit object form a pseudofunctor.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.TwoReading
import Canon.Lemmas.TensorCat.TC.Coherence
import Canon.Lemmas.TensorCat.TC.Rigidity.ArrowTest

/-!
# The labels of 1-morphisms out of the unit object form a pseudofunctor

A presentation `P` of a functor `A` as the 3-category of finite tensor categories labels the
1-morphisms from `P.obj D` to `P.obj C` by bimodule categories, the 2-morphisms by bimodule functors
and the 3-morphisms by transformations, and says that composition is composition of functors and
transformations, up to natural isomorphisms about whose coherence it says nothing.

If `D` is `Vect`, the isomorphisms can be chosen coherently: the labels form a pseudofunctor from
the bicategory of bimodule categories to the homotopy bicategory of the space of 1-morphisms.  This
is because an arrow module detects bimodule transformations.

* `TensorCat.LabelTransport.labelComparison`: the labels, with the given isomorphisms.
* `TensorCat.LabelTransport.labelPseudofunctor`: the pseudofunctor; it is an equivalence on the
  categories of 1-morphisms.
-/

open CategoryTheory TensorCat HigherCat
open FurtherTheory.FusionLoops FurtherTheory.FusionLoops.FusionFieldTheory
open FurtherTheory.FusionLoops.FusionFieldTheory.Dualizable
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace TensorCat.LabelTransport

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}

/-- Composition of bimodule functors is composition of their 1-morphisms. -/
def labelComp {M N Q : FinBimodCat k C D} (f : M ⟶ N) (g : N ⟶ Q) :
    (twoLabelFunctor P M N).obj f ≫ (twoLabelFunctor P N Q).obj g ≅
      (twoLabelFunctor P M Q).obj (f ≫ g) :=
  (exists_twoCompIso P M N Q).choose f g

/-- The comparison of composites of labels is natural. -/
theorem labelComp_naturality {M N Q : FinBimodCat k C D} {f f' : M ⟶ N} {g g' : N ⟶ Q}
    (φ : f ⟶ f') (ψ : g ⟶ g') :
    (twoLabelFunctor P M N).map φ ▷ (twoLabelFunctor P N Q).obj g ≫
        (twoLabelFunctor P M N).obj f' ◁ (twoLabelFunctor P N Q).map ψ ≫
          (labelComp P f' g').hom =
      (labelComp P f g).hom ≫ (twoLabelFunctor P M Q).map (φ ▷ g ≫ f' ◁ ψ) := by
  have h := (exists_twoCompIso P M N Q).choose_spec φ ψ
  rw [horHom_eq] at h
  exact (Category.assoc _ _ _).symm.trans h

/-- The labels of 1-morphisms compare the bicategory of bimodule categories with the homotopy
bicategory of the space of 1-morphisms. -/
def labelComparison (t : FinBimodCat k C D) : HomComparison t (twoPt P) where
  functor M N := twoLabelFunctor P M N
  isEquivalence _ _ := inferInstance
  comp n f := labelComp P n f
  comp_naturality_left {a b n n'} φ f := by
    have h := labelComp_naturality P φ (𝟙 f)
    rw [CategoryTheory.Functor.map_id, Bicategory.whiskerLeft_id, Category.id_comp,
      Bicategory.whiskerLeft_id, Category.comp_id] at h
    exact h
  comp_naturality_right {a b} n {f f'} η := by
    have h := labelComp_naturality P (𝟙 n) η
    rw [CategoryTheory.Functor.map_id, Bicategory.id_whiskerRight, Category.id_comp,
      Bicategory.id_whiskerRight, Category.id_comp] at h
    exact h

/-- The labels of the 1-morphisms from `Vect` to a finite tensor category form a pseudofunctor. -/
def labelPseudofunctor (P : TCPresentation k A) (C : FinTensorCat.{w, w, w + 1} k) :
    FinBimodCat k (FinTensorCat.vect k) C ⥤ᵖ
      MarkedBicat (isMarked_cells (isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) C)) :=
  have := C.isFiniteAbelian
  (labelComparison P _).pseudofunctor
    (detectsCells_bimodule (LabelComparison.exists_isSeparator k C.carrier).choose_spec)

instance (C : FinTensorCat.{w, w, w + 1} k) (M N : FinBimodCat k (FinTensorCat.vect k) C) :
    ((labelPseudofunctor P C).mapFunctor M N).IsEquivalence :=
  inferInstanceAs (twoLabelFunctor P M N).IsEquivalence

end TensorCat.LabelTransport
