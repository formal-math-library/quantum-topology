import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.ForgetPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Tuples

/-!
# Maps of labels of tuples

A map of finite sets gives a map of the families of the sets of entries of tuples.

## Main definitions

* `SatakeTheory.CoarseFunctor.SubsetFamily.relabel`: one tuple.
* `SatakeTheory.CoarseFunctor.SubsetFamily.relabelPair`: two tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor.SubsetFamily

open FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Maps that keep the subsets are maps over all finite subsets. -/
theorem comp_toSubsets {A B : SubsetFamily X} {f : A ⟶ B} (hf : f.index ≫ B.subset = A.subset) :
    f ≫ toSubsets B = toSubsets A := by
  refine SubsetFamily.Hom.ext ?_
  ext R n
  have h : B.subset.app R (f.index.app R n) = A.subset.app R n :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf R) n
  exact Subtype.ext h

variable {I J Q : Type u} [Finite I] [Nonempty I] [Finite J] [Nonempty J] [Finite Q] [Nonempty Q]

/-- The entries for the images of labels. -/
def relabel (φ : J → I) : SubsetFamily.tuples X I ⟶ .tuples X J where
  index := { app _ := ↾fun y => y ∘ φ }
  subset_le _ _ := by
    rintro _ ⟨j, rfl⟩
    exact ⟨φ j, rfl⟩

theorem relabel_comp_toSubsets {φ : J → I} (hφ : Function.Surjective φ) :
    relabel (X := X) φ ≫ toSubsets _ = toSubsets _ := by
  refine comp_toSubsets ?_
  ext R n
  exact Subtype.ext (hφ.range_comp n)

/-- Other labels for both of two tuples. -/
def relabelPair (t : J → J) (s : Q → Q) :
    union (.tuples X J) (.tuples X Q) ⟶ union (.tuples X J) (.tuples X Q) :=
  union.lift (union.fst ≫ relabel t) (union.snd ≫ relabel s)

theorem relabelPair_comp_toSubsets {t : J → J} {s : Q → Q} (ht : Function.Surjective t)
    (hs : Function.Surjective s) : relabelPair (X := X) t s ≫ toSubsets _ = toSubsets _ := by
  refine comp_toSubsets ?_
  ext R n
  exact Subtype.ext (congrArg₂ (· ∪ ·) (ht.range_comp n.1) (hs.range_comp n.2))

end SatakeTheory.CoarseFunctor.SubsetFamily

end
