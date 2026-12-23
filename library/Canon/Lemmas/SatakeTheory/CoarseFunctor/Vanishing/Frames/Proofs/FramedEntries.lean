import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.PointColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.EntryMarks
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.RelabelledTuples

/-!
# Entries of framed tuples

Let `x` be a point of a curve.  A framed bundle near `x` and the entries of a tuple has a value at
every entry.  This file compares the values and the tuples of a relabelled framed tuple, and views
tuples as powers of a family of tuples with one entry.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.map_relabel_entryValue`,
  `SatakeTheory.CoarseFunctor.FramedFamily.map_relabel_spreadProj`: relabelled framed tuples.
* `SatakeTheory.CoarseFunctor.FramedFamily.bijective_comp_relabel_const`,
  `SatakeTheory.CoarseFunctor.FramedFamily.prod_map_relabel_const`: tuples as powers.
* `SatakeTheory.CoarseFunctor.FramedFamily.pointSubset`: the point as a finite subset.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry LanglandsSpectral
  LanglandsStatement SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (Prestack.algebraPoints X).sections) {I J : Type u} [Finite I] [Nonempty I] [Finite J]
  [Nonempty J]

section Values

variable {W E : Prestack k} (e : E ⟶ W) (he : SSet.leftFibrations (Prestack.Hom.points e))
  (φ : J → I)

/-- The value of a relabelled framed tuple at an entry. -/
theorem map_relabel_entryValue (j : J) :
    (framedSpreads x e he).map (relabel x φ) ≫ forgetTuples J e he ≫ entryValue X W j =
      forgetTuples I e he ≫ entryValue X W (φ j) := by
  have h (K : Type u) [Finite K] [Nonempty K] (i : K) : forgetTuples K e he ≫ entryValue X W i =
      forgetPoint x e he (.tuples X K) ≫ markValue _ (markedEntry X K i) (markedEntry_mem X K i) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tuplesSpreadIso_hom_entryValue X W K i))
  rw [h, h]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (map_withPointMap_forgetPoint x e he _)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ?_)))
  exact map_markValue _ (markedEntry X J j) (markedEntry_mem X J j) (markedEntry_mem X I (φ j))

/-- The tuple of a relabelled framed tuple. -/
theorem map_relabel_spreadProj :
    (framedSpreads x e he).map (relabel x φ) ≫ forgetTuples J e he ≫ spreadProj X W J =
      forgetTuples I e he ≫ spreadProj X W I ≫ tuplesDiagonal X φ :=
  ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (map_relabel_forgetPoint_spreadProj x e he φ)).trans (Category.assoc _ _ _).symm

end Values

variable (J) (K : Type u) [Unique K]

/-- **Tuples are powers** of the family with one entry. -/
theorem bijective_comp_relabel_const (T : FramedFamily x) : Function.Bijective
    fun (f : T ⟶ withPoint x (.tuples X J)) j => f ≫ relabel x fun _ : K => j := by
  have h : Function.Bijective fun g : T ⟶ withPoint x (.tuples X K) => g ≫ entry x K default :=
    (Equiv.funUnique K _).bijective.comp (bijective_comp_entry x K T)
  exact (Function.Bijective.of_comp_iff' h.comp_left _).1 (bijective_comp_entry x J T)

attribute [local instance] Hom.monoid Hom.commMonoid

variable {J}

/-- The set of entries of a tuple as a product. -/
theorem prod_map_relabel_const {l : List J} (hl : ∀ j, j ∈ l) :
    (l.map fun j => relabel x (fun _ : K => j) ≫ toAll _).prod =
      toAll (withPoint x (.tuples X J)) := by
  simp only [relabel_const_comp_toAll]
  exact prod_entry_comp_toAll x J hl

variable (J)

/-- The point as a finite subset. -/
def pointSubset : 𝟙_ (FramedFamily x) ⟶ withPoint x (.ofKind ⊤) :=
  constantTuple x PUnit ≫ withPointMap x (toSubsets _)

theorem constantTuple_comp_toSubsets :
    constantTuple x J ≫ withPointMap x (toSubsets (.tuples X J)) = pointSubset x := by
  refine ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)
  ext R p
  refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
  exact Set.range_const.trans Set.range_const.symm

end SatakeTheory.CoarseFunctor.FramedFamily

end
