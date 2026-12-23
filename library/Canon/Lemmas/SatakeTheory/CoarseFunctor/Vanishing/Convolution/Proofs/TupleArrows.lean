import Canon.Lemmas.CategoryTheory.Monoidal.CouniversalArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleLabels

/-!
# Couniversal arrows over pairs of tuples

Let a sheaf `M F` on the prestack of all finite subsets of a curve with a map to `W` from their
neighbourhood be given for every object `F` of a category.  For a sheaf `C` near tuples consider
the couniversal arrows to the values of `M F` near pairs of tuples, from the exterior products of
`C` with the values of `M` on another functor.

## Main definitions

* `SatakeTheory.CoarseFunctor.TupleArrows`: the couniversal arrows.
* `SatakeTheory.CoarseFunctor.TupleArrows.IsSymmetric`: permutations of the further tuple.
* `SatakeTheory.CoarseFunctor.TupleArrows.IsCompatibleWith`: permutations of the tuple of `C`.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry LanglandsSpectral
  LanglandsSpectral.RankOne TensorPullback

noncomputable section

namespace SatakeTheory.CoarseFunctor

open SubsetFamily FramedFamily

section Squares

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (W : Prestack k)
  {J Q : Type u} [Finite J] [Nonempty J] [Finite Q] [Nonempty Q] (t : J → J) (s : Q → Q)

theorem map_relabelPair_fst :
    (spreads X W).map (relabelPair t s) ≫ (spreads X W).map (union.fst : union _ _ ⟶ _) =
      (spreads X W).map (union.fst : union _ _ ⟶ _) ≫ (spreads X W).map (relabel t) :=
  ((spreads X W).map_comp _ _).symm.trans ((spreads X W).map_comp union.fst (relabel t))

theorem map_relabelPair_snd :
    (spreads X W).map (relabelPair t s) ≫ (spreads X W).map (union.snd : union _ _ ⟶ _) =
      (spreads X W).map (union.snd : union _ _ ⟶ _) ≫ (spreads X W).map (relabel s) :=
  ((spreads X W).map_comp _ _).symm.trans ((spreads X W).map_comp union.snd (relabel s))

theorem map_relabel_id : (spreads X W).map (relabel id : SubsetFamily.tuples X Q ⟶ _) = 𝟙 _ :=
  (spreads X W).map_id _

variable {t s}

theorem map_relabel_toSubsets (ht : Function.Surjective t) :
    (spreads X W).map (relabel t) ≫ (spreads X W).map (toSubsets _) =
      (spreads X W).map (toSubsets _) := by
  rw [← Functor.map_comp, relabel_comp_toSubsets ht]

theorem map_relabelPair_toSubsets (ht : Function.Surjective t) (hs : Function.Surjective s) :
    (spreads X W).map (relabelPair t s) ≫ (spreads X W).map (toSubsets _) =
      (spreads X W).map (toSubsets _) := by
  rw [← Functor.map_comp, relabelPair_comp_toSubsets ht hs]

end Squares

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {X : Over (Spec (CommRingCat.of k))}
  (W : Prestack k) {Q : Type u} [Finite Q] [Nonempty Q] {κ : Type*} (J : κ → Type u)
  [∀ i, Finite (J i)] [∀ i, Nonempty (J i)] {𝒞 : Type*} [Category* 𝒞]
  (M : 𝒞 ⥤ ColoursQCoh hm ((spreads X W).obj (.ofKind ⊤)))

/-- Couniversal arrows over pairs of tuples. -/
abbrev TupleArrows (C : ColoursQCoh hm ((spreads X W).obj (.tuples X Q))) (R : 𝒞 ⥤ 𝒞) :=
  CouniversalArrows (colourPullbacks hm)
    (fun i => (spreads X W).map (union.snd : union (.tuples X (J i)) (.tuples X Q) ⟶ _))
    (fun i => (spreads X W).map (union.fst : union (.tuples X (J i)) (.tuples X Q) ⟶ _))
    (fun i => (spreads X W).map (toSubsets (.tuples X (J i))))
    (fun i => (spreads X W).map (toSubsets (union (.tuples X (J i)) (.tuples X Q)))) M C R

namespace TupleArrows

variable {hm W J M} {C C' : ColoursQCoh hm ((spreads X W).obj (.tuples X Q))} {R R' : 𝒞 ⥤ 𝒞}
  (θ : TupleArrows hm W J M C R) (θ' : TupleArrows hm W J M C' R')

/-- The arrows do not depend on the order of the further tuple. -/
def IsSymmetric : Prop :=
  ∀ i (t : Equiv.Perm (J i)), CouniversalArrows.IsNaturalAlong θ (j := i)
    (r := (spreads X W).map (relabel t)) (s := (spreads X W).map (relabelPair t id))
    ((map_relabelPair_snd W t id).trans (congrArg (_ ≫ ·) (map_relabel_id W)))
    (map_relabelPair_fst W t id) (map_relabel_toSubsets W t.surjective)
    (map_relabelPair_toSubsets W t.surjective Function.surjective_id)

/-- Two systems of arrows are compatible with a map of sheaves over a permutation of the tuple, and
with a map of the values of the functors. -/
def IsCompatibleWith (s : Equiv.Perm Q)
    (f : C ⟶ ((colourPullbacks hm).map ((spreads X W).map (relabel s))).obj C') {F : 𝒞}
    (ρ : R'.obj F ⟶ R.obj F) : Prop :=
  CouniversalArrows.IsCompatible θ θ' f (s := fun _ => (spreads X W).map (relabelPair id s))
    (fun _ => map_relabelPair_snd W id s)
    (fun _ => (map_relabelPair_fst W id s).trans (congrArg (_ ≫ ·) (map_relabel_id W)))
    (fun _ => map_relabelPair_toSubsets W Function.surjective_id s.surjective) ρ

end TupleArrows

end SatakeTheory.CoarseFunctor

end
