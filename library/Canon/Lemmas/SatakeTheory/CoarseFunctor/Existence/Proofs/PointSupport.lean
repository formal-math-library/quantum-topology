import Canon.Lemmas.LanglandsStatement.RestrictionSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.CouniversalRestriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TuplesCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelSquares

/-!
# Sheaves supported at a point

Let `N` be the sheaf on `T` that comes from the structure sheaf of a point.  The exterior product
with `N` is a fully faithful left adjoint of restriction to this point.  For the tuples of points
of a curve, the products are those of tuples with two sets of labels.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, Section 2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_adjunction_point`: exterior products with `N`.
* `SatakeTheory.CoarseFunctor.isIso_lift_tupleChange`: local systems with a tuple labelled by a
  disjoint union.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat SSet LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
  DerivedGeometry.Prestack Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Tuples

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {ι κ μ : Type u} {φ : ι → μ}
  {ψ : κ → μ}

/-- Local systems with a tuple labelled by a disjoint union. -/
theorem isIso_lift_tupleChange (W : Prestack k) (h : Function.Bijective (Sum.elim φ ψ)) :
    IsIso (prod.lift (tupleChange X W φ) (tupleChange X W ψ ≫
      Prestack.prod.snd (localSystems X W) (tuplesDeRham X κ))) := by
  refine isIso_prodLift_of_isPullback ?_
  have h₁ := (isPullback_tupleChange X W φ).paste_vert
    (isPullback_tuplesDiagonal_of_bijective X h)
  exact (congrArg (IsPullback _ · _ _) (isPullback_tupleChange X W ψ).w.symm).mp h₁

end Tuples

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W T Z : Prestack k} {w : Z ⟶ W} {r : Z ⟶ T}

/-- **Products with a sheaf supported at a point** are left adjoint to restriction to this point,
and fully faithful. -/
theorem exists_adjunction_point (hZ : IsIso (prod.lift w r)) {x : point k ⟶ T}
    (hx : IsUniversallyLeftAdjointable x) (hx' : leftFibrations x.hom.left)
    {N : ColoursQCoh hm T} {u : 𝟙_ (ColoursQCoh hm (point k)) ⟶ (pullbackColourMap hm x).obj N}
    (hu : (pullbackColourMap hm x).IsUniversalArrowTo u) :
    ∃ (i : W ⟶ Z) (adj : pullbackColourMap hm w ⋙ tensorRight ((pullbackColourMap hm r).obj N) ⊣
      pullbackColourMap hm i), IsIso adj.unit ∧ i ≫ w = 𝟙 W ∧ i ≫ r = toPoint W ≫ x := by
  let l := prod.lift (𝟙 W) (toPoint W ≫ x)
  let i : W ⟶ Z := l ≫ inv (prod.lift w r)
  have hl : i ≫ prod.lift w r = l := by simp [i]
  have hi : i ≫ w = 𝟙 W := by
    rw [← Prestack.prod.lift_fst w r, ← Category.assoc, hl, Prestack.prod.lift_fst]
  have hi' : i ≫ r = toPoint W ≫ x := by
    rw [← Prestack.prod.lift_snd w r, ← Category.assoc, hl, Prestack.prod.lift_snd]
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  have h : i.hom.left ≫ w.hom.left = 𝟙 _ := congrArg (fun f : W ⟶ W => f.hom.left) hi
  have sq : IsPullback (toPoint W).hom.left i.hom.left x.hom.left r.hom.left := by
    refine (IsPullback.of_right ?_ ?_ (isPullback_points_of_isIso hZ).flip).flip
    · rw [h, show x.hom.left ≫ T.proj = 𝟙 _ from Hom.points_proj x]
      exact IsPullback.id_horiz W.proj
    · exact congrArg (fun f : W ⟶ T => f.hom.left) hi'
  obtain ⟨e, -, he⟩ := exists_colourPullback_square hi'.symm
  obtain ⟨d, -⟩ := exists_colourPullback_id hi
  have : Mono (Hom.points i) := (SplitMono.mk w.hom.left h).mono
  let adj : pullbackColourMap hm w ⋙ tensorLeft ((pullbackColourMap hm r).obj N) ⊣
      pullbackColourMap hm i := tensorLeftAdjunction d (ε (pullbackColourMap hm (toPoint W)) ≫
        (pullbackColourMap hm (toPoint W)).map u ≫ e.hom.app N) fun K => by
          rw [comp_whiskerRight, Category.assoc]
          exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2
            (isUniversalArrowTo_pullback_tensor hx hx' sq (fun A => ⟨_, he A⟩) hu _)
  exact ⟨i, adj.ofNatIsoLeft (Functor.isoWhiskerLeft _
    (BraidedCategory.tensorLeftIsoTensorRight _)), isIso_unit_of_mono (hx.of_isPullback hx' sq)
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hx') _, hi, hi'⟩

end SatakeTheory.CoarseFunctor
