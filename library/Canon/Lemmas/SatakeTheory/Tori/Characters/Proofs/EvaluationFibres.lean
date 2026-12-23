import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.InitialPointCounit
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassifyingFibresAffine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineBaseChange

/-!
# Evaluation of local systems at tuples has perfect fibres

If the local systems with values in a classifying stack form a perfect Artin stack, then their
restriction to tuples of points, and the tuple of a local system with a tuple, have fibres with
perfect sheaves.

## Main results

* `SatakeTheory.Tori.hasPerfectFibres_of_isStronglyInitial`: maps out of affines;
* `SatakeTheory.Tori.hasPerfectFibres_prodSnd`: projections;
* `SatakeTheory.Tori.hasPerfectFibres_restrictToTuple`: restriction to tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

/-- The tuple of a local system with a tuple. -/
theorem restrictToTuple_comp_spreadProj {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) (B : Prestack k) (J : Type u) :
    restrictToTuple X B J ≫ spreadProj X B J = prod.snd (localSystems X B) (tuplesDeRham X J) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (Over.w (mappingFibration.comap (tuplesDeRham X J).proj (incidencePoint X J) B.obj)))

variable {k : Type u} [Field k] [CharZero k]

/-- **Maps from an affine to a stack with affine diagonal** have perfect fibres. -/
theorem hasPerfectFibres_of_isStronglyInitial {S L : Prestack k} (hL : HasAffineDiagonal L.proj)
    {x : S.points _⦋0⦌} (hx : IsStronglyInitial x) (f : S ⟶ L) : HasPerfectFibres f :=
  fun A a ⟨_, hy⟩ => by
    have := animatedAlgebras.quasicategory k
    exact qcoh_perfect_of_isAffineMorphism_pathReplacement (fibreProduct.fst a f)
      ((isAffineMorphism_pathReplacement_iff _).2 ((isAffineMorphism_points_of_dgPointsMap _
        (Prestack.isAffineMorphism_pathReplacement_proj f (isEquivalence_toAnimated k) hL
          ⟨x, hx⟩)).of_isPullback_over (pathReplacement.leftFibrations_points f) L.property
            (by rw [Hom.points_proj a]; exact A.property)
              (isPullback_points_toPathReplacement a f)))
      (isPerfectArtinStack_of_isStronglyInitial hy)

/-- **The projection of a product with a perfect Artin stack** has perfect fibres. -/
theorem hasPerfectFibres_prodSnd {Y : Prestack k} (hY : IsPerfectArtinStack Y) (D : Prestack k) :
    HasPerfectFibres (prod.snd Y D) := by
  refine qcoh_perfect_fibres_of_affine (prod.fst Y D) _ hY fun U u _ => ?_
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := pointSlice.quasicategory_base (prod Y U)
  have := pointSlice.quasicategory_base (fibreProduct u (prod.snd Y D))
  have w : prod.snd Y U ≫ u = prod.map (𝟙 Y) u ≫ prod.snd Y D := (prod.map_snd _ _).symm
  have hD : IsPullback (Hom.points (prod.fst Y D)) (Hom.points (prod.snd Y D)) Y.proj D.proj :=
    IsPullback.of_hasPullback _ _
  let i : prod Y U ⟶ fibreProduct u (prod.snd Y D) := fibreProduct.lift _ _ w
  have hi : InfinityCat.IsEquivalence (Hom.points i) :=
    isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_lift_right
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hD Y.property)
        (isPullback_prodMap_id Y u).flip w)
  have e : i ≫ fibreToProd (prod.fst Y D) u (prod.snd Y D) = 𝟙 _ := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, fibreProduct.lift_snd_assoc, prod.map_fst,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, prod.lift_snd, fibreProduct.lift_fst, Category.id_comp]
  refine IsAffineMorphism.of_isEquivalence_comp (i := Hom.points i) ?_ hi
  rw [show Hom.points i ≫ Hom.points (fibreToProd (prod.fst Y D) u (prod.snd Y D)) = 𝟙 _ from
    congrArg (fun m : prod Y U ⟶ prod Y U => Hom.points m) e]
  exact isAffineMorphism_of_isEquivalence (isEquivalence_of_isIso _)

variable (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {B : Prestack k} {η : classifyingPoints k H ⟶ B.obj}

/-- **Restriction of local systems to tuples** has perfect fibres. -/
theorem hasPerfectFibres_restrictToTuple (hη : IsClassifyingStack k H η)
    (hL : IsPerfectArtinStack (localSystems X B)) (J : Type u) [Finite J] [Nonempty J] :
    HasPerfectFibres (restrictToTuple X B J) :=
  qcoh_perfect_fibres_of_affine (forgetTuple X B J) _ hL fun U u _ =>
    (isAffineMorphism_pathReplacement_iff _).1
      (isAffineMorphism_fibreToProd_classifyingStack X B η hη J U u)

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- **The tuple of a local system with a tuple** has perfect fibres. -/
theorem hasPerfectFibres_restrictToTuple_spreadProj
    (hL : IsPerfectArtinStack (localSystems X B)) (J : Type u) :
    HasPerfectFibres (restrictToTuple X B J ≫ spreadProj X B J) :=
  restrictToTuple_comp_spreadProj X B J ▸ hasPerfectFibres_prodSnd hL _

end SatakeTheory.Tori

end
