/-
Framed manifolds over the link as smooth manifolds with a lift of the tangent classifier.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.OverCategory
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.Supplements.OverLink.TangentLift.Comparison
import Canon.Lemmas.Supplements.OverLink.TangentLift.Final

/-!
# Framed manifolds over the link by the tangent classifier

The infinity-category of framed manifolds with a map to the link of `ℝ^d` is the over-category of
all smooth manifolds, with all smooth open embeddings, whose objects are manifolds with a map of
their tangent bundle to that of the complement of `ℝ^d` in `ℝ^n`.

See more: Ayala and Francis, *A factorization homology primer*, Example 8.12 and Definition 8.18.

## Main results

* `Supplements.TangentLift.exists_isEquivalence_overLink`
-/

open CategoryTheory Topology Simplicial SimplicialCategory MonoidalCategory Opposite
open InfinityCat InfinityCat.OperadicNerve CoherentNerve
open FactorizationHomology FurtherTheory FurtherTheory.OverLink
open scoped unitInterval

noncomputable section

namespace Supplements.TangentLift

variable {d n : ℕ}

/-- A framed manifold as an object of the category of smooth manifolds. -/
def smooth (P : Piece n) : Man.Obj n := (⟨P⟩ : Man n)

/-- The infinity-category of smooth manifolds `M` with a map of tangent bundles from `M` to `V`: the
pullback, along the tangent classifier, of the bundles over the tangent bundle of `V`. -/
abbrev overTangent (V : FramedManifold n) : SSet.{1} :=
  overObjects (tangent n) ((tangent n).app _ (vertexOf (smooth (Sum.inr V))))

/-- The smooth embeddings of framed embeddings. -/
def smoothMap (a b : EmbClass.Obj.{1} (EmbClass.all n)) :
    C(a ⟶ b, (smooth a.down.1 ⟶ smooth b.down.1)) :=
  ⟨fun e => ⟨(e.1.map, e.1.path.comp ⟨fun p => (p, 1), by fun_prop⟩), e.1.2.1, e.1.2.2.2⟩,
    ((Emb1.continuous_map _ _).comp continuous_subtype_val |>.prodMk
      ((ContinuousMap.continuous_precomp _).comp ((Emb1.continuous_path _ _).comp
        continuous_subtype_val))).subtype_mk _⟩

variable (n) in
/-- The simplicial functor that forgets framings. -/
def smoothFunctor : EnrichedFunctor SSet.{0} (EmbClass.Obj.{1} (EmbClass.all n)) (Man.Obj n) where
  obj a := smooth a.down.1
  map a b := TopCat.toSSet.map (TopCat.ofHom (smoothMap a b))
  map_id a := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    rfl
  map_comp a b c := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

variable (n) in
/-- The functor from framed manifolds to smooth manifolds that forgets the framings. -/
def unframe : (underlying (FrOp.proj.{1} n) : SSet.{1}) ⟶ SimplicialNerve (Man.Obj n) :=
  inv (toFramed n) ≫ mapOfEnriched (smoothFunctor n)

/-- To forget the map to the link and the framing is the same in both descriptions. -/
theorem toLift_forget (d n : ℕ) :
    mapOfEnriched (toLiftFunctor d n) ≫ mapOfEnriched (Lift.forgetFunctor n (Link d n)) =
      mapOfEnriched (forgetLink d n) ≫ mapOfEnriched (smoothFunctor n) := by
  rw [← mapOfEnriched_comp, ← mapOfEnriched_comp]
  refine congrArg mapOfEnriched (enrichedFunctor_ext_of_sigma fun M N m s => ?_)
  refine congrArg (fun z : (sHom (smooth M.over.piece) (smooth N.over.piece)).obj m =>
    (⟨_, _, z⟩ : Σ P Q : Man.Obj n, (sHom P Q).obj m)) ?_
  exact Objects.simplexMap_injective (ContinuousMap.ext fun t => Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext fun p => matrix_liftOf (homOf (Objects.simplexMap s t)) p)))

/-- The tangent bundle of the complement of `ℝ^d` as a value of the tangent classifier. -/
theorem tangent_smooth (d n : ℕ) :
    (mapOfEnriched (Fr.forgetFunctor n (Link d n))).app _
        (vertexOf (C := Fr.Obj n (Link d n)) (offLinear d n)) =
      (tangent n).app _ (vertexOf (smooth (Sum.inr (complement d n)))) :=
  (mapOfEnriched_vertexOf _ _).trans (mapOfEnriched_vertexOf _ _).symm

/-- The statement below for any form `p` of the structure map. -/
theorem exists_isEquivalence_aux
    {p : OperadicNerve (LinkManifold.points d n) LinkManifold.continuous_comp ⟶ NFin.{1}}
    (hp : mapOfEnriched (LinkManifold.forgetFunctor d n) ≫ FrOp.proj.{1} n = p) :
    ∃ T : (underlying p : SSet.{1}) ⟶ overTangent (complement d n),
      IsEquivalence T ∧ T ≫ overObjects.base _ _ =
        underlyingMap (mapOfEnriched (LinkManifold.forgetFunctor d n)) hp ≫ unframe n := by
  obtain rfl : OperadicNerve.proj (LinkManifold.points d n) LinkManifold.continuous_comp = p :=
    LinkManifold.proj_eq.symm.trans hp
  have hT := exists_isEquivalence_overObjects (isPullback_lift n (Link d n))
    (Fr.isRightFibration_forget n (Link d n)) (isStronglyFinal_offLinear d n)
  rw [tangent_smooth] at hT
  obtain ⟨T, hT, hTb⟩ := hT
  have : SSet.Quasicategory
      (underlying (proj (LinkManifold.points d n) LinkManifold.continuous_comp) : SSet.{1}) :=
    SSet.quasicategory_target_of_trivialFibrations (SSet.trivialFibrations_of_isIso (toLink d n))
  have h : underlyingMap (mapOfEnriched (LinkManifold.forgetFunctor d n)) hp =
      inv (toLink d n) ≫ mapOfEnriched (forgetLink d n) ≫ toFramed n :=
    (IsIso.eq_inv_comp (toLink d n)).2 ((cancel_mono (underlying (FrOp.proj.{1} n)).ι).1
      ((congrArg (toLink d n ≫ ·) (underlyingMap_ι _ hp)).trans (toLink_forget d n)))
  refine ⟨inv (toLink d n) ≫ mapOfEnriched (toLiftFunctor d n) ≫ T,
    (isEquivalence_of_isIso _).comp ((isEquivalence_toLift d n).comp hT), ?_⟩
  rw [h, Category.assoc, Category.assoc, hTb, toLift_forget]
  exact congrArg (fun k => inv (toLink d n) ≫ mapOfEnriched (forgetLink d n) ≫ k)
    (IsIso.hom_inv_id_assoc (toFramed n) _).symm

/-- **Framed manifolds over the link are lifts of the tangent classifier**: they form the pullback
along the tangent classifier of the bundles over the tangent bundle of `ℝ^n ∖ ℝ^d`. -/
theorem exists_isEquivalence_overLink (d n : ℕ) :
    ∃ T : (underlying (overLink.proj d n) : SSet.{1}) ⟶ overTangent (complement d n),
      IsEquivalence T ∧
        T ≫ overObjects.base _ _ = underlyingMap (overLink d n).hom rfl ≫ unframe n :=
  exists_isEquivalence_aux rfl

end Supplements.TangentLift

end
