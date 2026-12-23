/-
Framed manifolds over the link over the ∞-operad of smooth manifolds.
-/
import Canon.Lemmas.Supplements.OverLink.StructuredManifold.Equivalence

/-!
# Framed manifolds over the link over the ∞-operad of smooth manifolds

Smooth manifolds with a trivial tangent bundle have disjoint unions; their morphisms are all smooth
open embeddings.  The equivalence of framed manifolds over the link with manifolds with a map from
their tangent bundle keeps the underlying smooth manifolds.

## Main definitions and results

* `Supplements.TangentLift.Man.operad n`: the ∞-operad of smooth manifolds.
* `Supplements.TangentLift.unframeOperad n`: framed manifolds as smooth manifolds.
* `Supplements.OverLink.exists_isEquivalence_operad_over`: the equivalence over smooth manifolds.
-/

open CategoryTheory Topology Simplicial InfinityCat ChainFactorization FurtherTheory
open FactorizationHomology MonoidalCategory
open scoped unitInterval

noncomputable section

namespace Supplements.TangentLift

variable (n : ℕ)

/-- The points of smooth manifolds and the maps of points of the embeddings. -/
def Man.points : Man n ⥤ Type where
  obj P := P.piece.pts
  map f := ↾⇑(Bun.Hom.map f.1)

/-- The finite families of smooth manifolds. -/
abbrev Man.Families : Type 1 := OperadicNerve.Fam (Man.points n) Man.continuous_comp

/-- The ∞-operad of smooth manifolds with a trivial tangent bundle: its operations are families of
smooth open embeddings with disjoint images. -/
def Man.operad : SSet.{1} := OperadicNerve (Man.points n) Man.continuous_comp

variable {n}

/-- A framed embedding as a smooth embedding. -/
def Man.ofEmb {P Q : Piece n} (e : Emb1 P Q) : (⟨P⟩ : Man n) ⟶ ⟨Q⟩ :=
  ⟨(Emb1.map e, (Emb1.path e).comp ⟨fun p => (p, 1), by fun_prop⟩), e.2.1, e.2.2.2⟩

/-- The smooth embedding depends continuously on the framed embedding. -/
theorem Man.continuous_ofEmb (P Q : Piece n) : Continuous (Man.ofEmb (P := P) (Q := Q)) :=
  ((Emb1.continuous_map _ _).prodMk ((ContinuousMap.continuous_precomp _).comp
    (Emb1.continuous_path _ _))).subtype_mk _

/-- The family of smooth manifolds of a family of framed manifolds. -/
def Man.familyOf (X : FrFam.{1} n) : Man.Families n := ⟨X.card, fun i => ⟨X.piece i⟩⟩

/-- What a morphism of families does with a member, without the framings. -/
def Man.slotOf {X Y : FrFam.{1} n} {i : Fin X.card} (c : FrFam.Slot (X.piece i) Y) :
    OperadicNerve.Fam.Component (Man.familyOf X) (Man.familyOf Y) i :=
  Sum.map id (Sigma.map id fun _ e => Man.ofEmb e) c

/-- A member that is embedded in another after the framings are forgotten is so before. -/
theorem Man.exists_of_slotOf_eq {X Y : FrFam.{1} n} {i : Fin X.card}
    {c : FrFam.Slot (X.piece i) Y} {j : Fin Y.card}
    {f : (⟨X.piece i⟩ : Man n) ⟶ ⟨Y.piece j⟩}
    (h : Man.slotOf (X := X) (i := i) c = Sum.inr ⟨j, f⟩) :
    ∃ e, c = Sum.inr ⟨j, e⟩ ∧ Man.ofEmb e = f := by
  rcases c with c | ⟨j', e⟩
  · exact (Sum.inl_ne_inr h).elim
  · obtain ⟨rfl, he⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨e, rfl, eq_of_heq he⟩

/-- A morphism of families without the framings. -/
def Man.familyMap {X Y : FrFam.{1} n} (F : X ⟶ Y) : Man.familyOf X ⟶ Man.familyOf Y :=
  ⟨fun i => Man.slotOf (F.1 i), fun i j f h => by
    obtain ⟨e, -, rfl⟩ := Man.exists_of_slotOf_eq h
    exact e.2.1.injective, fun i i' j f f' hi h h' => by
    obtain ⟨e, he, rfl⟩ := Man.exists_of_slotOf_eq h
    obtain ⟨e', he', rfl⟩ := Man.exists_of_slotOf_eq h'
    exact F.2 i i' j e e' hi he he'⟩

/-- To forget the framings respects composition. -/
theorem Man.familyMap_comp {X Y Z : FrFam.{1} n} (F : X ⟶ Y) (G : Y ⟶ Z) :
    Man.familyMap (F ≫ G) = Man.familyMap F ≫ Man.familyMap G := Subtype.ext <| funext fun i => by
  change Man.slotOf (FrFam.Slot.comp G.1 (F.1 i)) =
    OperadicNerve.Fam.compComponent (Man.slotOf (F.1 i)) fun j => Man.slotOf (G.1 j)
  rcases F.1 i with c | ⟨j, e⟩
  · rfl
  · rcases hG : G.1 j with c | ⟨m, g⟩
    · rw [FrFam.Slot.comp_inr_inl G.1 j e hG]
      exact (OperadicNerve.Fam.compComponent_inr_of_eq_inl _ (congrArg Man.slotOf hG)).symm
    · rw [FrFam.Slot.comp_inr_inr G.1 j e hG]
      exact (OperadicNerve.Fam.compComponent_inr_of_eq_inr (X := Man.familyOf X)
        (Y := Man.familyOf Y) (G := fun j => Man.slotOf (G.1 j)) (Man.ofEmb e)
          (congrArg Man.slotOf hG)).symm

/-- To forget the framings is continuous. -/
theorem Man.continuous_familyMap (X Y : FrFam.{1} n) :
    Continuous fun F : X ⟶ Y => Man.familyMap F := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.comp (g := Man.slotOf) ?_ ((continuous_apply i).comp continuous_subtype_val)
  exact continuous_id.sumMap (Continuous.sigma_map fun j => Man.continuous_ofEmb _ _)

variable (n)

/-- The simplicial functor that forgets framings. -/
def Man.familyFunctor : EnrichedFunctor SSet.{0} (FrFam.{1} n) (Man.Families n) where
  obj := Man.familyOf
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨Man.familyMap, Man.continuous_familyMap X Y⟩)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact Man.familyMap_comp p.1 p.2

/-- The map of ∞-operads that forgets framings. -/
def unframeOperad : FrOp.{1} n ⟶ Man.operad n :=
  CoherentNerve.mapOfEnriched (Man.familyFunctor n)

variable (V : Type) [TopologicalSpace V]

/-- The functor that forgets the maps from the tangent bundles keeps embeddings disjoint. -/
theorem Lift.keepsDisjoint_forget :
    KeepsDisjoint (Lift.points n V) (Man.points n) (Lift.forget n V : Lift n V ⥤ Man n) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

/-- The map of ∞-operads that forgets the maps from the tangent bundles. -/
def Lift.operad.forget : Lift.operad n V ⟶ Man.operad n :=
  operadicNerveMap (Lift.keepsDisjoint_forget n V) Lift.continuous_forget

end Supplements.TangentLift

namespace Supplements.OverLink

open Supplements.TangentLift

variable {d n : ℕ}

/-- The functor to manifolds with a map from their tangent bundle keeps the smooth embeddings. -/
theorem forget_map_toComplement {M N : LinkManifold d n} (f : M ⟶ N) :
    (Lift.forget n (Complement d n) : Lift n (Complement d n) ⥤ Man n).map
      ((toComplement d n).map f) = Man.ofEmb (LinkManifold.Hom.emb f) :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun p => matrix_liftOf (homOf f) p))

/-- The equivalence keeps the underlying smooth manifolds. -/
theorem toOperad_forget (d n : ℕ) : toOperad d n ≫ Lift.operad.forget n (Complement d n) =
    CoherentNerve.mapOfEnriched (LinkManifold.forgetFunctor d n) ≫ unframeOperad n := by
  refine (CoherentNerve.mapOfEnriched_comp _ _).symm.trans ((congrArg CoherentNerve.mapOfEnriched
    (CoherentNerve.enrichedFunctor_ext_of_sigma fun X Y m s => ?_)).trans
      (CoherentNerve.mapOfEnriched_comp _ _))
  let F (X : LinkManifold.Families d n) : Man.Families n := ⟨X.1, fun i => ⟨(X.2 i).piece⟩⟩
  refine congrArg (fun z : (SimplicialCategory.sHom (F X) (F Y)).obj m => (⟨_, _, z⟩ :
    Σ X Y : Man.Families n, (SimplicialCategory.sHom X Y).obj m)) ?_
  refine OperadicNerve.Fam.simplexMap_injective (ContinuousMap.ext fun t => Subtype.ext
    (funext fun i => ?_))
  change componentMap (Lift.forget n (Complement d n) : Lift n (Complement d n) ⥤ Man n)
    (componentMap (toComplement d n) ((OperadicNerve.Fam.simplexMap s t).1 i)) =
      Man.slotOf (X := LinkManifold.forgetObj X) (i := i)
        (LinkManifold.forgetSlot ((OperadicNerve.Fam.simplexMap s t).1 i))
  rcases (OperadicNerve.Fam.simplexMap s t).1 i with c | ⟨j, f⟩
  · rfl
  · exact congrArg (fun g => (Sum.inr ⟨j, g⟩ : OperadicNerve.Fam.Component (F X) (F Y) i))
      (forget_map_toComplement f)

/-- **Framed manifolds over the link are the smooth manifolds with a map from their tangent bundle**
to that of the part of `ℝ^n` off `ℝ^d`, by an isomorphism on every fibre.  This equivalence of
∞-operads keeps the underlying smooth manifolds. -/
theorem exists_isEquivalence_operad_over (d n : ℕ) :
    ∃ T : (overLink d n).left ⟶ Lift.operad n (Complement d n), IsEquivalence T ∧
      T ≫ Lift.operad.forget n (Complement d n) = (overLink d n).hom ≫ unframeOperad n :=
  ⟨toOperad d n, isEquivalence_toOperad d n, toOperad_forget d n⟩

end Supplements.OverLink
