import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.InitialPointCounit
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineOverPerfect
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.AtlasBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ClosedAffine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.ClosedBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.GraphLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.Proofs.SmoothBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses

/-!
# Graphs over stacks with cartesian injections are perfect

On a smooth perfect Artin stack with cartesian injections the graph of a smooth affine chart is a
closed affine in a smooth stack, so its structure sheaf has a dual.  Hence a sheaf that the compact
sheaves see as bounded below is bounded below.

## Main results

* `SatakeTheory.CoarseFunctor.exists_exactPairing_graph`: graphs of charts are perfect.
* `SatakeTheory.CoarseFunctor.isEventuallyCoconnective_of_hasCartesianInjections`: sheaves that
  compact sheaves see as bounded below.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open Limits (pullback.fst)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasCoproductsColours

variable {k : Type u} [Field k]

/-- **An affine base change of a map that lifts injections is closed.** -/
theorem surjective_hom_chartBaseChange {U V : Prestack k} (f : U ⟶ V)
    (hL : LiftsInjections (Hom.points (pathReplacement.proj f)) V.proj) (w : DiscretePoint V.proj)
    (q : DiscretePoint (chartBaseChange w f).hom) (hq : IsStronglyInitial q.pt)
    (e : Edge (DiscretePoint.identity w).pt ((pullback.fst (chartMap V w.pt)
      (Hom.points (pathReplacement.proj f))).app _ q.pt)) :
    Function.Surjective
      (DiscretePoint.hom (x := DiscretePoint.identity w) (y := q.map _ rfl) e).hom := by
  have h := surjective_hom_of_isStronglyInitial (p := V.proj)
    (π := Hom.points (pathReplacement.proj f)) V.property (pathReplacement.leftFibrations_points f)
    hL w q hq e
  with_reducible exact h

variable [CharZero k]

/-- The affine of a point is a perfect Artin stack. -/
theorem isPerfectArtinStack_pointSlice (Y : Prestack k) (y : Y.points _⦋0⦌) :
    IsPerfectArtinStack (pointSlice Y y) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  obtain ⟨o, ho⟩ := (exists_isStronglyInitial_iff_of_isEquivalence
    (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) (pointSlice Y y))).2
      ⟨_, HomInitial.isStronglyInitial_identity y⟩
  exact isPerfectArtinStack_of_isStronglyInitial ho

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Pullback to an affine from a stack with affine diagonal has a right adjoint. -/
theorem isLeftAdjoint_pullbackColourMap_of_isStronglyInitial {S V : Prestack k}
    (hV : HasAffineDiagonal V.proj) (f : S ⟶ V) {x : S.points _⦋0⦌} (hx : IsStronglyInitial x) :
    (pullbackColourMap hm f).IsLeftAdjoint := by
  obtain ⟨R, adj, -⟩ := exists_adjunction_of_isAffineMorphism (g := f)
    ((isAffineMorphism_pathReplacement_iff f).1
      (isAffineMorphism_pathReplacement_proj f (isEquivalence_toAnimated k) hV ⟨x, hx⟩))
  let K := hoToColours hm S
  let K' := hoToColours hm V
  have : K.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  have : K'.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  let i : K'.inv ⋙ sheafPullback f ⋙ K ≅ pullbackColourMap hm f :=
    Functor.isoWhiskerLeft _ (hoToColoursSquare hm f) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight K'.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  exact ⟨_, ⟨(K'.asEquivalence.symm.toAdjunction.comp
    (adj.comp K.asEquivalence.toAdjunction)).ofNatIsoLeft i⟩⟩

/-- **The graph of a smooth affine over a smooth stack with cartesian injections is perfect.** -/
theorem exists_exactPairing_graph {Y : Prestack k} (hY : IsPerfectArtinStack Y)
    (hs : IsSmoothStack Y) (hc : HasCartesianInjections Y) {y : Y.points _⦋0⦌}
    (hy : IsSmoothPoint Y y)
    {R : ColoursQCoh hm (Prestack.pointSlice Y y) ⥤
      ColoursQCoh hm (Prestack.prod (Prestack.pointSlice Y y) Y)}
    (adj : pullbackColourMap hm (Prestack.prod.lift (𝟙 _) (pointSlice.toBase Y y)) ⊣ R) :
    ∃ P, Nonempty (ExactPairing (R.obj (𝟙_ _)) P) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  let S := pointSlice Y y
  let f : S ⟶ Prestack.prod S Y := Prestack.prod.lift (𝟙 S) (pointSlice.toBase Y y)
  let x : S.points _⦋0⦌ := pointSlice.identityPoint Y y
  have hx : IsStronglyInitial x := HomInitial.isStronglyInitial_identity y
  have hxs : animatedAlgebras.IsSmoothOverBase (S.proj.app _ x) := by
    rw [show S.proj.app _ x = Y.proj.app _ y from
      congrArg (Y.proj.app _) (pointSlice.toBase_identityPoint Y y)]
    exact hs.isSmoothOverBase hy
  have hV := (isPerfectArtinStack_prod (isPerfectArtinStack_pointSlice Y y) hY).1
  refine exists_exactPairing_of_surjective hV
    (hV.isSmoothStack_iff.2 fun _ => isSmoothOverBase_prod hs hx hxs) f hx (fun w hw => ?_) adj
  obtain ⟨q, hq⟩ := exists_discretePoint_chartBaseChange f hx hxs w hw
  have := pointSlice.quasicategory_base (Prestack.prod S Y)
  obtain ⟨e⟩ : Nonempty (Edge (DiscretePoint.identity w).pt
      ((pullback.fst (chartMap (Prestack.prod S Y) w.pt) (Hom.points
        (pathReplacement.proj f))).app _ q.pt)) :=
    (HomInitial.isStronglyInitial_identity w.pt).nonempty_edge _
  refine ⟨q, e, hq, ?_⟩
  have h := surjective_hom_chartBaseChange f (liftsInjections_graph hc (pointSlice.toBase Y y)) w q
    hq e
  with_reducible exact h

/-- **Sheaves that compact sheaves see as bounded below** are bounded below on a smooth perfect
Artin stack with cartesian injections and an affine scheme as atlas. -/
theorem isEventuallyCoconnective_of_hasCartesianInjections {Y : Prestack k}
    (hY : IsPerfectArtinStack Y) (hs : IsSmoothStack Y) (hc : HasCartesianInjections Y)
    (z : DiscretePoint Y.proj) (hz : IsSmoothAtlas Y fun _ : PUnit.{u + 2} => z.pt)
    {N : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hN : factorsFiniteSums.{u} (ColoursQCoh hm Y) ≤
      boundedMapsTo ((hoToColours hm Y).obj (hoObj N))) :
    IsEventuallyCoconnective (connectiveSheaves Y) N := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have hx := HomInitial.isStronglyInitial_identity z.pt
  refine isEventuallyCoconnective_of_graph hY (ι := PUnit.{u + 2})
    (S := fun _ => pointSlice Y z.pt) (z := fun _ => pointSlice.identityPoint Y z.pt)
    (fun _ => hx) (A := fun _ => z.R) (fun _ => (DiscretePoint.identity z).over)
    (s := fun _ => pointSlice.toBase Y z.pt) ?_ (fun _ => ?_) hN
  · simpa only [pointSlice.toBase_identityPoint] using hz
  · have := isLeftAdjoint_pullbackColourMap_of_isStronglyInitial (hm := hm)
      (isPerfectArtinStack_prod (isPerfectArtinStack_pointSlice Y z.pt) hY).1.2.1
      (prod.lift (𝟙 _) (pointSlice.toBase Y z.pt)) hx
    let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint
      (pullbackColourMap hm (prod.lift (𝟙 _) (pointSlice.toBase Y z.pt)))
    exact ⟨_, adj, exists_exactPairing_graph hY hs hc (hz.1 ⟨⟩) adj⟩

end SatakeTheory.CoarseFunctor

end
