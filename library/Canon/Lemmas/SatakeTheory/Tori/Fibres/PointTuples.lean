import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartTransportComposite
import Canon.Lemmas.SatakeTheory.GivenTransport.TransportedMap
import Canon.Lemmas.SatakeTheory.Tori.Fibres.DGPointFamilies
import Canon.Lemmas.SatakeTheory.Tori.Fibres.LabelledTuples

/-!
# The tuples of points over an operation

The points over an operation of a space over the tuples of operations of Hecke actions have a tuple
of points of the curve, when the labels of the output form one cluster.  Transport along a map of
operations restricts it along the map of labels.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main definitions and results

* `SatakeTheory.labelledTupleAt`, `SatakeTheory.tuplePoint`: the tuple, and as dg point.
* `SatakeTheory.tuplePoint_target`, `SatakeTheory.isTransportedMap_tuplePoint`: transport.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.SpectralFibration
open LanglandsSpectral (operationPoints PartTransport partSpace partEdge exists_partTransport)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : SSet.{u + 1}}
  {ω : V ⟶ nerve HeckeOperation.{u}} {δ : V ⟶ DGAlgebra k} {τ : V ⟶ (heckeTuples X).left}
  (hω : τ ≫ (heckeTuples X).hom ≫ fst _ _ = ω)
  (hδ : τ ≫ heckeTuples.toAlgebras X = δ ≫ toAnimated k) {ι κ : Type u}

section

variable {ρ : HeckeOperation.{u}} (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
  (e : Fin (outputSlot ρ).labels ≃ ι)

include hω in
/-- The tuples of the points over an operation lie over it. -/
theorem operationPoints_tuple :
    ((pullback.snd _ _ : operationPoints ω ρ ⟶ _) ≫ τ) ≫ (heckeTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm ρ) := by
  rw [Category.assoc, hω]
  exact pullback.condition.symm.trans (SSet.comp_const _ _)

/-- **The tuple of points of the curve** of a point over an operation. -/
def labelledTupleAt : operationPoints ω ρ ⟶ (tuplesDeRham X ι).points :=
  (exists_eq_labelledTuples X hρ e _ (operationPoints_tuple hω)).choose

/-- It is the tuple of the point. -/
theorem labelledTupleAt_labelledTuples :
    labelledTupleAt hω hρ e ≫ labelledTuples X hρ e = pullback.snd _ _ ≫ τ :=
  (exists_eq_labelledTuples X hρ e _ (operationPoints_tuple hω)).choose_spec

include hδ in
/-- Its algebra is that of the point. -/
theorem labelledTupleAt_proj :
    labelledTupleAt hω hρ e ≫ (tuplesDeRham X ι).proj = (pullback.snd _ _ ≫ δ) ≫ toAnimated k := by
  rw [← labelledTuples_toAlgebras X hρ e, reassoc_of% labelledTupleAt_labelledTuples hω hρ e,
    Category.assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) hδ

/-- **The tuple as a dg point.** -/
def tuplePoint : operationPoints ω ρ ⟶ Prestack.dgPoints (tuplesDeRham X ι) :=
  dgPointFamily (labelledTupleAt hω hρ e) (pullback.snd _ _ ≫ δ) (labelledTupleAt_proj hω hδ hρ e)

/-- Its dg algebra is that of the point. -/
theorem tuplePoint_algebra :
    tuplePoint hω hδ hρ e ≫ Prestack.dgPoints.algebra (tuplesDeRham X ι) =
      operationPoints.base ω δ ρ :=
  dgPointFamily_algebra _ _ _

variable {M : SSet.{u + 1}}

omit hω hδ in
/-- The algebra of the point under a dg point is the one that its dg algebra presents. -/
theorem comp_dgPoints_proj {Y : Prestack k} (f : M ⟶ (Prestack.dgPoints Y : SSet.{u + 1})) :
    (f ≫ (Prestack.dgPoints _).ι ≫ fst _ _) ≫ Y.proj =
      (f ≫ Prestack.dgPoints.algebra _) ≫ toAnimated k :=
  have h : ((Prestack.dgPoints Y).ι ≫ fst _ _) ≫ Y.proj =
      Prestack.dgPoints.algebra Y ≫ toAnimated k :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2)
  (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) h).trans (Category.assoc _ _ _).symm)

omit hω hδ in
/-- Families of dg points of the tuples of points of the curve are equal when their dg algebras
agree and their tuples over an operation agree at vertices. -/
theorem tuplesDgPoints_hom_ext {f g : M ⟶ (Prestack.dgPoints (tuplesDeRham X ι) : SSet.{u + 1})}
    (h : f ≫ Prestack.dgPoints.algebra _ = g ≫ Prestack.dgPoints.algebra _)
    (h₀ : ∀ v : M _⦋0⦌, (((f ≫ (Prestack.dgPoints _).ι ≫ fst _ _) ≫ labelledTuples X hρ e) ≫
      tupleChains X).app _ v = (((g ≫ (Prestack.dgPoints _).ι ≫ fst _ _) ≫
        labelledTuples X hρ e) ≫ tupleChains X).app _ v) : f = g := by
  have := mono_labelledTuples X hρ e
  have h₁ (z : M ⟶ (tuplesDeRham X ι).points) : (z ≫ labelledTuples X hρ e) ≫
      (heckeTuples X).hom = lift (SSet.const (nerveEquiv.symm ρ)) (z ≫ (tuplesDeRham X ι).proj) :=
    (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((comp_lift _ _ _).trans (congrArg₂ lift (SSet.comp_const _ _) rfl)))
  have h₂ : ((f ≫ (Prestack.dgPoints _).ι ≫ fst _ _) ≫ labelledTuples X hρ e) ≫
      (heckeTuples X).hom = ((g ≫ (Prestack.dgPoints _).ι ≫ fst _ _) ≫ labelledTuples X hρ e) ≫
        (heckeTuples X).hom := by
    rw [h₁, h₁, comp_dgPoints_proj, comp_dgPoints_proj, h]
  exact dgPoints_hom_ext ((cancel_mono (labelledTuples X hρ e)).1
    ((isDiscreteLeftFibration_heckeTuples X).hom_ext h₂ fun v =>
      app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) v) (h₀ v))) h

/-- **A family of tuples of dg points** is determined by their dg algebras and the tuples at
vertices. -/
theorem comp_tuplePoint_eq {c : M ⟶ operationPoints ω ρ}
    {g : M ⟶ (Prestack.dgPoints (tuplesDeRham X ι) : SSet.{u + 1})}
    (h : c ≫ operationPoints.base ω δ ρ = g ≫ Prestack.dgPoints.algebra _)
    (h₀ : ∀ v : M _⦋0⦌, ((c ≫ pullback.snd _ _ ≫ τ) ≫ tupleChains X).app _ v =
      (((g ≫ (Prestack.dgPoints _).ι ≫ fst _ _) ≫ labelledTuples X hρ e) ≫
        tupleChains X).app _ v) : c ≫ tuplePoint hω hδ hρ e = g := by
  refine tuplesDgPoints_hom_ext hρ e ?_ fun v => Eq.trans ?_ (h₀ v)
  · rw [Category.assoc, tuplePoint_algebra, h]
  · rw [Category.assoc c, tuplePoint, dgPointFamily_points, Category.assoc c,
      labelledTupleAt_labelledTuples]

end

variable {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
  {x y : SubOperation HeckeActionOperad.toFinPtd σ} {f : x ⟶ y}
  (hx : ∀ i j, (outputSlot ((SubOperation.toOperation σ).obj x)).SameCluster i j)
  (hy : ∀ i j, (outputSlot ((SubOperation.toOperation σ).obj y)).SameCluster i j)
  (ex : Fin (outputSlot ((SubOperation.toOperation σ).obj x)).labels ≃ ι)
  (ey : Fin (outputSlot ((SubOperation.toOperation σ).obj y)).labels ≃ κ) {φ : κ → ι}
  (hφ : ∀ i, ex (outputSlotLabel ((SubOperation.toOperation σ).map f) i) = φ (ey i))

include hδ hφ

/-- Transport along a map of parts restricts the tuple along the map of labels. -/
theorem labelledTupleAt_target (t : PartTransport ω δ f) :
    t.target ≫ labelledTupleAt hω hy ey =
      labelledTupleAt hω hx ex ≫ Prestack.Hom.points (tuplesDiagonal X φ) := by
  have := mono_labelledTuples X hy ey
  have h := labelledTuples_transport X hx ex hy ((SubOperation.toOperation σ).map f)
    (labelledTupleAt hω hx ex) (t.path ≫ τ) (by
      rw [reassoc_of% t.ι₀_path, labelledTupleAt_labelledTuples]) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, ← LanglandsTheory.Hecke.partEdge_toOperation, Category.assoc, Category.assoc,
          hω]
        exact t.path_toOperation
      · rw [lift_snd, labelledTupleAt_proj hω hδ, Category.assoc, Category.assoc, hδ,
          ← Category.assoc,
          t.path_base, Category.assoc])
  refine (cancel_mono (labelledTuples X hy ey)).1 ?_
  rw [Category.assoc, Category.assoc, labelledTupleAt_labelledTuples, tuplesDiagonal_labelledTuples,
    ← reassoc_of% t.ι₁_path, h]
  exact congrArg (fun l => _ ≫ labelledTuples X hy l) (funext hφ)

/-- **Transport along a map of parts restricts the tuple**, as a dg point. -/
theorem tuplePoint_target (t : PartTransport ω δ f) :
    t.target ≫ tuplePoint hω hδ hy ey =
      tuplePoint hω hδ hx ex ≫ Prestack.dgPointsMap (tuplesDiagonal X φ) := by
  have h' : (labelledTupleAt hω hx ex ≫ Prestack.Hom.points (tuplesDiagonal X φ)) ≫
      (tuplesDeRham X κ).proj = (pullback.snd _ _ ≫ δ) ≫ toAnimated k := by
    rw [Category.assoc, Prestack.Hom.points_proj, labelledTupleAt_proj hω hδ]
  refine (Eq.trans (dgPoints_hom_ext ?_ ?_) (dgPointFamily_map _ _ _ _ h').symm)
  · rw [dgPointFamily_points, Category.assoc, tuplePoint, dgPointFamily_points,
      labelledTupleAt_target hω hδ hx hy ex ey hφ t]
  · rw [dgPointFamily_algebra, Category.assoc, tuplePoint_algebra]
    exact t.target_base

/-- **The tuple at the labels of a part is transport to the part followed by its tuple.** -/
theorem isTransportedMap_tuplePoint (hV : leftFibrations (lift ω δ)) :
    IsTransportedMap δ f (Prestack.dgPoints.algebra (tuplesDeRham X κ))
      (tuplePoint hω hδ hx ex ≫ Prestack.dgPointsMap (tuplesDiagonal X φ))
      (tuplePoint hω hδ hy ey) := by
  obtain ⟨t⟩ := exists_partTransport hV f
  refine ⟨t, fst _ _ ≫ tuplePoint hω hδ hx ex ≫ Prestack.dgPointsMap (tuplesDiagonal X φ), ?_,
    ι₀_fst_assoc _ _, (ι₁_fst_assoc _ _).trans (tuplePoint_target hω hδ hx hy ex ey hφ t).symm⟩
  rw [Category.assoc, Category.assoc, Prestack.dgPointsMap_algebra, tuplePoint_algebra]

end SatakeTheory

end
