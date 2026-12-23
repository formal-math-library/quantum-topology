import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.SatakeTheory.DisjointAction.DisjointPoints
import Canon.Lemmas.SatakeTheory.DisjointAction.LocusIso
import Canon.Lemmas.SatakeTheory.DisjointAction.Points

/-!
# The disjoint locus before dg algebras

Whether a dg point over an operation lies over the disjoint locus depends on its point over an
animated algebra alone.  These points are kept by all edges, and along an edge that changes neither
the output nor the algebra the condition on its target implies that on its source.

## Main definitions and results

* `SatakeTheory.animatedLocus χ hχ P`: the points over animated algebras of the disjoint locus.
* `SatakeTheory.animatedLocus.mem_of_edge`, `SatakeTheory.animatedLocus.mem_of_push`: the condition
  along an edge.
* `SatakeTheory.mem_animatedLocus_iff`: the condition on a dg point.
* `SatakeTheory.leftFibrations_animatedLocus`, `SatakeTheory.leftFibrations_disjointLocus`: these points
  and the dg points over the disjoint locus form left fibrations.
* `SatakeTheory.innerFibration_disjointFamily_proj`: the sheaves on them form an inner fibration.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (P : HeckeActionOperad.{u + 1})

/-- The points over operations under `P` and animated algebras. -/
abbrev animatedUnderPoints : SSet.{u + 1} :=
  pullback (nerveMap (operationImage (Under.forget P) HeckeActionOperad.toFinPtd))
    (globalAutomorphicPoints.toOperation χ hχ)

/-- Those over the disjoint locus. -/
def animatedLocus : Set ((animatedUnderPoints χ hχ P) _⦋0⦌) :=
  {v | IsOverDisjointLocus
    ((pullback.snd _ _ ≫ globalAutomorphicPoints.toChains χ hχ :
      animatedUnderPoints χ hχ P ⟶ _).app _ v : ComposableArrows (HeckeChain χ hχ) 0).left
    ((pullback.fst _ _ : animatedUnderPoints χ hχ P ⟶ _).app _ v :
      ComposableArrows (UnderOperation P) 0).left}

variable {χ hχ P}

/-- The chains of a simplex of animated points, over their operations and algebras. -/
theorem animatedUnderPoints_toBase {d : SimplexCategoryᵒᵖ}
    (x : (animatedUnderPoints χ hχ P).obj d) :
    let c : ComposableArrows (HeckeChain χ hχ) _ := (pullback.snd _ _ ≫
      globalAutomorphicPoints.toChains χ hχ : animatedUnderPoints χ hχ P ⟶ _).app d x
    c ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _ =
        ((pullback.fst _ _ : animatedUnderPoints χ hχ P ⟶ _).app d x :
          ComposableArrows (UnderOperation P) _) ⋙ operationImage _ _ ∧
      c ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _ =
        (animatedAlgebras.reducedPiZero k).app d ((pullback.snd _ _ ≫
          globalAutomorphicPoints.toAlgebras χ hχ : animatedUnderPoints χ hχ P ⟶ _).app d x) := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (operationImage (Under.forget P) HeckeActionOperad.toFinPtd))
    (g := globalAutomorphicPoints.toOperation χ hχ)) d) x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) d)
    ((pullback.snd _ _ : animatedUnderPoints χ hχ P ⟶ (globalAutomorphicPoints χ hχ).left).app _ x)
  exact ⟨(congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
      z ⋙ CategoryTheory.Prod.fst _ _) h₂).symm.trans h₁.symm,
    (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
      z ⋙ CategoryTheory.Prod.snd _ _) h₂).symm⟩

/-- **The disjoint locus is kept by all edges** of points over animated algebras. -/
theorem animatedLocus.mem_of_edge {v w : (animatedUnderPoints χ hχ P) _⦋0⦌} (e : SSet.Edge v w)
    (hv : v ∈ animatedLocus χ hχ P) : w ∈ animatedLocus χ hχ P :=
  IsOverDisjointLocus.of_edge e (animatedUnderPoints_toBase e.edge).1 hv

/-- The morphism of a degenerate edge is an isomorphism. -/
theorem isIso_of_degenerate {C : Type*} [Category* C] {F : ComposableArrows C 1}
    {t : (nerve C) _⦋0⦌} (h : F = (nerve C).σ 0 t) : IsIso F.hom := by
  subst h
  let t : ComposableArrows C 0 := t
  change IsIso (t.map (𝟙 _))
  rw [t.map_id]
  infer_instance

/-- It is reflected by the edges that change neither the output nor the algebra. -/
theorem animatedLocus.mem_of_push {ρ σ : UnderOperation P} (f : ρ ⟶ σ) (hf : IsIso f.post)
    (e : (animatedUnderPoints χ hχ P) _⦋1⦌)
    (he : (pullback.fst _ _ : animatedUnderPoints χ hχ P ⟶ _).app _ e = ComposableArrows.mk₁ f)
    (hR : ∃ R, (pullback.snd _ _ ≫ globalAutomorphicPoints.toAlgebras χ hχ :
      animatedUnderPoints χ hχ P ⟶ _).app _ e = (animatedAlgebras k).σ 0 R)
    (h : (animatedUnderPoints χ hχ P).δ 0 e ∈ animatedLocus χ hχ P) :
    (animatedUnderPoints χ hχ P).δ 1 e ∈ animatedLocus χ hχ P := by
  obtain ⟨R, hR⟩ := hR
  refine IsOverDisjointLocus.of_edge_tgt (SSet.Edge.mk' e) (animatedUnderPoints_toBase e).1
    ((congrArg (fun z : ComposableArrows (UnderOperation P) 1 => IsIso z.hom.post) he).mpr hf)
    (isIso_of_degenerate ((animatedUnderPoints_toBase e).2.trans
      ((congrArg ((animatedAlgebras.reducedPiZero k).app _) hR).trans
        (SSet.σ_naturality_apply (animatedAlgebras.reducedPiZero k) 0 R)))) h

/-- **A dg point lies over the disjoint locus when its point over an animated algebra does.** -/
theorem mem_animatedLocus_iff (v : (underPoints χ hχ P) _⦋0⦌) :
    (DisjointAction.beforeChange (operationImage _ _) (globalAutomorphicPoints.toOperation χ hχ)
        (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ v ∈ animatedLocus χ hχ P ↔
      AreColoursDisjoint (underPoints.chain v) (underPoints.colours v) := by
  let t : underPoints χ hχ P ⟶ animatedUnderPoints χ hχ P := DisjointAction.beforeChange _ _ _ _
  have h₁ : t ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have h₂ : t ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.fst _ _ := pullback.lift_snd _ _ _
  have h : t.app _ v ∈ animatedLocus χ hχ P ↔
      IsOverDisjointLocus (underPoints.chain v) (underPoints.operation v) :=
    iff_of_eq (congrArg₂ IsOverDisjointLocus
      (congrArg (fun r : underPoints χ hχ P ⟶ _ => ((r ≫ globalAutomorphicPoints.toChains χ hχ).app
        _ v : ComposableArrows (HeckeChain χ hχ) 0).left) h₂)
      (congrArg (fun r : underPoints χ hχ P ⟶ _ =>
        (r.app _ v : ComposableArrows (UnderOperation P) 0).left) h₁))
  exact h.trans ⟨fun h => h.2, fun h => ⟨underPoints.toBase_chain v, h⟩⟩

section

variable (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hG

/-- **The points over animated algebras of the disjoint locus form a left fibration** over the
operations and the algebras. -/
theorem leftFibrations_animatedLocus :
    SSet.leftFibrations (lift
      (DisjointAction.restrictedPoints.toOperation (operationImage _ _)
        (globalAutomorphicPoints.toOperation χ hχ) (animatedLocus χ hχ P))
      (DisjointAction.restrictedPoints.toWhole (operationImage _ _)
        (globalAutomorphicPoints.toOperation χ hχ) (animatedLocus χ hχ P) ≫
          globalAutomorphicPoints.toAlgebras χ hχ)) := by
  have h := MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (IsPullback.of_hasPullback (reducedHeckeChains (k := k))
      (nerveMap (HeckeChain.toBase χ hχ))).flip hG
  rw [Category.assoc]
  refine DisjointAction.leftFibrations_restrict _ ?_ _ fun _ _ e => animatedLocus.mem_of_edge e
  exact (CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _) :
    lift (globalAutomorphicPoints.toOperation χ hχ) (globalAutomorphicPoints.toAlgebras χ hχ) =
      (globalAutomorphicPoints χ hχ).hom) ▸ h

/-- **The points over the disjoint locus form a left fibration** over operations and algebras. -/
theorem leftFibrations_disjointLocus :
    SSet.leftFibrations (lift (disjointLocus.toOperation χ hχ P)
      (disjointLocus.toPoint χ hχ P ≫ pullback.snd _ _)) := by
  rw [Category.assoc]
  exact DisjointAction.leftFibrations_restrict _
    (LanglandsSpectral.leftFibrations_globalOperations χ hχ hG) _ fun v w e hv =>
      (mem_animatedLocus_iff w).1 (animatedLocus.mem_of_edge
        (e.map (DisjointAction.beforeChange _ _ _ _)) ((mem_animatedLocus_iff v).2 hv))

/-- **The sheaves over the disjoint locus form an inner fibration** over the operators under `P`. -/
theorem innerFibration_disjointFamily_proj [CharZero k] :
    SSet.InnerFibration (disjointFamily.proj χ hχ P) :=
  have := quasicategory_dgAlgebra k
  LanglandsSpectral.innerFibration_proj_of_leftFibration _ _ (leftFibrations_disjointLocus hG)
    (isCoCartesianFibration_moduleFamilyProj k)
    (LanglandsSpectral.hasPartitionExtensions_moduleFamilyProj k)

end

end SatakeTheory
