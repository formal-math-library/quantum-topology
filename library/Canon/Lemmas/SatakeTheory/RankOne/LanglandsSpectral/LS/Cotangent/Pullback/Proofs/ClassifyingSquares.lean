import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.Proofs.SplitCospanLocality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Pullback.Proofs.NilpotentLifts

/-!
# Classifying stacks along families of pullback squares

Let a family of squares of connective dg algebras over semifree algebras keep flat maps flat and
give pushouts on `H₀`, be pullbacks of sets along a left leg that is surjective and has nilpotent
kernel on `H₀`, with apex and base nilpotent thickenings of the parameter.  If both legs reflect
the image of the atlas of a classifying stack of a smooth group, the stack is local along the
squares.

## Main results

* `LanglandsSpectral.isLocalAlong_member_of_isClassifyingStack`: the locality.
* `LanglandsSpectral.isLocalAlong_of_existsUnique`: corepresented left fibrations along one square.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration
open CommDGAlgCat DerivedGeometry SatakeTheory.RankOne.DerivedGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- A square of algebras, as a functor, is the cone of its maps. -/
theorem exists_isHomologyBijective_pullbackCone (D : WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k)
    (w : D.map (WithInitial.homTo WalkingCospan.left) ≫
        D.map (WithInitial.incl.map WalkingCospan.Hom.inl) =
      D.map (WithInitial.homTo WalkingCospan.right) ≫
        D.map (WithInitial.incl.map WalkingCospan.Hom.inr)) :
    ∃ α : D ⟶ coneFunctor (PullbackCone.mk _ _ w), ∀ l, IsHomologyBijective (α.app l) := by
  let β : WithInitial.incl ⋙ D ≅ cospan (D.map (WithInitial.incl.map WalkingCospan.Hom.inl))
      (D.map (WithInitial.incl.map WalkingCospan.Hom.inr)) := diagramIsoCospan _
  let app : ∀ l, D.obj l ⟶ (coneFunctor (PullbackCone.mk _ _ w)).obj l := fun l =>
    match l with
    | WithInitial.star => 𝟙 _
    | WithInitial.of j => β.hom.app j
  refine ⟨{ app := app, naturality := ?_ }, ?_⟩
  · intro x y f
    match x, y, f with
    | WithInitial.star, WithInitial.star, _ =>
      exact (Category.comp_id _).trans ((D.map_id _).trans (Category.id_comp _).symm)
    | WithInitial.star, WithInitial.of j, f =>
      rw [WithInitial.starInitial.hom_ext f (WithInitial.homTo j)]
      refine Eq.trans ?_ (Category.id_comp _).symm
      match j with
      | WalkingCospan.left => exact Category.comp_id _
      | WalkingCospan.right => exact Category.comp_id _
      | WalkingCospan.one =>
        refine (Category.comp_id _).trans ?_
        refine Eq.trans ?_ (PullbackCone.condition_one (PullbackCone.mk _ _ w)).symm
        exact (congrArg D.map (WithInitial.starInitial.hom_ext _ _)).trans (D.map_comp _ _)
    | WithInitial.of i, WithInitial.of j, f =>
      exact β.hom.naturality f
  · intro l
    match l with
    | WithInitial.star => exact isHomologyBijective_id _
    | WithInitial.of j =>
      match j with
      | WalkingCospan.left => exact isHomologyBijective_id _
      | WalkingCospan.right => exact isHomologyBijective_id _
      | WalkingCospan.one => exact isHomologyBijective_id _

/-- **Corepresented left fibrations are local along a pullback square along a surjection.** -/
theorem isLocalAlong_of_existsUnique (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X : Over (animatedAlgebras k : SSet.{u + 1})} (hX : leftFibrations X.hom) {v : X.left _⦋0⦌}
    (hv : IsStronglyInitial v) (D : WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k)
    (hD : ∀ l, ∀ i < 0, (D.obj l).obj.deg i = ⊥)
    (hpb : ∀ x y, (D.map (WithInitial.incl.map WalkingCospan.Hom.inl)).hom.toAlgHom x =
        (D.map (WithInitial.incl.map WalkingCospan.Hom.inr)).hom.toAlgHom y →
      ∃! z, (D.map (WithInitial.homTo WalkingCospan.left)).hom.toAlgHom z = x ∧
        (D.map (WithInitial.homTo WalkingCospan.right)).hom.toAlgHom z = y)
    (hsurj : Function.Surjective
      (D.map (WithInitial.incl.map WalkingCospan.Hom.inl)).hom.toAlgHom) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan)) rfl :
        Over.mk (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan) ≫ resolvedDiagram D) ⟶
          Over.mk (resolvedDiagram D)) X := by
  have w : D.map (WithInitial.homTo WalkingCospan.left) ≫
        D.map (WithInitial.incl.map WalkingCospan.Hom.inl) =
      D.map (WithInitial.homTo WalkingCospan.right) ≫
        D.map (WithInitial.incl.map WalkingCospan.Hom.inr) := by
    rw [← D.map_comp, ← D.map_comp]
    exact congrArg D.map (WithInitial.starInitial.hom_ext _ _)
  obtain ⟨α, hα⟩ := exists_isHomologyBijective_pullbackCone D w
  refine (isLocalAlong_resolvedDiagram_iff α hD ?_ hα hX).2
    (isLocalAlong_surjectiveSquare_of_isStronglyInitial w hpb (hD _) (hD _) (hD _) (hD _) hsurj hT
      hX hv)
  intro l
  match l with
  | WithInitial.star => exact hD _
  | WithInitial.of WalkingCospan.left => exact hD _
  | WithInitial.of WalkingCospan.right => exact hD _
  | WithInitial.of WalkingCospan.one => exact hD _

/-- **A classifying stack is local along a family of pullback squares** whose legs reflect the
image of its atlas. -/
theorem isLocalAlong_member_of_isClassifyingStack {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} {η : classifyingPoints k H ⟶ W}
    (hη : IsUniversalMapTo IsDerivedStack η)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget W.left) ≫
        arrowSource W.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
    {S₀ : StrictSemifree k}
    (C : Under S₀ ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k))
    (ε : underInclusion S₀ ⟶ C.flip.obj WithInitial.star)
    (hconn : ∀ l (c : Under S₀), ∀ i < 0, ((C.flip.obj l).obj c).obj.deg i = ⊥)
    (hpush : ∀ l {c c' : Under S₀} (f : c ⟶ c'), IsFlatMap f.right.hom →
      IsPushout (zeroRingMap ((levelUnit ε l).app c)) (zeroRingMap f.right.hom)
        (zeroRingMap ((C.flip.obj l).map f)) (zeroRingMap ((levelUnit ε l).app c')))
    (hflat : ∀ l {c c' : Under S₀} (f : c ⟶ c'),
      IsFlatMap f.right.hom → IsFlatMap ((C.flip.obj l).map f))
    (hl : ∀ (T : Under S₀) (l : WithInitial WalkingCospan),
      l = WithInitial.star ∨ l = WithInitial.of WalkingCospan.one →
        ∃ π : ((C.flip.obj l).obj T).homologyZero →+* T.right.obj.homologyZero,
          π.comp (homologyZeroMap ((levelUnit ε l).app T)) = RingHom.id _ ∧
            IsNilpotent (RingHom.ker π))
    (hpb : ∀ T x y, ((C.obj T).map (WithInitial.incl.map WalkingCospan.Hom.inl)).hom.toAlgHom x =
        ((C.obj T).map (WithInitial.incl.map WalkingCospan.Hom.inr)).hom.toAlgHom y →
      ∃! z, ((C.obj T).map (WithInitial.homTo WalkingCospan.left)).hom.toAlgHom z = x ∧
        ((C.obj T).map (WithInitial.homTo WalkingCospan.right)).hom.toAlgHom z = y)
    (hsurj : ∀ T, Function.Surjective
      ((C.obj T).map (WithInitial.incl.map WalkingCospan.Hom.inl)).hom.toAlgHom)
    (hzero : ∀ T, Function.Surjective
        (homologyZeroMap ((C.obj T).map (WithInitial.incl.map WalkingCospan.Hom.inl))) ∧
      IsNilpotent (RingHom.ker
        (homologyZeroMap ((C.obj T).map (WithInitial.incl.map WalkingCospan.Hom.inl)))))
    (hrefl : ∀ T {j j' : WalkingCospan} (g : j ⟶ j') {x z : W.left _⦋0⦌} (d : Edge x z),
      W.hom.app _ d.edge = (resolutionEdge ((C.obj T).map (WithInitial.incl.map g))).edge →
        z ∈ Set.range ((torsorAtlas η).left.app (op ⦋0⦌)) →
          x ∈ Set.range ((torsorAtlas η).left.app (op ⦋0⦌)))
    (T : Under S₀) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan)) rfl :
        Over.mk (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan) ≫ resolvedDiagram (C.obj T))
          ⟶
          Over.mk (resolvedDiagram (C.obj T))) W := by
  have := animatedAlgebras.quasicategory k
  have hW := hη.1
  have hE := rlp_slice_torsorVertex _ η hη.1 (isStronglyInitial_ofAlgebraFunctor_ground k)
  have hp : leftFibrations (torsorAtlas η).left :=
    have := hη.1.innerFibration
    have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
    leftFibrations_sliceEnd _
  obtain ⟨w, hw, -⟩ := exists_isStronglyInitial_torsorIntersection η hW hloop
  refine isLocalAlong_member_of_atlas hT C ε hconn hpush hflat WalkingCospan.one hl
    (torsorAtlas η) hη.2.1 hp hE (mem_locallyIn_range_torsorAtlas hT hη)
    (fun U => isLocalAlong_of_existsUnique hT (leftFibrations_torsorIntersection η hW) hw (C.obj U)
      (fun l => hconn l U) (hpb U) (hsurj U))
    (fun U y hy => ?_) (fun U y hy v => ?_) T
  · obtain ⟨e, he⟩ := exists_lift_cospanDiagram_of_inl hW hp hE (WithInitial.incl ⋙ C.obj U)
      (fun r hr => exists_edge_to_torsorIntersection_of_surjective (hconn _ U) (hconn _ U)
        (hzero U).1 (hzero U).2 H η hT hW hloop r hr)
      (Over.homMk y.left (Over.w y)) hy
    exact ⟨Over.homMk e.left (Over.w e), Over.OverMorphism.ext (congrArg CommaMorphism.left he :)⟩
  · obtain ⟨⟨j⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
    have hedge : ∀ {i : WalkingCospan} (g : i ⟶ WalkingCospan.one),
        y.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj i)) ∈
          Set.range ((torsorAtlas η).left.app (op ⦋0⦌)) := fun {i} g =>
      hrefl U g ((nerve.edgeMk (AsSmall.up.map g)).map y.left)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w y) _) _).trans
          (resolvedDiagram_edge (WithInitial.incl ⋙ C.obj U) g)) hy
    match j with
    | WalkingCospan.left => exact hedge WalkingCospan.Hom.inl
    | WalkingCospan.right => exact hedge WalkingCospan.Hom.inr
    | WalkingCospan.one => exact hy

end SatakeTheory.RankOne.LanglandsSpectral

end
