import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors

/-!
# Points of the classifying stack that the trivial torsor does not reach

The points of a classifying stack over the ground field are the torsors.  So an edge from the
trivial torsor to another one over the field is a trivialisation.

## Main results

* `MainEquivalence.exists_isEmpty_edge`: a torsor without trivialisation gives a point that the
  trivial torsor does not reach.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry HopfAlgebra AffineTorsor
  SatakeTheory.DerivedFoundations

namespace MainEquivalence

/-- An equivalence joins only the images of vertices that are joined. -/
theorem nonempty_edge_of_isEquivalence {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F)
    {x x' : X _⦋0⦌} (f : SSet.Edge (F.app _ x) (F.app _ x')) : Nonempty (SSet.Edge x x') := by
  obtain ⟨hX, hY, -⟩ := id hF
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨m, -⟩ := (hoFunctor.map F).toFunctor.map_surjective
    (SSet.edgeClass f : (hoFunctor.map F).toFunctor.obj (Truncated.HomotopyCategory.mk x) ⟶
      (hoFunctor.map F).toFunctor.obj (Truncated.HomotopyCategory.mk x'))
  exact ⟨(TwoCells.exists_homMk_eq m).choose⟩

variable {k H : Type u} [Field k] [Algebra ℚ k] [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **A torsor without trivialisation is a point that the trivial torsor does not reach.** -/
theorem exists_isEmpty_edge (h : IsClassifyingStack k H η) (T : AffineTorsor k H k)
    (hT : T.IsLocallyTrivial) (hT' : IsEmpty (AffineTorsor.Hom (Algebra.ofId k k) (unit k H) T)) :
    ∃ z : Z.points _⦋0⦌, Z.proj.app _ z = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) ∧
      IsEmpty (SSet.Edge (η.left.app _ (trivialTorsor k H)) z) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have := SSet.quasicategory_of_innerFibration Z.proj
  obtain ⟨ψ, hψ⟩ := exists_torsorsMap_isClassifyingStack h
  have hE := isEquivalenceOver_torsors h ψ hψ
  let y : LocallyTrivialTorsor k H := ⟨CommAlgCat.of k k, T, hT⟩
  let w : (ClassicalPrestack.torsors k H).points _⦋0⦌ := ComposableArrows.mk₀ y
  have hw : Z.proj.app _ (ψ.left.app _ w) = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ψ) (op ⦋0⦌)) w).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  refine ⟨ψ.left.app _ w, hw, ⟨fun e => ?_⟩⟩
  obtain ⟨-, θ, h₀, h₁, -⟩ := hψ
  let v := (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H)).left.app _
    (trivialTorsor k H)
  let c : SSet.Edge (ψ.left.app _ v) (η.left.app _ (trivialTorsor k H)) :=
    MapEdge.component θ h₀ h₁ (trivialTorsor k H)
  have hv : Z.proj.app _ (ψ.left.app _ v) = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ψ) (op ⦋0⦌)) v).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hx : IsStronglyInitial (Z.proj.app _ (ψ.left.app _ v)) :=
    (congrArg IsStronglyInitial hv).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
  obtain ⟨j, hj, -⟩ := exists_edge_over Z.property (hv.trans hw.symm) (𝟙 _)
    (SSet.edgeClass c ≫ SSet.edgeClass e) (hx.hom_eq _ _)
  let P := ClassicalPrestack.torsors k H
  let b : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := P.pointsProjection.app _ v
  have hb : P.pointsProjection.app _ w = b := ComposableArrows.ext₀ rfl
  have hb' : Z.proj.app _ (ψ.left.app _ v) = (animatedAlgebras.ofAlgebraFunctor k).app _ b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ψ) (op ⦋0⦌)) v
  have hε : Z.proj.app _ j.edge = (animatedAlgebras.ofAlgebraFunctor k).app _
      ((nerve (CommAlgCat.{u} k) : SSet.{u + 1}).σ 0 b) := by
    rw [hj, hb', SSet.σ_naturality_apply]
  let f : SSet.Edge ((toClassicalPoints ψ).app _ v) ((toClassicalPoints ψ).app _ w) :=
    .mk ⟨(j.edge, (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).σ 0 b), hε⟩
      (Subtype.ext (Prod.ext j.src_eq (SSet.δ_comp_σ_succ_apply 0 b)))
      (Subtype.ext (Prod.ext j.tgt_eq ((SSet.δ_comp_σ_self_apply 0 b).trans hb.symm)))
  have hq : leftFibrations (classicalPointsProjection Z.obj) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) isPullback_classicalPoints h.1
  have := hq.innerFibration
  have := SSet.quasicategory_of_innerFibration (classicalPointsProjection Z.obj)
  have : Quasicategory P.points := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨g⟩ := nonempty_edge_of_isEquivalence hE.isEquivalence f
  exact hT'.false ((nerve.homEquiv g : v.obj 0 ⟶ w.obj 0).map.mapTrivialisation
    (trivialisation k H k))

end MainEquivalence
