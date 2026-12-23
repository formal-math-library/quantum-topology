import Canon.Lemmas.DerivedGeometry.AffineStack.EtaleDescent
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.FlatDescent.DescentCones

/-!
# Affine prestacks take finite products of algebras to products

A diagram of semifree algebras on finitely many points with an initial object adjoined, whose maps
out of the initial object exhibit its homology as the product of those at the points, is a limit
cone, so the points of an affine prestack over a finite product are the families of points over
the factors.

## Main results

* `DerivedGeometry.isLimitCone_algebra_product`;
* `DerivedGeometry.Prestack.preservesFiniteProductsOfPoints_spec`;
* `DerivedGeometry.Prestack.isDerivedStack_spec`: affine prestacks are derived stacks.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory Opposite InfinityCat CoherentNerve
  InfinityCat.ConeCylinder

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A finite product of semifree algebras is a limit cone.** -/
theorem isLimitCone_algebra_product {Q : Type (u + 1)} [Category.{u + 1} Q] {P₀ : Type u}
    [Category.{u} P₀] [Finite P₀] (hP : IsDiscreteCategory P₀) (e' : Q ⥤ P₀) (u' : P₀ ⥤ Q)
    (h : e' ⋙ u' = 𝟭 Q) (X : nerve (WithInitial Q) ⟶ DGAlgebra k)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : X.app (op ⦋0⦌) (nerveEquiv.symm WithInitial.star) = algebraVertex R)
    (T : P₀ → {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : ∀ p, R.1 ⟶ (T p).1)
    (hX : ∀ p, X.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (WithInitial.starInitial.to (WithInitial.of (u'.obj p)))) =
      (algebraEdge (φ p)).edge)
    (hφ : ∀ n, Function.Bijective fun c p => CommDGAlgCat.homologyModuleMap (φ p) n c) :
    ConeCylinder.IsLimitCone (stdSimplex.isTerminalObj₀.from (DGAlgebra k)) X := by
  let D := unitDiagram X (WithInitial.map u')
  refine isLimitCone_of_unitDiagram e' u' h X
    (D.isQuasiIsoAtVertices_apexConeMap_of_product (fun n => ?_) hP fun p => ?_)
  · have hv : R = (D.pair .star).alg :=
      (congrArg (fun v : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩)
        (hR.symm.trans (congrArg (X.app (op ⦋0⦌))
          (ComposableArrows.ext₀ (F := nerveEquiv.symm WithInitial.star)
            (G := ComposableArrows.mk₀ WithInitial.star ⋙ WithInitial.map u') rfl)))).trans
        (unitDiagram.obj_app_comp (c := X) (w := WithInitial.map u')
          (ComposableArrows.mk₀ WithInitial.star) ⟨0⟩)
    refine bijective_pi_of_algebraEdge_eq (congrArg algebraVertex hv) (fun p => ?_) n (hφ n)
    refine ((hX p).symm.trans (congrArg (X.app (op ⦋1⦌)) (mk₁_toPoint_map u' p).symm)).trans ?_
    have h₁ := D.toAlgebra_simplex_mk₁ (ModuleDiagram.toPoint p)
    rw [unitDiagram.simplex_eq] at h₁
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (unitSection_algebra k) (op ⦋1⦌))
      _).symm.trans h₁
  · rw [unitDiagram.simplex_eq]
    exact isCoCartesianEdge_unitSection _

namespace Prestack

open _root_.DerivedGeometry.Prestack

/-- **An affine prestack takes finite products of algebras to products of points.** -/
theorem preservesFiniteProductsOfPoints_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    PreservesFiniteProductsOfPoints (Spec A).1 := by
  intro n F hF
  have := quasicategory_dgAlgebra k
  obtain ⟨R, T, φ, Y, hR, hφY, hφ, hYF⟩ := exists_product_of_animated hT hF
  let Q := (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ
  let e' : Q ⥤ Discrete (ULift.{u} (Fin n)) :=
    (Discrete.opposite _).functor ⋙ Discrete.functor fun t => ⟨⟨t.down⟩⟩
  let u' : Discrete (ULift.{u} (Fin n)) ⥤ Q := Discrete.functor fun p => op ⟨⟨p.down⟩⟩
  have h : e' ⋙ u' = 𝟭 Q := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  refine isLocalAlong_spec_of_areNaturallyEquivalent hT A (productShapeIso n) hYF _ ?_
    (isLimitCone_algebra_product (P₀ := Discrete (ULift.{u} (Fin n)))
      ⟨fun f => Discrete.ext (Discrete.eq_of_hom f), fun _ _ => inferInstance⟩ e' u' h
      ((productShapeIso n).hom ≫ Y) R ?_ (fun p => T p.as.down) (fun p => φ p.as.down) (fun p => ?_)
      fun d => ?_)
  · have hincl : WithInitial.incl ⋙ (WithTerminal.opEquiv _).inverse =
        (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op :=
      CategoryTheory.Functor.ext (fun _ => rfl) fun x y _ => by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        exact Quiver.Hom.unop_inj (@Subsingleton.elim (y ⟶ x) inferInstance _ _)
    exact congrArg nerveMap hincl
  · exact (congrArg (Y.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hR
  · refine (congrArg (Y.app (op ⦋1⦌)) (?_ : _ = productEdge p.as.down)).trans (hφY p.as.down)
    exact ComposableArrows.ext₁ rfl rfl
      (Quiver.Hom.unop_inj (WithTerminal.starTerminal.hom_ext _ _))
  · refine ⟨fun a b hab => (hφ d).1 (funext fun i => congrFun hab ⟨⟨i⟩⟩), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (hφ d).2 fun i => z ⟨⟨i⟩⟩
    exact ⟨c, funext fun p => congrFun hc p.as.down⟩

/-- **Affine prestacks are derived stacks.** -/
theorem isDerivedStack_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) : IsDerivedStack (Spec A).1 :=
  ⟨(Spec A).2, preservesFiniteProductsOfPoints_spec hT A, hasEtaleDescent_spec hT A⟩

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

end
