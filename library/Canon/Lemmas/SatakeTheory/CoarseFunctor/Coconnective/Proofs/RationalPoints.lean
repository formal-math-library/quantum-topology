import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.TupleTransport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ConstantTuples
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.BasePoint
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleParts

/-!
# Points of the de Rham prestack of a scheme over the ground field

A map from the point to the de Rham prestack of a scheme over a field comes from a rational point of
the scheme.  So it is the tuple of a point of any prestack together with a constant tuple.

## Main results

* `SatakeTheory.CoarseFunctor.exists_withConstant_tuplePart`: tuples of points.
* `SatakeTheory.CoarseFunctor.exists_withConstant_entryPoint`: single points.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (point toPoint)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Maps to a prestack whose points lift uniquely from the start agree if they agree on points. -/
theorem hom_ext_of_isDiscrete {k : Type u} [CommRing k] {Y Z : Prestack k}
    (hZ : IsDiscreteLeftFibration Z.proj) {f g : Y ⟶ Z}
    (h : ∀ v, (Prestack.Hom.points f).app (op ⦋0⦌) v = (Prestack.Hom.points g).app (op ⦋0⦌) v) :
    f = g := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun y => hZ.eq_of_app_eq (n := d.unop.len) ?_ ?_)))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Prestack.Hom.points_proj f).trans (Prestack.Hom.points_proj g).symm) d) y
  · exact (vertexOf_app (n := d) (Prestack.Hom.points f) y 0).trans
      ((h _).trans (vertexOf_app (n := d) (Prestack.Hom.points g) y 0).symm)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}

/-- **Points of the tuples over the ground field** are constant tuples. -/
theorem exists_withConstant_tuplePart (z : point k ⟶ tuplesDeRham X ι) :
    ∃ p : ι → (testScheme (CommAlgCat.of k k) ⟶ X), ∀ B : ClassicalPrestack k,
      deRhamMap (withConstant p B) ≫ Tori.tuplePart B ι = toPoint _ ≫ z := by
  obtain ⟨x, hx⟩ := Tori.exists_rationalTuple z
  refine ⟨fun i => Over.mkIdTerminal.from _ ≫ x i, fun B =>
    hom_ext_of_isDiscrete (isDiscreteLeftFibration_nerveElements _ _) fun v =>
      Eq.trans ?_ (hx _).symm⟩
  let F := tupleFunctor X ι
  let r := animatedAlgebras.reducedPiZero k
  let T (R : CommAlgCat.{u} k) : F.Elements := ⟨R, ⟨fun i => Over.mkIdTerminal.from _ ≫ x i⟩⟩
  have h₀ : B.p.obj ((v.1.1 : ComposableArrows B.obj 0).obj 0) =
      (r.app _ v.1.2 : ComposableArrows (CommAlgCat.{u} k) 0).obj 0 :=
    congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 0 => c.obj 0) v.2
  refine elementsOver_ext _ ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj
      (deRhamMap (withConstant _ B) ≫ Tori.tuplePart B ι)) (op ⦋0⦌)) v).trans
        (fst_elementsOverMk (F := F) r _ _).symm
  · refine Eq.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app (stackTuples_chains X ι)
      (op ⦋0⦌)) _).trans (ComposableArrows.ext₀ (C := F.Elements) ?_))
        (snd_elementsOverMk (F := F) r _ _).symm
    have h₁ : (⟨B.p.obj ((v.1.1 : ComposableArrows B.obj 0).obj 0),
        ⟨groundTuple (fun i => Over.mkIdTerminal.from _ ≫ x i) _⟩⟩ : F.Elements) =
          T (B.p.obj ((v.1.1 : ComposableArrows B.obj 0).obj 0)) :=
      congrArg (Sigma.mk _) (congrArg ULift.up (funext fun i =>
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x i) (Over.mkIdTerminal.hom_ext _ _))))
    refine h₁.trans ((congrArg T h₀).trans (congrArg (Sigma.mk _) (Eq.symm ?_)))
    exact (congrArg (fun f => F.map f _) (CategoryTheory.Functor.map_id _ _)).trans
      (CategoryTheory.Functor.map_id_apply _ _ _)

/-- **Points of the de Rham prestack of a scheme over the ground field** are rational points. -/
theorem exists_withConstant_entryPoint [CharZero k] [Unique ι] (x : point k ⟶ schemeDeRham X) :
    ∃ (z : point k ⟶ tuplesDeRham X ι) (p : ι → (testScheme (CommAlgCat.of k k) ⟶ X)),
      (∀ j, z ≫ Tori.entryPoint X j = x) ∧ ∀ B : ClassicalPrestack k,
        deRhamMap (withConstant p B) ≫ Tori.tuplePart B ι = toPoint _ ≫ z := by
  let z : point k ⟶ tuplesDeRham X ι :=
    x ≫ deRhamMap (CrystalPoint.constantTuple X ι) ≫ stackTuples X ι
  obtain ⟨p, hp⟩ := exists_withConstant_tuplePart z
  have h (j) : deRhamMap (CrystalPoint.constantTuple X ι) ≫ deRhamMap (Tori.tupleEntry X j) =
      𝟙 _ := (Hecke.deRhamMap_comp _ _).symm.trans rfl
  exact ⟨z, p, fun j => (Category.assoc _ _ _).trans ((congrArg (x ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Tori.stackTuples_entryPoint X j)).trans
      (h j)))).trans (Category.comp_id x)), hp⟩

end SatakeTheory.CoarseFunctor

end
