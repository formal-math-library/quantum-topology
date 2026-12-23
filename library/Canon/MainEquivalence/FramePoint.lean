import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.MainEquivalence.RationalFrame
import Canon.MainEquivalence.RationalPoint

/-!
# Rational frames on two charts

Let `X` be a smooth projective curve with a covering by two charts.  A bundle on `X` is given by its
restrictions to the charts, which are torsors of algebras.  A point of the restriction to the
overlap over the field of rational functions gives a rational frame of the bundle.

## Main definitions

* `HopfAlgebra.AffineTorsor.specPoint`: the points of the torsor of an algebra.
* `ClassicalLanglands.FunctionField.ofOverlap`: functions on the overlap as rational functions.
* `ClassicalLanglands.RationalFrame.ofPoint`: the rational frame of a rational point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  Opposite TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsStatement (hopfGroup)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace HopfAlgebra.AffineTorsor

variable {k H B A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]
  (P : AffineTorsor k H B)

/-- The point of a torsor given by a map of its algebra. -/
def specPoint (f : P →ₐ[k] A) : (Spec (.of A)).asOver (Spec (.of k)) ⟶ P.torsor.tot :=
  algHomEquivSpec f

/-- The image of a point in the base. -/
theorem specPoint_proj (f : P →ₐ[k] A) :
    P.specPoint f ≫ P.torsor.proj = algHomEquivSpec (f.comp (IsScalarTower.toAlgHom k B P)) :=
  (algHomEquivSpec_comp _ _).symm

/-- The translate of a point by a point of the group. -/
theorem lift_specPoint_act (f : P →ₐ[k] A) (g : Points k H A) :
    lift (P.specPoint f) (algHomEquivSpec g.val.ofConv) ≫ P.torsor.act = P.specPoint (P.act f g) :=
  SchemeTorsor.lift_specAct P.isAlgebraCoaction f g.val

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The functions on the overlap of two charts as rational functions. -/
def FunctionField.ofOverlap (C : TwoChartCover X.hom) :
    k ⊗[k] C.toTwoChartCurve.A →ₐ[k] FunctionField X :=
  haveI := CurveBridge.isIntegral X.hom
  haveI := C.nonempty_inf
  let f : C.toTwoChartCurve.A →ₐ[k] FunctionField X :=
    { (X.left.germToFunctionField (C.U₀ ⊓ C.U₁)).hom with
      commutes' := CurveBridge.germToFunctionField_constants X.hom _ }
  f.comp (Algebra.TensorProduct.lid k _).toAlgHom

variable (X) in
/-- The generic point as the spectrum of the rational functions. -/
def genericToSpec : genericOver X ⟶ (Spec (.of (FunctionField X))).asOver (Spec (.of k)) :=
  haveI := CurveBridge.isIntegral X.hom
  Over.homMk (𝟙 _) ((Category.id_comp _).trans (fromSpecStalk_hom X _).symm)

/-- The generic point lies on the overlap of two charts. -/
theorem genericToSpec_ofOverlap (C : TwoChartCover X.hom) :
    genericToSpec X ≫ algHomEquivSpec (FunctionField.ofOverlap C) ≫
      algHomEquivSpec ((C.toTwoChartCurve.res₀ k).restrictScalars k) ≫ C.chart₀ k ≫ fst _ _ =
        genericMap X := by
  have := CurveBridge.isIntegral X.hom
  have := C.nonempty_inf
  have hη : genericPoint X.left ∈ C.U₀ := ((genericPoint_spec X.left).mem_open_set_iff C.U₀.2).2
    ⟨C.nonempty_inf.some.1, trivial, C.nonempty_inf.some.2.1⟩
  refine Over.OverMorphism.ext (Eq.trans ?_ (C.isAffineOpen₀.fromSpecStalk_eq_fromSpecStalk hη))
  rw [TwoChartCover.chart₀, prodChart_fst, ← Category.assoc (algHomEquivSpec _),
    ← algHomEquivSpec_comp, ← Category.assoc (algHomEquivSpec _), ← algHomEquivSpec_comp]
  refine (Category.id_comp _).trans (congrArg (fun f => Spec.map f ≫ C.isAffineOpen₀.fromSpec) ?_)
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  refine (congrArg (X.left.germToFunctionField (C.U₀ ⊓ C.U₁))
    (one_smul k (C.toTwoChartCurve.i₀ a))).trans ?_
  exact X.left.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ a

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Maps to the product of the curve with a point are determined by the map to the curve. -/
theorem hom_ext_fst {Y : Over (Spec (CommRingCat.of k))}
    {f g : Y ⟶ X ⊗ (algSpec (.of k)).obj (op (.of k k))} (h : f ≫ fst _ _ = g ≫ fst _ _) :
    f = g := by
  have key (f : Y ⟶ (algSpec (.of k)).obj (op (.of k k))) : f.left = Y.hom :=
    ((congrArg (f.left ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)).symm.trans (Over.w f)
  exact CartesianMonoidalCategory.hom_ext _ _ h
    (Over.OverMorphism.ext ((key _).trans (key _).symm))

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {C : TwoChartCover X.hom}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- The rational frame of a bundle given by a rational point of its restriction to two charts. -/
def RationalFrame.ofPoint (B : Restriction C ⟨.of k k, T⟩)
    (s : B.family.RationalPoint (FunctionField.ofOverlap C)) : RationalFrame X ⟨.of k k, T⟩ where
  hom := fst _ _ ≫ genericToSpec X ≫ B.family.P.specPoint s.eval ≫ B.family.ι₀.specMap ≫ B.map₀
  hom_proj := by
    have h : B.map₀ ≫ T.proj ≫ fst X _ = B.family.P₀.torsor.proj ≫ C.chart₀ k ≫ fst X _ :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst X _)
        B.isRealisation.isBaseChange₀.isPullback.w).trans (Category.assoc _ _ _))
    have hs : B.family.P.specPoint s.eval ≫ B.family.P.torsor.proj =
        algHomEquivSpec (FunctionField.ofOverlap C) :=
      (B.family.P.specPoint_proj s.eval).trans (congrArg _ (AlgHom.ext s.eval_algebraMap))
    refine hom_ext_fst ?_
    simp only [Category.assoc]
    rw [h, reassoc_of% B.family.ι₀.isBaseChange.isPullback.w, reassoc_of% hs]
    refine (congrArg (fst _ _ ≫ ·) (genericToSpec_ofOverlap C)).trans ?_
    exact (whiskerRight_fst _ _).symm

end ClassicalLanglands

end
