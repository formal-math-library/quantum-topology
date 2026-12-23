import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Cover
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ChartRestrictions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OperatorVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TaylorChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TaylorFrame

/-!
# Values of expansions at the point

The constant terms of the expansions of the functions on a torsor, at the identity of the group, are
a point of the torsor over the point of the curve.  From two charts with the same point one gets one
frame of the torsor over the point, in which the expansions are the transport.

## Main results

* `SatakeTheory.CoarseFunctor.exists_frame`: the frame over the point.
* `SatakeTheory.CoarseFunctor.hasTaylorExpansion_of_section`: expansions are the transport.
* `SatakeTheory.CoarseFunctor.algHomEquivSpec_comp_ι₀`,
  `SatakeTheory.CoarseFunctor.algHomEquivSpec_comp_ι₁`: the point of the curve in two charts.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory LaurentSeries ClassicalLanglands DerivedGeometry
open HopfAlgebra MonoidalCategory TensorProduct RightComodule LanglandsStatement
open CartesianMonoidalCategory (toUnit)
open ClassicalLanglands.Picard (TwoChartCover)
open Coalgebra (counit)
open DeRhamCrystal (parameters)
open LanglandsSpectral (chartRestriction)
open LanglandsStatement.ProjectiveLine (baseDerivation)

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

section Value

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R]

/-- **The value at the identity over the point** of an expansion. -/
theorem exists_value {A : Type*} [CommRing A] [Algebra k A] {P : RightComodule k H A}
    {ε : A →ₐ[k] R⸨X⸩ ⊗[k] H} (hε : P.IsEquivariant (cofree k H R⸨X⸩) ε.toLinearMap)
    (hreg : ∀ a, ε a ∈
      (Algebra.TensorProduct.map (regularSeries k R).val (AlgHom.id k H)).range) :
    ∃ w : A →ₐ[k] R, ∀ a, w a = (legContract (counit (R := k)) (ε a)).coeff 0 := by
  obtain ⟨s, -, hs⟩ := exists_isEquivariant_value hε hreg
  refine ⟨((Algebra.TensorProduct.rid k k R).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k R) (Bialgebra.counitAlgHom k H))).comp s, fun a => ?_⟩
  rw [AlgHom.comp_apply, hs]
  induction ε a with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, HahnSeries.coeff_add]
  | tmul y g => simp

/-- The value of the expansion of a function on the chart. -/
theorem coeff_zero_expandOver {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {e : A →ₐ[k] k⸨X⸩} {χ : A →ₐ[k] B} (hχ : ∀ f, χ f = algebraMap k B ((e f).coeff 0))
    (b : R ⊗[k] A) :
    (expandOver R e b).coeff 0 ⊗ₜ[k] (1 : B) = Algebra.TensorProduct.map (AlgHom.id k R) χ b := by
  induction b with
  | zero => simp
  | add y z hy hz => simp only [map_add, HahnSeries.coeff_add, TensorProduct.add_tmul, hy, hz]
  | tmul r f =>
    rw [Algebra.TensorProduct.map_tmul, hχ, expandOver_tmul, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul]
    refine congrArg (· ⊗ₜ (1 : B)) ((mul_comm _ _).trans (Algebra.smul_def _ _).symm)

end Value

section Point

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {x₀ q q' : ReductionPoint X}

/-- **Points of the torsor over the point** have the same values from all charts. -/
theorem comp_transportedMap_eq (ν : q ⟶ x₀) (ν' : q' ⟶ x₀)
    (hν : algHomEquivSpec ν.1.hom.hom ≫ pointLift q = pointLift x₀)
    (hν' : algHomEquivSpec ν'.1.hom.hom ≫ pointLift q' = pointLift x₀) {T : Type u} [CommRing T]
    [Algebra k T] {s : (pointRestriction A x₀).torsor.A →ₐ[k] T}
    {u : (pointRestriction A q').torsor.A →ₐ[k] T}
    (h : algHomEquivSpec (s.comp (transportedMap (𝟙 A) ν).toAlgHom) ≫
      (pointRestriction A q).point = algHomEquivSpec u ≫ (pointRestriction A q').point)
    (hu : ∀ b : pointValues q' A.toBunPoint.algebra,
      s ((transportedMap (𝟙 A) ν').toAlgHom (algebraMap _ _ b)) = u (algebraMap _ _ b)) :
    s.comp (transportedMap (𝟙 A) ν').toAlgHom = u := by
  refine (pointRestriction A q').algHom_ext (Eq.trans ?_ h) (AlgHom.ext hu)
  refine (algHomEquivSpec_comp_assoc _ _ _).trans
    (Eq.trans ?_ (algHomEquivSpec_comp_assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((point_transportedMap_of_comp_eq _ _ hν').trans
    (point_transportedMap_of_comp_eq _ _ hν).symm)

/-- **The section over the point** with given values on a chart. -/
theorem exists_section (ν : q ⟶ x₀) {e : q.1.obj →ₐ[k] k⸨X⸩}
    (hν : ∀ f, ν.1.hom.hom f = algebraMap k x₀.1.obj ((e f).coeff 0))
    {w : (pointRestriction A q).torsor.A →ₐ[k] A.toBunPoint.algebra}
    (hw : ∀ b : pointValues q A.toBunPoint.algebra,
      w (algebraMap _ _ b) = (expandOver A.toBunPoint.algebra e b).coeff 0) :
    ∃ s : (pointRestriction A x₀).torsor.A →ₐ[k] pointValues x₀ A.toBunPoint.algebra,
      (∀ a, s ((transportedMap (𝟙 A) ν).toAlgHom a) = w a ⊗ₜ 1) ∧
      ∀ b : pointValues x₀ A.toBunPoint.algebra, s (algebraMap _ _ b) = b := by
  obtain ⟨s, ⟨hs, hb⟩, -⟩ := (transportedMap (𝟙 A) ν).existsUnique_algHom
    (Algebra.TensorProduct.includeLeft.comp w) (AlgHom.id k (pointValues x₀ A.toBunPoint.algebra))
    fun b => (congrArg (· ⊗ₜ (1 : x₀.1.obj)) (hw b)).trans (coeff_zero_expandOver hν b)
  exact ⟨s, fun a => DFunLike.congr_fun hs a, fun b => DFunLike.congr_fun hb b⟩

variable {D : Derivation k q.1.obj q.1.obj} {e : q.1.obj →ₐ[k] k⸨X⸩} {h : k⸨X⸩}
  {δ : Derivation k (chartRestriction q A).torsor.A (chartRestriction q A).torsor.A}
  {ε : (chartRestriction q A).torsor.A →ₐ[k] A.toBunPoint.algebra⸨X⸩ ⊗[k] H}

/-- **Expansions whose values are a section over the point are the transport.** -/
theorem hasTaylorExpansion_of_section
    (hε : IsTorsorExpansion (P := (chartRestriction q A).torsor) e h δ ε)
    (hreg : ∀ a, ε a ∈
      (Algebra.TensorProduct.map (regularSeries k A.toBunPoint.algebra).val (AlgHom.id k H)).range)
    (hδ : (chartRestriction q A).torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
    (hC : A.connection.HasDerivation (chartRestriction q A) δ) {h' : k⸨X⸩} (hh : h' * h = 1)
    (hh' : ∀ m < 0, h'.coeff m = 0) {ν : q ⟶ x₀}
    {s : (pointRestriction A x₀).torsor.A →ₐ[k] pointValues x₀ A.toBunPoint.algebra}
    {t₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H)
      (pointRestriction A x₀).torsor}
    (ht₀ : (pointRestriction A x₀).torsor.isAlgebraCoaction.act
      ((pointRestriction A x₀).torsor.baseMap.comp s) (AffineTorsor.homPoint t₀) = AlgHom.id k _)
    (hs : ∀ a, s ((transportedMap (𝟙 A) ν).toAlgHom a) =
      (legContract (counit (R := k)) (ε a)).coeff 0 ⊗ₜ 1) :
    HasTaylorExpansion A t₀ e ε :=
  hasTaylorExpansion_of_value hε hreg hδ hC hh hh' fun _ _ _ _ ha =>
    apply_eq_sum_frame (transportedMap (𝟙 A) ν) ht₀ hε.isEquivariant
      (v := (TensorProduct.mk k A.toBunPoint.algebra x₀.1.obj).flip 1 ∘ₗ
        HahnSeries.coeff.linearMap 0) hs ha

/-- **The frame over the point** of values on two charts. -/
theorem exists_frame (ν : q ⟶ x₀) (ν' : q' ⟶ x₀)
    (hν : algHomEquivSpec ν.1.hom.hom ≫ pointLift q = pointLift x₀)
    (hν' : algHomEquivSpec ν'.1.hom.hom ≫ pointLift q' = pointLift x₀)
    {e : q.1.obj →ₐ[k] k⸨X⸩} {e' : q'.1.obj →ₐ[k] k⸨X⸩}
    (he : ∀ f, ν.1.hom.hom f = algebraMap k x₀.1.obj ((e f).coeff 0))
    (he' : ∀ f, ν'.1.hom.hom f = algebraMap k x₀.1.obj ((e' f).coeff 0))
    {w : (pointRestriction A q).torsor.A →ₐ[k] A.toBunPoint.algebra}
    {w' : (pointRestriction A q').torsor.A →ₐ[k] A.toBunPoint.algebra}
    (hw : ∀ b : pointValues q A.toBunPoint.algebra,
      w (algebraMap _ _ b) = (expandOver A.toBunPoint.algebra e b).coeff 0)
    (hw' : ∀ b : pointValues q' A.toBunPoint.algebra,
      w' (algebraMap _ _ b) = (expandOver A.toBunPoint.algebra e' b).coeff 0)
    (h : algHomEquivSpec w ≫ (pointRestriction A q).point =
      algHomEquivSpec w' ≫ (pointRestriction A q').point) :
    ∃ (s : (pointRestriction A x₀).torsor.A →ₐ[k] pointValues x₀ A.toBunPoint.algebra)
      (t₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H)
        (pointRestriction A x₀).torsor),
      (pointRestriction A x₀).torsor.isAlgebraCoaction.act
        ((pointRestriction A x₀).torsor.baseMap.comp s) (AffineTorsor.homPoint t₀) =
          AlgHom.id k _ ∧
      (∀ a, s ((transportedMap (𝟙 A) ν).toAlgHom a) = w a ⊗ₜ 1) ∧
      ∀ a, s ((transportedMap (𝟙 A) ν').toAlgHom a) = w' a ⊗ₜ 1 := by
  obtain ⟨s, hs, hsb⟩ := exists_section ν he hw
  obtain ⟨t₀, ht₀⟩ := (pointRestriction A x₀).torsor.exists_hom_unit_of_section
    { s with commutes' := hsb }
  have e : s.comp (transportedMap (𝟙 A) ν).toAlgHom =
    Algebra.TensorProduct.includeLeft.comp w := AlgHom.ext hs
  have key : s.comp (transportedMap (𝟙 A) ν').toAlgHom =
      Algebra.TensorProduct.includeLeft.comp w' := by
    refine comp_transportedMap_eq ν ν' hν hν' ?_ fun b => ?_
    · refine (congrArg (algHomEquivSpec · ≫ _) e).trans ((algHomEquivSpec_comp_assoc _ _ _).trans
        (Eq.trans ?_ (algHomEquivSpec_comp_assoc _ _ _).symm))
      exact congrArg (_ ≫ ·) h
    · exact (congrArg s ((transportedMap (𝟙 A) ν').map_algebraMap b)).trans ((hsb _).trans
        ((coeff_zero_expandOver he' b).symm.trans (congrArg (· ⊗ₜ (1 : x₀.1.obj)) (hw' b).symm)))
  exact ⟨s, t₀, ht₀, hs, DFunLike.congr_fun key⟩

end Point

section Curve

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [AlgebraicGeometry.IsIntegral X.left] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The constant term of an expansion is the value at the point. -/
theorem coeff_zero_laurentExpansion {U : X.left.Opens} [Nonempty U] (hU : ratPointImage x ∈ U)
    (a : Γ(X.left, U)) : (ht.laurentExpansion (X.left.germToFunctionField U a)).coeff 0 =
      (Scheme.stalkClosedPointTo x.left).hom (X.left.presheaf.germ U _ hU a) := by
  rw [← TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf hU
    (genericPoint_specializes _) a]
  refine (congrArg (fun s : k⸨X⸩ => s.coeff 0) (ht.laurentExpansion_algebraMap _)).trans ?_
  refine (PowerSeries.coeff_coe _ _).trans ((if_neg (lt_irrefl _)).trans ?_)
  exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_expansion ht _)

/-- The constant terms of expansions are the point. -/
theorem specMap_comp_fromSpec {U : X.left.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (hx : ratPointImage x ∈ U) {χ : Γ(X.left, U) →+* k}
    (hχ : ∀ a, χ a = (ht.laurentExpansion (X.left.germToFunctionField U a)).coeff 0) :
    Spec.map (CommRingCat.ofHom χ) ≫ hU.fromSpec =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) ≫ x.left := by
  have h : CommRingCat.ofHom χ =
      X.left.presheaf.germ U _ hx ≫ Scheme.stalkClosedPointTo x.left := by
    ext a
    exact (hχ a).trans (coeff_zero_laurentExpansion ht hx a)
  rw [h, Spec.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) (hU.fromSpecStalk_eq_fromSpecStalk hx)).trans
    ((Scheme.Spec_stalkClosedPointTo_fromSpecStalk _).trans (Eq.symm ?_))
  exact (congrArg (· ≫ x.left) (Spec.map_id _)).trans (Category.id_comp _)

end Curve

section Field

variable {k : Type u} [Field k] {B : Set k⸨X⸩} {A : Type u} [CommRing A] [Algebra k A]
  {e : A →ₐ[k] k⸨X⸩} {d : Derivation k A A} {h : k⸨X⸩} {S : Subalgebra k k⸨X⸩}

/-- The value of functions on a chart at the point. -/
theorem IsPuncturedChart.exists_value (hC : IsPuncturedChart B e d h S) :
    ∃ χ : A →ₐ[k] k, ∀ f, χ f = (e f).coeff 0 :=
  ⟨(valueAtPoint k k).comp (e.codRestrict (regularSeries k k) hC.coeff_eq_zero), fun _ => rfl⟩

/-- The field of a chart with a coordinate has no zero at the point. -/
theorem IsPuncturedChart.exists_mul_eq_one (hC : IsPuncturedChart B e d h S) {y : A}
    (hy : d y = 1) : ∃ h' : k⸨X⸩, h' * h = 1 ∧ ∀ m < 0, h'.coeff m = 0 := by
  refine ⟨derivative k (e y), ?_, fun m hm => ?_⟩
  · rw [mul_comm, ← hC.map_field, hy, map_one]
  · rw [derivative_apply, hasseDeriv_coeff]
    rcases eq_or_ne m (-1) with rfl | h
    · simp
    · rw [hC.coeff_eq_zero _ _ (by push_cast; omega), smul_zero]

end Field

section Charts

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- Functions on the first chart. -/
theorem overlapExpansion_i₀ (C : TwoChartCover X.hom) [Nonempty C.U₀] (f : C.toTwoChartCurve.A₀) :
    overlapExpansion ht C (C.toTwoChartCurve.i₀ f) =
      ht.laurentExpansion ((X.left.germToFunctionField C.U₀).hom f) := by
  have := C.nonempty_inf
  let ι₀ : C.toTwoChartCurve.A₀ →+* X.left.functionField := (X.left.germToFunctionField C.U₀).hom
  let ι : C.toTwoChartCurve.A →+* X.left.functionField :=
    (X.left.germToFunctionField (C.U₀ ⊓ C.U₁)).hom
  have hι₀ (a) : ι (C.toTwoChartCurve.i₀ a) = ι₀ a :=
    X.left.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ a
  exact congrArg ht.laurentExpansion (hι₀ f)

/-- Functions on the second chart. -/
theorem overlapExpansion_i₁ (C : TwoChartCover X.hom) [Nonempty C.U₁] (f : C.toTwoChartCurve.A₁) :
    overlapExpansion ht C (C.toTwoChartCurve.i₁ f) =
      ht.laurentExpansion ((X.left.germToFunctionField C.U₁).hom f) := by
  have := C.nonempty_inf
  let ι₁ : C.toTwoChartCurve.A₁ →+* X.left.functionField := (X.left.germToFunctionField C.U₁).hom
  let ι : C.toTwoChartCurve.A →+* X.left.functionField :=
    (X.left.germToFunctionField (C.U₀ ⊓ C.U₁)).hom
  have hι₁ (a) : ι (C.toTwoChartCurve.i₁ a) = ι₁ a :=
    X.left.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ a
  exact congrArg ht.laurentExpansion (hι₁ f)

/-- **The point of the curve in the first chart.** -/
theorem algHomEquivSpec_comp_ι₀ {C : TwoChartCover X.hom} (hx : ratPointImage x ∈ C.U₀)
    {χ : C.toTwoChartCurve.A₀ →ₐ[k] k}
    (hχ : ∀ f, χ f = (overlapExpansion ht C (C.toTwoChartCurve.i₀ f)).coeff 0) :
    algHomEquivSpec χ ≫ C.ι₀ = toUnit (parameters (CommAlgCat.of k k)) ≫ x := by
  have : Nonempty C.U₀ := ⟨⟨_, hx⟩⟩
  have h (f : C.toTwoChartCurve.A₀) : χ f =
      (ht.laurentExpansion ((X.left.germToFunctionField C.U₀).hom f)).coeff 0 :=
    (hχ f).trans (congrArg (fun s => s.coeff 0) (overlapExpansion_i₀ ht C f))
  exact Over.OverMorphism.ext (specMap_comp_fromSpec ht C.isAffineOpen₀ hx (χ := χ.toRingHom) h)

/-- **The point of the curve in the second chart.** -/
theorem algHomEquivSpec_comp_ι₁ {C : TwoChartCover X.hom} (hx : ratPointImage x ∈ C.U₁)
    {χ : C.toTwoChartCurve.A₁ →ₐ[k] k}
    (hχ : ∀ f, χ f = (overlapExpansion ht C (C.toTwoChartCurve.i₁ f)).coeff 0) :
    algHomEquivSpec χ ≫ C.ι₁ = toUnit (parameters (CommAlgCat.of k k)) ≫ x := by
  have : Nonempty C.U₁ := ⟨⟨_, hx⟩⟩
  have h (f : C.toTwoChartCurve.A₁) : χ f =
      (ht.laurentExpansion ((X.left.germToFunctionField C.U₁).hom f)).coeff 0 :=
    (hχ f).trans (congrArg (fun s => s.coeff 0) (overlapExpansion_i₁ ht C f))
  exact Over.OverMorphism.ext (specMap_comp_fromSpec ht C.isAffineOpen₁ hx (χ := χ.toRingHom) h)

end Charts

end SatakeTheory.CoarseFunctor

end
