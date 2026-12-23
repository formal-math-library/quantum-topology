import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Semistable.MultiplicativeLie
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.Proofs.CurveRowComponents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Proofs.FieldPointLift
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Pullback.Proofs.SquareAssembly
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.GroundLocalSystem
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ShiftFromCharts

/-!
# The shift of the deformations in rank one exists

On two coordinate charts the components of the deformations of a bundle with connection are the
rows modulo derivatives, so for the multiplicative group the local systems on a curve have a
section at which the deformations over suspended vector spaces are the maps out of a space with
one generator.

## Main results

* `LanglandsSpectral.PointLift.exists_linearComponents`
* `LanglandsSpectral.exists_rankOne_shift`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands.Picard DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat DeRhamCrystal
open ClassicalLanglands hiding associatedBundle
open InfinityCat.mappingFibration LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open HopfAlgebra (PointDerivation adjointComodule)
open scoped TensorProduct

attribute [local instance] SatakeTheory.RankOne.HopfAlgebra.AffineTorsor.rowsModule

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral Internal

attribute [local instance] isSeparated_specHom

/-- Linear components out of a cyclic module do not see the presentation of the field. -/
theorem exists_linearComponents_congr {k : Type u} [CommRing k] {Y : Prestack k}
    {K K' : CommAlgCat.{u} k} (e : K = K') {σ : Y.points _⦋0⦌} {L : ModuleCat.{u} K}
    (h : HasLinearComponents (deformationsOver K Y σ) (suspendedModules K) L) {l₀ : L}
    (hl₀ : ∀ l : L, ∃ c : K, l = c • l₀) :
    ∃ (L' : ModuleCat.{u} K') (l₀' : L'),
      HasLinearComponents (deformationsOver K' Y σ) (suspendedModules K') L' ∧
        ∀ l : L', ∃ c : K', l = c • l₀' := by
  subst e
  exact ⟨L, l₀, h, hl₀⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Coalgebra.IsCocomm k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj}
  {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}

set_option maxHeartbeats 800000 in
/-- **The deformations of a lifted point in degree one** are the maps out of a space with one
generator when the Lie algebra of the group is a line. -/
theorem PointLift.exists_linearComponents (b : Module.Basis (Fin 1) k
    (HopfAlgebra.PointDerivation k H))
    (hη : IsClassifyingStack k H η)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) Z.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (S : PointLift A Z ψ hρ) (hA : IsField A.toBunPoint.algebra) :
    ∃ (L : ModuleCat.{u} A.toBunPoint.algebra) (l₀ : L),
      HasLinearComponents (deformationsOver A.toBunPoint.algebra (localSystems X Z) S.point)
          (suspendedModules A.toBunPoint.algebra) L ∧
        ∀ l : L, ∃ c : A.toBunPoint.algebra, l = c • l₀ := by
  obtain ⟨C, h₀, h₁, h₀₁⟩ := exists_coordinateChartCover (X := X)
  obtain ⟨-, φ₀, he₀⟩ := id h₀
  obtain ⟨-, φ₁, he₁⟩ := id h₁
  obtain ⟨-, φ₂, he₂⟩ := id h₀₁
  let _ := φ₀.toRingHom.toAlgebra
  let _ := φ₁.toRingHom.toAlgebra
  let _ := φ₂.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀ :=
    .of_algebraMap_eq fun r => (φ₀.commutes r).symm
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁ :=
    .of_algebraMap_eq fun r => (φ₁.commutes r).symm
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A :=
    .of_algebraMap_eq fun r => (φ₂.commutes r).symm
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀ := he₀
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁ := he₁
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A := he₂
  obtain ⟨g₀, hg₀⟩ := exists_isPointFamily hρc S C.ι₀
  obtain ⟨g₁, hg₁⟩ := exists_isPointFamily hρc S C.ι₁
  obtain ⟨g, hg⟩ := exists_isPointFamily hρc S (chartInter C)
  obtain ⟨P, rfl, rfl, rfl⟩ := exists_curveRowCharts hρc S C hg₀ hg₁ hg
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  refine (P.exists_components b hψ).elim fun φ₀ p => p.elim fun φ₁ p => p.elim fun φ p => ?_
  have := locallyOfFiniteType_of_isCoordinateChart h₀
  have := locallyOfFiniteType_of_isCoordinateChart h₁
  have := locallyOfFiniteType_of_isCoordinateChart h₀₁
  let V := adjointComodule k H
  let π₀ : (formsTerm A V).obj.obj (op (chartPreimage A C.U₀)) →ₗ[A.toBunPoint.algebra]
      P.classes₀ (FDComod.coeff V b) :=
    formClasses (V := V) P.rX₀ (coe_U₀_eq_range C) b P.hD₀ P.hδ₀
  let π₁ : (formsTerm A V).obj.obj (op (chartPreimage A C.U₁)) →ₗ[A.toBunPoint.algebra]
      P.classes₁ (FDComod.coeff V b) :=
    formClasses (V := V) P.rX₁ (coe_U₁_eq_range C) b P.hD₁ P.hδ₁
  let π : (formsTerm A V).obj.obj (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))
      →ₗ[A.toBunPoint.algebra] P.classes (FDComod.coeff V b) :=
    formClasses (V := V) P.rX (coe_inter_eq_range C) b P.hD P.hδ
  refine exists_linearComponents_of_chartComponents (C := C) (π₀ := π₀) (π₁ := π₁) (π := π) b hη
    h₀ h₁ hA S.proj_point rfl rfl
    (S.restrictPoints_app_of_eq (chartInl C) rfl)
    (S.restrictPoints_app_of_eq (chartInr C) C.isPullback_ι.w.symm)
    (isLocalOverModules_deformationsOver_localSystems hA hη _ (S.proj_restrictPoints C.ι₀))
    (isLocalOverModules_deformationsOver_localSystems hA hη _ (S.proj_restrictPoints C.ι₁))
    (isLocalOverModules_deformationsOver_localSystems hA hη _
      (S.proj_restrictPoints (chartInter C)))
    (formClasses_surjective (V := V) P.rX (coe_inter_eq_range C) b P.hD P.hδ) ?_ ?_ ?_
    p.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2
  · exact (ker_formClasses (V := V) P.rX (coe_inter_eq_range C) b P.hD P.hδ P.hasDerivation_rX).ge
  · exact fun y => formClasses_map (V := V) P.rX₀ (coe_U₀_eq_range C) b P.hD₀ P.hδ₀ P.rX
      (coe_inter_eq_range C) inf_le_left P.hF₀X P.hD P.hδ P.hF₀r P.he₀
      (by rw [Category.id_comp, Category.id_comp]) y
  · exact fun y => formClasses_map (V := V) P.rX₁ (coe_U₁_eq_range C) b P.hD₁ P.hδ₁ P.rX
      (coe_inter_eq_range C) inf_le_right P.hF₁X P.hD P.hδ P.hF₁r P.he₁
      (by rw [Category.id_comp, Category.id_comp]; exact C.isPullback_ι.w.symm) y

/-- **The section with one generator in degree one for the multiplicative group exists.** -/
theorem exists_rankOne_shift {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (Z : Prestack k) (ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj)
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) :
    ∃ (s₀ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (localSystems X Z).obj)
      (L : ModuleCat.{u} (CommAlgCat.of k k)) (l₀ : L),
      HasLinearComponents (deformationsOver (CommAlgCat.of k k) (localSystems X Z)
          (groundValue s₀)) (suspendedModules (CommAlgCat.of k k)) L ∧
        ∀ l : L, ∃ c : k, l = c • l₀ := by
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k ℤ) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨A, hA⟩ := exists_fieldBundle_ground (H := AddMonoidAlgebra k ℤ) X
  obtain ⟨ψ, ρ, hρ, f, e, hψ, he, hc, -, hf⟩ := exists_fieldPoints_over (X := X) hζ
  obtain ⟨S, hS⟩ := hc.exists_pointLift hf A
  obtain ⟨L, l₀, hL, hl₀⟩ :=
    S.exists_linearComponents (HopfAlgebra.multiplicativeLieBasis k) hζ hc.1 hψ.2 A.2
  obtain ⟨L', l, hL', hl⟩ := exists_linearComponents_congr hA (hS ▸ hL) hl₀
  obtain ⟨s₀, hs₀⟩ := exists_section_app_eq (localSystems X Z) _ ((fieldPoint_proj he.1 A).trans
    (congrArg CotangentSpacePoint.pointVertex hA))
  exact ⟨s₀, L', l, hs₀ ▸ hL', hl⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
