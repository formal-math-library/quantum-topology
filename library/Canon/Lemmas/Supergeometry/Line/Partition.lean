import Canon.Lemmas.FurtherNotions.RealScalars
import Canon.Lemmas.Supergeometry.Line.BordismOver
import Canon.Supergeometry.EuclideanLine.FieldTheory

/-!
# Partition functions

The value of a field theory at a family of circles is a map from the sections of the twist to the
functions on the parameter space.

## Main definitions

* `Supermanifold.LineFieldTheory.partition Φ B`: the partition function at a closed bordism `B`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

namespace ModuleSheaf

variable {S : Supermanifold.{u}} {V V' W : ModuleSheaf S}

/-- The operator `x ↦ b(x, y)` for a bilinear map `b` and an even section `y`. -/
def Bilinear.applyRight (b : Bilinear V V' W) {y : V'.sections ⊤} (hy : V'.parity ⊤ y = y) :
    Operator V W where
  app U := (b.app U).flip (V'.restrict le_top y)
  continuous U := (b.continuous U).comp (continuous_id.prodMk continuous_const)
  natural h x := (congrArg (b.app _ _) (V'.restrict_restrict h le_top y).symm).trans
    (b.natural h x _)
  map_smul U a x := b.app_smul_left U a x _
  map_parity U x := (congrArg (b.app U (V.parity U x))
    ((congrArg (V'.restrict le_top) hy).symm.trans (V'.restrict_parity le_top y))).trans
      (b.app_parity U x _).symm

end ModuleSheaf

namespace LineFieldTheory

open ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z] [SecondCountableTopology Z]
  {T : LineTwist K Z} {g : C^∞⟮I, X; K, Z⟯} (Φ : LineFieldTheory T I X g) {S : Supermanifold.{u}}
  {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁) (h₀ : IsEmpty A₀.1.core.space)
  (h₁ : IsEmpty A₁.1.core.space)

/-- The value of a field theory at a closed bordism, as an operator from the sections of the twist
to the functions. -/
def partition : Operator ((T.pullback g).obj B) (functionsSheaf S) :=
  ((Φ.isFreeOn_unit A₁ h₁).real.coordinateOperator (Φ.isFreeOn_unit A₁ h₁).1).comp
    ((Φ.act B).applyRight (Φ.isFreeOn_unit A₀ h₀).1)

theorem partition_smul {U : Opens S.space} (x : ((T.pullback g).obj B).sections U) :
    (show S.functions U from (Φ.partition B h₀ h₁).app U x) • (Φ.obj A₁).restrict le_top
      (Φ.unit A₁ h₁) = (Φ.act B).app U x ((Φ.obj A₀).restrict le_top (Φ.unit A₀ h₀)) :=
  (Φ.isFreeOn_unit A₁ h₁).real.coordinate_smul _

end LineFieldTheory

end Supermanifold

end
