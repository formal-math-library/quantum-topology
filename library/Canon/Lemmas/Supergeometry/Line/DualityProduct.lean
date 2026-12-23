import Canon.Lemmas.Supergeometry.Line.EndomorphismTwist
import Canon.Lemmas.Supergeometry.Line.FermionProduct
import Canon.Lemmas.Supergeometry.Line.TwistDuality

/-!
# The tensor product of dual twists

The tensor product of a twist and its dual is the twist of the linear maps between the super vector
spaces of the dual twist at the two ends of a bordism.
-/

open TopologicalSpace SuperCommAlgebra
open scoped ContDiff TensorProduct

noncomputable section

namespace Supermanifold.FlatTwist.Duality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {K : ModelWithCorners ℝ E H} [K.Boundaryless] {Z : Type} [TopologicalSpace Z]
  [ChartedSpace H Z] [IsManifold K ∞ Z] [T2Space Z] [SecondCountableTopology Z]
  {T T' : FlatTwist.{0}}

/-- The tensor product of a twist and its dual is the twist of the linear maps. -/
def product (D : Duality T T')
    (h : ∀ {S : Supermanifold.{0}} (Y : LineObject S) s, T'.one Y s ≠ 0) :
    LineTwist.Product (T.toLineTwist K Z) (T'.toLineTwist K Z)
      ((T'.endomorphisms h).toLineTwist K Z) where
  mul B := (D.toHom B.toLineBordism).onSections
  isTensor_mul B := LocalSystem.Product.isTensor_onSections (D.bijective_action B.toLineBordism)
  map_mul φ _ x y := LocalSystem.Map.pullback_mul (fun t v w => homMap_eq _ _
    (D.map_action φ.toMap φ.isFibrewise t v w)) x y
  glue_mul g _ x₂ _ _ y₁ _ _ hx hy := LocalSystem.Product.mul_mul_mul_comm
    (fun s _ y₁ x₂ _ _ _ hx hy => D.action_comp g.isGluing s x₂ y₁ hx hy) hx hy y₁ x₂
  mul_one A := (LocalSystem.Product.mul_toSection _ (T.isFlat_one_on A.1 ⊤)
    (T'.isFlat_one_on A.1 ⊤)).trans
    (Subtype.ext (funext fun s => congrArg (1 ⊗ₜ ·) (D.action_one s.1 A.1)))
  union_mul w _ x _ _ y' _ _ hx hy := LocalSystem.Product.mul_mul_mul_comm
    (fun s _ y' x _ _ _ hx hy => D.action_union w.isUnion s x y' hx hy) hx hy y' x

end Supermanifold.FlatTwist.Duality

end
