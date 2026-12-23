import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.SphericalDimension

/-!
# Square roots of the anomaly from square roots of the dimension

In a modular category the dimension is `τ⁺ τ⁻` and the anomaly is `τ⁺ / τ⁻`, so division by `τ⁻`
carries the square roots of the dimension to those of the anomaly. This needs neither an embedding
of the field into `ℂ` nor a preferred root.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

/-- The square root of the anomaly `τ⁺ / τ⁻` of a modular category which corresponds to the square
root `D` of its dimension `τ⁺ τ⁻`: the quotient `D / τ⁻`. This is a bijection between the square
roots of the dimension and those of the anomaly.


-/
noncomputable def anomalyRootOfDimRoot (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
    [HasScalarEnd_o k (𝟙_ C)] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]
    (D : k) (_hD : D ^ 2 = sphericalDim k C) : k :=
  D / gaussSumInv k C

end Canon
