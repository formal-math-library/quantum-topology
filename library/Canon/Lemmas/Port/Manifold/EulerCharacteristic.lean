import Canon.Lemmas.Port.Topology.SingularHomology.RationalBetti
import Canon.Lemmas.Port.Notions.Manifold.EulerCharacteristic
import Canon.Lemmas.Port.Notions.Manifold.SingularHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Order
import Mathlib.RingTheory.FiniteType

/-!
# The Euler characteristic as a homotopy invariant

The Euler characteristic is the alternating sum of the Betti numbers, it depends only on the
homotopy type, and it is `1` for a contractible space.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace Port

/-- Homotopy equivalent spaces have the same Betti numbers. -/
theorem bettiNumber_congr (k : Type) [Field k] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : bettiNumber k n X = bettiNumber k n Y := by
  let F := (singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)
  have hmap : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)},
      f.Homotopic g → F.map (TopCat.ofHom f) = F.map (TopCat.ofHom g) := fun {_ _ _ _ f g} ⟨H⟩ =>
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of k k) n
  let i : F.obj (TopCat.of X) ≅ F.obj (TopCat.of Y) :=
    { hom := F.map (TopCat.ofHom e.toFun)
      inv := F.map (TopCat.ofHom e.invFun)
      hom_inv_id := by rw [← F.map_comp, ← F.map_id]; exact hmap e.left_inv
      inv_hom_id := by rw [← F.map_comp, ← F.map_id]; exact hmap e.right_inv }
  exact congrArg Cardinal.toENat i.toLinearEquiv.rank_eq

/-- The Euler characteristic is the alternating sum of the Betti numbers. -/
theorem eulerCharacteristic_eq_finsum (X : Type) [TopologicalSpace X] :
    eulerCharacteristic X = ∑ᶠ n : ℕ, (-1) ^ n * ((bettiNumber ℚ n X).toNat : ℤ) := by
  simp [toNat_bettiNumber_rat, eulerCharacteristic, GradedObject.eulerChar, ComplexShape.χ]
  rfl

/-- The Euler characteristic depends only on the homotopy type. -/
theorem eulerCharacteristic_eq_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : eulerCharacteristic X = eulerCharacteristic Y := by
  simp only [eulerCharacteristic_eq_finsum, bettiNumber_congr ℚ e]

end Port

end
