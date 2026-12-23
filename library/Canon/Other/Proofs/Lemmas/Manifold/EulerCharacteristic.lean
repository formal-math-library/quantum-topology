import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalBetti
import Canon.Other.Proofs.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Manifold.SingularHomology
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

namespace Canon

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

/-- For a totally disconnected space only the zeroth Betti number counts. -/
theorem eulerCharacteristic_eq_bettiNumber_zero (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    eulerCharacteristic X = (bettiNumber ℚ 0 X).toNat := by
  have h : ∀ n, n ≠ 0 → (bettiNumber ℚ n X).toNat = 0 := fun n hn ↦
    have : Subsingleton (singularHomology n X) := ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) n
        (ModuleCat.of ℤ ℤ) (TopCat.of X) hn)
    (toNat_bettiNumber_rat X n).trans Module.finrank_zero_of_subsingleton
  rw [eulerCharacteristic_eq_finsum, finsum_eq_single _ 0 fun n hn ↦ by simp [h n hn]]
  simp

/-- A point has Euler characteristic one. -/
theorem eulerCharacteristic_unit : eulerCharacteristic Unit = 1 := by
  have : PathConnectedSpace (TopCat.of Unit) := inferInstanceAs (PathConnectedSpace Unit)
  rw [eulerCharacteristic_eq_bettiNumber_zero, toNat_bettiNumber_rat,
    show Module.finrank ℤ (singularHomology 0 Unit) = 1 from
      ((asIso ((TopCat.of Unit).singularHomology₀ε
        (ModuleCat.of ℤ ℤ))).toLinearEquiv.finrank_eq).trans (Module.finrank_self ℤ)]
  rfl

/-- A contractible space has Euler characteristic one. -/
theorem eulerCharacteristic_of_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    eulerCharacteristic X = 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  rw [eulerCharacteristic_eq_of_homotopyEquiv e, eulerCharacteristic_unit]

/-- A finite discrete space has as Euler characteristic its number of points. -/
theorem eulerCharacteristic_eq_card (X : Type) [TopologicalSpace X] [TotallyDisconnectedSpace X]
    [Fintype X] :
    eulerCharacteristic X = Fintype.card X := by
  classical
  rw [eulerCharacteristic_eq_bettiNumber_zero, toNat_bettiNumber_rat]
  have e := (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ ℤ) (TopCat.of X) ≪≫
      ModuleCat.coprodIsoDirectSum (fun _ : X ↦ ModuleCat.of ℤ ℤ)).toLinearEquiv.finrank_eq
  rw [show Module.finrank ℤ (singularHomology 0 X) = Fintype.card X from
    e.trans (by simp [Module.finrank_directSum])]

end Canon

end
