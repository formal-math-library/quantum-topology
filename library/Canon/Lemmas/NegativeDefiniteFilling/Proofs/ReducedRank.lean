/-
The total plus group has a divisible part of finite codimension.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusPoint
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.NegativeDefiniteFilling.ReducedRank

/-!
# The number of the total plus group

The total plus group of a closed three-manifold is computed by a pointed diagram whose
differential squares to zero at generic paths.  So the variable has a finite index on it and one
number bounds the codimension of a divisible part, whatever isomorphic copy is used.

## Main results

* `FloerAnalysis.GradedTower.exists_totalPlus_divisible_finrank_le`: the number.
-/

open Set HeegaardFloer Module
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerAnalysis.GradedTower

open FlavourLevels IndexAdditivity

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The number of the total plus group.**  On every copy of a total plus group the variable has
a finite index, and some part on which it is onto has codimension at most one number `N`. -/
theorem exists_totalPlus_divisible_finrank_le (I : PlusMoveInputs) (hsq : HasPlusSquareZero)
    {V : ModuleCat (ZMod 2)[X]} (hV : IsTotalPlusHomology o V) :
    ∃ N : ℕ, ∀ (C : Type) [AddCommGroup C] [Module (ZMod 2)[X] C] [Module (ZMod 2) C]
      [IsScalarTower (ZMod 2) (ZMod 2)[X] C], Nonempty (C ≃ₗ[(ZMod 2)[X]] V) →
        HasFiniteIndex ((LinearMap.lsmul (ZMod 2)[X] C Polynomial.X).restrictScalars (ZMod 2)) ∧
        ∃ P : Submodule (ZMod 2) C, FiniteDimensional (ZMod 2) (C ⧸ P) ∧
          finrank (ZMod 2) (C ⧸ P) ≤ N ∧
          ∀ x ∈ P, ∃ y ∈ P, (Polynomial.X : (ZMod 2)[X]) • y = x := by
  obtain ⟨E, hE, hP⟩ := hV
  obtain ⟨D, hk, hA, -, hD⟩ := exists_pointed_model I hsq E hE
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨Q, Q', hQ, hQ', he⟩ := hD A
  obtain ⟨J, ⟨e₁⟩, hJ⟩ := exists_path_and E hP hQ
  let m : Fin D.k := ⟨0, by omega⟩
  obtain ⟨J', hJ', hsq'⟩ := INV.exists_and A.toNearlySymmetricData hQ' (hsq D hk hA A m)
  obtain ⟨e₂⟩ := he J J' hJ hJ' m
  let c := fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) (D.w m) J' (x.1 : SymmetricProductSpace D.Surface D.d) y.1
  have : Finite D.Generator := D.finite_generator
  have hc : ∀ x y n, n < 0 → c x y n = 0 := fun x y n hn => if_pos hn
  let : Module (ZMod 2) (levelHomology c Flavour.plus.levels) :=
    Module.compHom _ (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
  have : IsScalarTower (ZMod 2) (ZMod 2)[X] (levelHomology c Flavour.plus.levels) :=
    .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨N, hN⟩ := exists_divisible_finrank_le hc
    (LinearMap.ext fun v => show levelMap c Flavour.plus.levels
      (levelMap c Flavour.plus.levels v) = 0 from hsq' v)
  exact ⟨N, fun C _ _ _ _ ⟨f⟩ => hN C ⟨(f.trans e₁.symm).trans e₂⟩⟩

end FloerAnalysis.GradedTower

end
