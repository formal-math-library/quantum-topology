import Canon.Bridge.Proofs.DerivedGeometry.SimplicialModules.RestrictionConservative
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PointSheaves
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases
import Canon.Lemmas.RefinedNotions.FamilyRestriction.SimplicialModules
import Canon.Lemmas.RefinedNotions.ModuleComparison.InitialCylinder
import Canon.Lemmas.RefinedNotions.ModuleComparison.ProjectionFormula
import Canon.Lemmas.RefinedNotions.ModuleComparison.Proofs.Family

/-!
# Modules over simplicial algebras are modules over commutative algebras

The symmetric monoidal infinity-categories of modules over simplicial commutative `k`-algebras, with
their base changes, are those of the modules over the underlying commutative algebras in the
`k`-modules.

## Main results

* `RefinedNotions.exists_isEquivalenceOver_commutativeModules`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack.point

namespace RefinedNotions

variable (k : Type u) [CommRing k]

/-- **Modules over simplicial commutative algebras are modules over commutative algebras** in the
`k`-modules with their derived tensor product: restriction of scalars to `k` sends a simplicial
algebra `A` to a commutative algebra `Φ A` and a tuple `x` of modules over `A` to one `Ψ x` of
modules over `Φ A`, and this identifies the family of modules over simplicial algebras, with its
tensor products and base changes, with the pullback along `Φ` of the family of all modules over
commutative algebras. -/
theorem exists_isEquivalenceOver_commutativeModules :
    ∃ (Φ : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⟶
          InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) (algebraModulesProj (groundRing k)))
      (Ψ : simplicialModuleFamily k ⟶ commutativeModules (algebraModulesProj (groundRing k)))
      (h : Ψ ≫ commutativeModules.proj (algebraModulesProj (groundRing k)) =
        simplicialModuleFamilyProj k ≫ Φ ▷ NFin.{u + 1}),
      -- the family is the pullback of `Mod(C)^⊗ ⟶ CAlg(C) × N(Fin_*)` along `Φ × id`
      IsEquivalenceOver (simplicialModuleFamilyProj k)
        (pullback.snd (commutativeModules.proj (algebraModulesProj (groundRing k)))
          (Φ ▷ NFin.{u + 1}))
        (pullback.lift Ψ (simplicialModuleFamilyProj k) h) ∧
      -- the underlying `k`-module of `Ψ x` is the restriction of scalars of `x`
      (∀ x : (simplicialModuleFamily k) _⦋0⦌, ∃ e : Edge
          ((commutativeModules.forget (algebraModulesProj (groundRing k))).app _ (Ψ.app _ x)).1 x,
        SSet.IsCartesianEdge (simplicialModuleFamilyProj k) e.edge ∧
          ((simplicialModuleFamilyProj k).app _ e.edge).2 =
            NFin.{u + 1}.σ 0 ((simplicialModuleFamilyProj k).app _ x).2) ∧
      -- the algebra `Φ A` is the restriction of scalars of the unit algebra of the `A`-modules
      ∀ A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌,
        ∃ H : NFin.{u + 1} ⊗ Δ[1] ⟶ simplicialModuleFamily k,
          H ≫ simplicialModuleFamilyProj k ≫ snd _ _ = fst _ _ ∧
          ι₀ ≫ H = algebraSection (algebraModulesProj (groundRing k)) (Φ.app _ A) ≫ (fibre _ _).ι ∧
          ι₁ ≫ H ≫ simplicialModuleFamilyProj k = lift (SSet.const A) (𝟙 _) ∧
          (∀ e, IsCoCartesianEdge (simplicialModuleFamilyProj k) ((ι₁ ≫ H).app (op ⦋1⦌) e)) ∧
          ∀ n : NFin.{u + 1} _⦋0⦌, SSet.IsCartesianEdge (simplicialModuleFamilyProj k)
            (SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ H)) := by
  refine exists_isEquivalenceOver_modules (isCoCartesianFamily_simplicialModuleFamilyProj k)
    (fun n σ hσ => nerve_boundary_extension_of_isInitial (isInitialGroundRing k) n σ hσ)
    (nerve_cylinder_ext_of_start (isInitialGroundRing k))
    (fun s => isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj s _
      (small_NDelta_obj 1)) (fun x f => exists_isCartesianEdge_single k (Edge.mk' f) x)
    (fun f => hasProjectionFormula_simplicialModuleFamilyProj k f.edge) fun f h₀ h => ?_
  obtain ⟨F, G, hF, hA, hG, hGc⟩ :=
    exists_rightAdjoint_familyAt_simplicialModuleFamilyProj k f h₀ h
  exact ⟨F, G, hF, hA, hG _ (small_NDelta_obj 1), hGc⟩

end RefinedNotions
