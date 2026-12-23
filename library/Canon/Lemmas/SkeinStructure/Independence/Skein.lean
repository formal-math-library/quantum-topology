/-
Independence of the ordered products of slope power sums from their action on the solid torus.
-/
import Canon.Lemmas.EllipticHall.Bracket
import Canon.Lemmas.SkeinStructure.Independence.AxisAction
import Canon.Lemmas.SymmetricFunction.SchurIndependent
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# Ordered products on the skein of the solid torus

The skein algebra of the torus acts on the skein of the solid torus by gluing into the collar.
Independence of operators gives independence of the elements which induce them.

## Main results

* `SkeinStructure.bracket_boundaryAction`: the operators of a family with brackets have them.
* `SkeinStructure.linearIndependent_prod_of_boundaryAction`: independence is read off the action.
* `SkeinStructure.linearIndependent_comp_schur`: an injective homomorphism from the symmetric
  functions gives independent elements for all diagrams.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus SymmetricFunction

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The operators of a family with brackets on the skein of the solid torus have the brackets. -/
theorem bracket_boundaryAction {W : ℤ × ℤ → TorusAlgebra v s}
    (hW : ∀ x y, W x * W y - W y * W x =
      EllipticHall.qDiff s (EllipticHall.det x y) • W (x + y)) (x y : ℤ × ℤ) :
    boundaryAction v s (W x) * boundaryAction v s (W y) -
      boundaryAction v s (W y) * boundaryAction v s (W x) =
        EllipticHall.qDiff s (EllipticHall.det x y) • boundaryAction v s (W (x + y)) := by
  rw [boundaryAction_eq_collarAction, ← collarAction_mul, ← collarAction_mul, ← map_sub, hW, map_smul]

/-- Products of elements of the torus skein are independent when their operators on the skein of
the solid torus are. -/
theorem linearIndependent_prod_of_boundaryAction {W : ℤ × ℤ → TorusAlgebra v s}
    {ι : Type*} {l : ι → List (ℤ × ℤ)}
    (h : LinearIndependent K fun i => ((l i).map fun x => boundaryAction v s (W x)).prod) :
    LinearIndependent K fun i => ((l i).map W).prod := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Skein.Lens.isCollarOfEnd_shell
  have e : (fun i => ((l i).map fun x => boundaryAction v s (W x)).prod) =
      ρ.toLinearMap ∘ fun i => ((l i).map W).prod := funext fun i => by
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
    congr 2
    funext x
    rw [boundaryAction_eq_collarAction]
    exact (LinearMap.congr_fun hρ (W x)).symm
  rw [e] at h
  exact LinearIndependent.of_comp ρ.toLinearMap h

/-- An injective homomorphism from the symmetric functions gives independent elements for the
Young diagrams. -/
theorem linearIndependent_comp_schur {φ : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s}
    (hφ : Function.Injective φ) : LinearIndependent K fun μ => φ (schur K μ) :=
  (linearIndependent_schur K).map' φ.toLinearMap (LinearMap.ker_eq_bot.2 hφ)

end SkeinStructure
