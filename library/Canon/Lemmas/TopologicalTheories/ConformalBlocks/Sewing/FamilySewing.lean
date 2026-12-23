/-
The formal series sewn from a block is killed by the families of the smoothed curves.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Sewing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.FamilyFunctions

/-!
# Sewn series and the families

A form killed by the functions of the normalisation, inserted at the branches with elements which
exchange the modes of the two sides, is killed order by order by every series across the node: the
formal series sewn from it pairs to zero with the relations of the families of the smoothed curves.
No connectedness is asked of the normalisation.

## Main results

* `FarTopology.ConformalBlocks.IsNodalSeries.sum_branchInsert_eq_zero`.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

attribute [local instance] parameterCommRing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}
  [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {H : Option (Option ι) → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  {ρ : ∀ j, LevelModule hκ hκs ℓ (H j)} {Q : InsertionData X (Option (Option ι))}
  {φ : Module.Dual ℂ (⨂[ℂ] j, H j)} (hφ : φ ∈ (conformalRelations Q ρ).dualAnnihilator)
  (hA : IsSmoothModule (ρ (some none))) (hB : IsSmoothModule (ρ none))
  {γ : ℤ → H (some none) ⊗[ℂ] H none} (hneg : ∀ d < 0, γ d = 0)
  (hsew : ∀ m d x, (modeMap (ρ (some none)) m x).rTensor (H none) (γ (d + m)) +
    (modeMap (ρ none) (-m) x).lTensor (H (some none)) (γ d) = 0)
  {r S : ℝ}

include hφ hA hB hneg hsew

/-- **Formal sewing along a series across the node.**  Order by order the sewn series of a form
killed by the functions of the normalisation kills the series. -/
theorem IsNodalSeries.sum_branchInsert_eq_zero {u : ℕ → markedFunctions Q}
    (hu : IsNodalSeries Q (some none) none r S u) (x : g) (t : ⨂[ℂ] i, H (some (some i))) (D : ℕ) :
    ∑ k ∈ Finset.range (D + 1), φ (branchInsert H (γ ((D : ℤ) - k))
      (tupleAction (fun i => ρ (some (some i))) (otherExpansions Q (u k)) x t)) = 0 := by
  let Φ : (⨂[ℂ] i, H (some (some i))) ⊗[ℂ] (H (some none) ⊗[ℂ] H none) →ₗ[ℂ] ℂ :=
    φ ∘ₗ TensorProduct.lift (branchInsert H).flip
  have hΦ : ∀ v w, Φ (v ⊗ₜ w) = φ (branchInsert H w v) := fun v w => rfl
  rw [conformalRelations_eq_tupleRelations, mem_dualAnnihilator_tupleRelations] at hφ
  have h := sum_apply_tmul_sewing_eq_zero hA hB hneg hsew Φ
    (fun k => tupleAction (fun i => ρ (some (some i))) (otherExpansions Q (u k)) x) x
    (annulusCoeff Q u (some none)) (fun k => expansionHom Q (u k) (some none))
    (fun k => expansionHom Q (u k) none) (fun _ _ => rfl) (fun k => hu.below false k)
    (fun i k => (hu.matching k i).symm) (fun k => hu.below true k) (fun k v w => ?_) t D
  · simpa only [hΦ] using h
  induction w with
  | zero => simp
  | tmul m m' =>
    have hk := LinearMap.congr_fun (hφ _ ((mem_expansions_iff_expansionHom Q).2 ⟨u k, rfl⟩) x)
      (insertNone m' (insertNone (H := fun j => H (some j)) m v))
    rw [LinearMap.comp_apply, tupleAction_insertNone,
      tupleAction_insertNone (H := fun j => H (some j)) (ρ := fun j => ρ (some j)),
      LinearMap.zero_apply] at hk
    simp only [map_add] at hk
    simp only [hΦ, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, branchInsert_tmul]
    rw [show otherExpansions Q (u k) = fun i => expansionHom Q (u k) (some (some i)) from rfl]
    linear_combination hk
  | add p q hp hq =>
    simp only [map_add, TensorProduct.tmul_add] at hp hq ⊢
    linear_combination hp + hq

end FarTopology.ConformalBlocks

end
