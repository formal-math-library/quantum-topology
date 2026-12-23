/-
The automorphisms by which a mapping class acts.
-/
import Canon.Surface.HomeoModOuterAction

/-!
# The automorphisms in a value of the outer action

The outer action of `Mod(S)` takes the class of a homeomorphism `f` to a class of automorphisms of
the fundamental group modulo inner ones.  These automorphisms are the maps `α ↦ γ · (f ∘ α) · γ⁻¹`,
one for each path `γ` from the base point `x` to `f x`.

## Main results

* `Surface.HomeoMod.outerAction_mk_eq_mk_iff`
-/

open scoped Manifold
open Homeomorph FundamentalGroup

namespace Surface.HomeoMod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [PathConnectedSpace S]
  (o : Manifold.Orientation I S) (x : S)

/-- **The automorphisms by which a mapping class acts**: an automorphism `σ` represents the value at
the class of `f` if and only if `σ α = γ · (f ∘ α) · γ⁻¹` for a path `γ` from `x` to `f x`. -/
theorem outerAction_mk_eq_mk_iff (f : homeoGroup o (∅ : Set S)) (σ : MulAut (Concat S x)) :
    outerAction o x (HomeoMod.mk f) = QuotientGroup.mk σ ↔
      ∃ γ : Path x ((f : S ≃ₜ S) x), ∀ α : Path x x,
        σ (Concat.mk α) = Concat.mk (γ.trans ((α.map (f : S ≃ₜ S).continuous).trans γ.symm)) := by
  have hmk : ∀ y : Concat S x, ∃ a : Path x x, Concat.mk a = y := fun y => by
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
    exact ⟨a, by rw [Concat.mk, ha]; rfl⟩
  have key : ∀ γ : Path x ((f : S ≃ₜ S) x),
      σ = (f : S ≃ₜ S).mulAutFundamentalGroup γ.symm ↔ ∀ α : Path x x,
        σ (Concat.mk α) =
          Concat.mk (γ.trans ((α.map (f : S ≃ₜ S).continuous).trans γ.symm)) := fun γ => by
    refine ⟨fun h α => ?_, fun h => MulEquiv.ext fun y => ?_⟩
    · rw [h, mulAutFundamentalGroup_concatMk, Path.symm_symm]
    · obtain ⟨a, rfl⟩ := hmk y
      rw [h, mulAutFundamentalGroup_concatMk, Path.symm_symm]
  simp_rw [← key]
  have h0 : ∀ γ : Path x ((f : S ≃ₜ S) x), outerAction o x (HomeoMod.mk f) =
      QuotientGroup.mk ((f : S ≃ₜ S).mulAutFundamentalGroup γ.symm) := fun γ =>
    toOuterMulAut_eq_mk x (f : S ≃ₜ S) γ.symm
  constructor
  · intro h
    let γ := PathConnectedSpace.somePath x ((f : S ≃ₜ S) x)
    rw [h0 γ] at h
    obtain ⟨c, hc⟩ := QuotientGroup.eq.1 h
    obtain ⟨δ, hδ⟩ := hmk ((f : S ≃ₜ S).mulAutFundamentalGroup γ.symm c)
    refine ⟨δ.trans γ, ?_⟩
    rw [mulAutFundamentalGroup_change_path _ _ γ.symm, Path.symm_symm]
    have h1 : Concat.mk ((δ.trans γ).trans γ.symm) = Concat.mk δ := concatMk_eq_concatMk (by simp)
    rw [h1, hδ, ← mul_inv_cancel_left ((f : S ≃ₜ S).mulAutFundamentalGroup γ.symm) σ, ← hc]
    exact MulEquiv.ext fun y => by simp
  · rintro ⟨γ, rfl⟩
    exact h0 γ

end Surface.HomeoMod
