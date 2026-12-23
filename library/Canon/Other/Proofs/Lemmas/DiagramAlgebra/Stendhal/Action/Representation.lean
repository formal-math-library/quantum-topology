import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.BlockModules
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Commutes

/-!
# The tower of `T^lam` gives a representation

At the block of a content the commutation is invertible; the other blocks are zero, so it is
invertible there for trivial reasons.

## Main statements

* `Canon.Stendhal.Components.isRepresentation_action`: restriction and coinduction form a
  representation.
-/

noncomputable section

open scoped ModuleCat.Algebra

namespace Canon

universe u v w z

namespace TwoKacMoody.Tower

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u} {X : Type w}
  [AddCommGroup X] {Ca : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum Ca X}
  {Q : I → I → MvPolynomial (Fin 2) k} {Y : Type*} (T : Tower k B R Q Y)

/-- At a zero block the comparison is bijective for every index. -/
lemma commutes_of_block_eq_zero {x : Y} (h : T.block x = 0) (i j : I) (n : ℤ) :
    T.Commutes i j x n := by
  intro V _ _ β hβ c hc
  refine ⟨(0, 0), ⟨fun _ => rfl, fun _ _ => rfl, fun b q => ?_, fun m b => ?_⟩,
    fun fd ⟨h1, h2, _, _⟩ => Prod.ext (LinearMap.ext fun p => ?_)
      (funext fun m => LinearMap.ext fun b => ?_)⟩
  · rw [← hβ.block_mul, h, zero_mul, map_zero, LinearMap.zero_apply]
    simp
  · rw [← hc, h, zero_mul, map_zero]
    rfl
  · rw [← h1, h, map_zero, zero_mul, zero_mul, map_zero]
    rfl
  · rw [← h2, h, zero_mul, map_zero]
    rfl

end TwoKacMoody.Tower

namespace Stendhal.Components

open scoped Classical

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (R : RootDatum D X) (Λ : X)

/-- If `⟨h i, Λ⟩` is `∑ m, lam m i`, restriction and coinduction along added strands form a
representation. -/
theorem isRepresentation_action (hΛ : ∀ i, R.coroot i Λ = ∑ m, (lam m i : ℤ)) :
    (tower P lam R Λ).action.IsRepresentation R.toGeneralized P.Q
      (tower P lam R Λ).HasWeight := by
  have hzero : ∀ y, (∀ ν, contentBlock ν ≠ y) → (tower P lam R Λ).block y = 0 :=
    fun y hy => funext fun ν => if_neg (hy ν)
  refine TwoKacMoody.Tower.isRepresentation _ (fun i j hij y => ?_) fun i y => ?_
  · by_cases hy : ∃ ν, contentBlock ν = y
    · obtain ⟨ν, rfl⟩ := hy
      exact commutes_of_ne R Λ ν hij
    · exact TwoKacMoody.Tower.commutes_of_block_eq_zero _
        (hzero y fun ν e => hy ⟨ν, e⟩) i j 0
  · by_cases hy : ∃ ν, contentBlock ν = y
    · obtain ⟨ν, rfl⟩ := hy
      have h : R.toGeneralized.coroot i ((tower P lam R Λ).weight (contentBlock ν)) =
          loopIndex D lam ν i := by
        show R.coroot i (blockWeight R Λ (contentBlock ν)) = _
        simp [blockWeight_contentBlock, loopIndex, Finsupp.sum, map_sum, hΛ, R.coroot_root]
      rw [h]
      exact commutes_self R Λ ν i
    · exact TwoKacMoody.Tower.commutes_of_block_eq_zero _
        (hzero y fun ν e => hy ⟨ν, e⟩) i i _

end Stendhal.Components

end Canon

end
