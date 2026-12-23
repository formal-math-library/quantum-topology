import Canon.Lemmas.Comodule.GradingTwist
import Canon.Lemmas.Comodule.Tannaka.NaturalEndomorphism
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Positivity

/-!
# The filtration by the weights of a one-parameter group

The vectors whose weights under a one-parameter group `l` are at least `m` form a finite filtration
of each representation, and products add the bounds.  The attractor of `l` keeps the filtration.

## Main definitions and results

* `MainEquivalence.weightsGE`: the filtration.
* `MainEquivalence.apply_tmul_mem_weightsGE`: products.
* `MainEquivalence.act_mem_weightsGE`: the attractor keeps it.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

namespace MainEquivalence

section Cocharacter

variable {k A : Type u} [Field k] [CommRing A] [Bialgebra k A] (ψ : A →ₐc[k] AddMonoidAlgebra k ℤ)

/-- The vectors whose weights under a one-parameter group are at least `m`. -/
def weightsGE (V : FDComod k A) (m : ℤ) : Submodule k V :=
  ⨆ n, ⨆ _ : m ≤ n, FDComod.weightSpace ψ V n

variable {ψ} {V : FDComod k A}

/-- Weight vectors lie in the filtration. -/
theorem mem_weightsGE {m n : ℤ} (h : m ≤ n) {v : V} (hv : v ∈ FDComod.weightSpace ψ V n) :
    v ∈ weightsGE ψ V m :=
  le_iSup₂_of_le (f := fun n (_ : m ≤ n) => FDComod.weightSpace ψ V n) n h le_rfl hv

/-- The filtration is decreasing. -/
theorem weightsGE_antitone : Antitone (weightsGE ψ V) := fun _ _ h =>
  iSup₂_le fun _ hn _ hv => mem_weightsGE (h.trans hn) hv

/-- The filtration is finite. -/
theorem exists_weightsGE_eq (ψ : A →ₐc[k] AddMonoidAlgebra k ℤ) (V : FDComod k A) :
    ∃ a b, weightsGE ψ V a = ⊤ ∧ weightsGE ψ V b = ⊥ := by
  have h := FDComod.finite_setOf_weightSpace_ne_bot ψ V
  obtain ⟨a, ha⟩ := h.bddBelow
  obtain ⟨b, hb⟩ := h.bddAbove
  refine ⟨a, b + 1, top_le_iff.1 ?_, le_bot_iff.1 (iSup₂_le fun n hn => ?_)⟩
  · rw [← FDComod.iSup_weightSpace ψ V]
    refine iSup_le fun n => ?_
    by_cases hn : FDComod.weightSpace ψ V n = ⊥
    · exact hn.trans_le bot_le
    · exact fun v hv => mem_weightsGE (ha hn) hv
  · by_contra h'
    have := hb fun h => h' h.le
    omega

/-- Products add the bounds on the weights. -/
theorem apply_tmul_mem_weightsGE {M N : FDComod k A} (f : M ⊗ N ⟶ V) {p q : ℤ} {x : M} {y : N}
    (hx : x ∈ weightsGE ψ M p) (hy : y ∈ weightsGE ψ N q) :
    FDComod.Hom.toLinearMap f (x ⊗ₜ[k] y) ∈ weightsGE ψ V (p + q) := by
  let g : M →ₗ[k] N →ₗ[k] V := TensorProduct.curry (FDComod.Hom.toLinearMap f)
  suffices h : weightsGE ψ M p ≤ (weightsGE ψ V (p + q)).comap (g.flip y) from h hx
  refine iSup₂_le fun a ha x hx => ?_
  suffices h : weightsGE ψ N q ≤ (weightsGE ψ V (p + q)).comap (g x) from h hy
  refine iSup₂_le fun b hb y hy => ?_
  exact mem_weightsGE (add_le_add ha hb)
    (FDComod.map_mem_weightSpace ψ f (FDComod.tmul_mem_weightSpace_tensorObj ψ hx hy))

end Cocharacter

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ}

/-- **The attractor of a one-parameter group keeps the filtration** by its weights. -/
theorem act_mem_weightsGE {V : FDComod k (ParabolicFunctions φ l)}
    (f : ParabolicFunctions φ l →ₗ[k] k) {m : ℤ} {v : V}
    (hv : v ∈ weightsGE (parabolicCocharacter φ l) V m) :
    FDComod.act f V v ∈ weightsGE (parabolicCocharacter φ l) V m := by
  suffices h : weightsGE (parabolicCocharacter φ l) V m ≤
    (weightsGE (parabolicCocharacter φ l) V m).comap (FDComod.act f V) from h hv
  refine iSup₂_le fun n hn v hv => ?_
  obtain ⟨g, hg, hsum⟩ := FDComod.exists_finsupp_weight (parabolicCocharacter φ l) V
    (FDComod.act f V v)
  rw [Submodule.mem_comap, ← hsum]
  refine Submodule.sum_mem _ fun r hr => ?_
  rcases lt_or_ge r n with h | h
  · have h₁ := congrArg (fun e => FDComod.act e.ofConv V v)
      (weightConv_mul_mul_eq_zero φ l h (toConv f))
    have hw (r : ℤ) : (weightConv (parabolicCocharacter φ l) k r).ofConv =
      FDComod.weightFunctional (parabolicCocharacter φ l) r := LinearMap.ext fun _ => rfl
    simp only [FDComod.act_mul, LinearMap.comp_apply, hw, FDComod.act_weightFunctional_eq _ V hv,
      if_true] at h₁
    rw [← hsum, Finsupp.sum, map_sum] at h₁
    simp only [FDComod.act_weightFunctional_eq _ V (hg _), Finset.sum_ite_eq', if_pos hr] at h₁
    rw [h₁.trans (LinearMap.congr_fun (FDComod.act_zero V) v)]
    exact zero_mem _
  · exact mem_weightsGE (hn.trans h) (hg r)

end MainEquivalence

end
