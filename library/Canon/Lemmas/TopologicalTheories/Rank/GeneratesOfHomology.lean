/-
Loops that carry the first homology generate, and maps that kill it kill abelian characters.
-/
import Canon.Lemmas.TopologicalTheories.Rank.DerivedDepth
import Canon.Lemmas.TopologicalTheories.Rank.InfectionModule.Loops
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.FundamentalGroup.UnionGeneration

/-!
# Generators read from first homology

A loop whose first homology map is surjective generates the abelianised fundamental group, and a
map that is zero on first homology is trivial on it.

## Main results

* `FarTopology.Rank.generates_of_surjective`, `FarTopology.Rank.killsAbelian_of_map_eq_zero`.
-/

open CategoryTheory AlgebraicTopology Function

noncomputable section

namespace FarTopology.Rank

/-- **A loop that carries the first homology generates.** -/
theorem generates_of_surjective {M : Type} [TopologicalSpace M] [PathConnectedSpace M]
    (μ : C(Circle, M)) (h : Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom μ))) : Generates μ := by
  refine ⟨inferInstance, fun A _ χ hχ => MonoidHom.ext fun g => ?_⟩
  let ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  have : PathConnectedSpace Circle :=
    Function.Surjective.pathConnectedSpace Circle.exp_surjective Circle.exp.continuous
  obtain ⟨v, hv⟩ := h (Hurewicz.loopClass ψ (μ 1) (Additive.ofMul g))
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective ψ (1 : Circle) v
  have hv' : Hurewicz.loopClass ψ (μ 1)
      (Additive.ofMul (FundamentalGroup.map μ 1 p.toMul)) =
      Hurewicz.loopClass ψ (μ 1) (Additive.ofMul g) :=
    (Hurewicz.loopClass_map ψ μ 1 p).symm.trans hv
  have hab := (Hurewicz.loopClass_eq_iff ψ _ _ _).1 hv'
  obtain ⟨k, hk⟩ := InfectionModule.exists_eq_zpow p.toMul
  have h1 := congrArg (Abelianization.lift χ) hab
  rw [Abelianization.lift_apply_of, Abelianization.lift_apply_of, hk, map_zpow, map_zpow] at h1
  refine h1.symm.trans ?_
  rw [InfectionModule.map_circleClass, show χ (loopClass μ) = 1 from hχ, one_zpow,
    MonoidHom.one_apply]

/-- **A map that is zero on first homology is trivial on abelian characters.** -/
theorem killsAbelian_of_map_eq_zero {P W : Type} [TopologicalSpace P] [TopologicalSpace W]
    [PathConnectedSpace W] (e : C(P, W))
    (h : ∀ v, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e)).hom v = 0) : KillsAbelian e :=
  fun p _ _ χ => MonoidHom.ext fun g =>
    MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker χ (map_mem_commutator e h p g))

end FarTopology.Rank

end
