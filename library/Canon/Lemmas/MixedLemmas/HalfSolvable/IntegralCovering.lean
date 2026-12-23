/-
The infinite cyclic covering of a space with infinite cyclic first homology.
-/
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.TopologicalTheories.CG.Piece.SurfaceLifts
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Topology.InfiniteCyclicCovering

/-!
# The infinite cyclic covering of a space with infinite cyclic first homology

A connected space with good local properties and infinite cyclic first homology has an infinite
cyclic covering, and the maps to the space whose loops are products of commutators lift to it.

## Main results

* `MixedLemmas.HalfSolvable.exists_isInfiniteCyclicCovering`: the covering and the lifts.
-/

open AlgebraicTopology CategoryTheory

namespace MixedLemmas.HalfSolvable

/-- **The infinite cyclic covering.**  It exists over a connected space whose first homology is
infinite cyclic, and the maps with loops in the commutator subgroup lift to it. -/
theorem exists_isInfiniteCyclicCovering {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    (l : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) ≃+ ℤ) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, X)) (t : E ≃ₜ E),
      IsInfiniteCyclicCovering p t ∧
        ∀ (S : Type) [TopologicalSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
          (f : C(S, X)) (s : S),
          (FundamentalGroup.map f s).range ≤ derivedSeries (FundamentalGroup X (f s)) 1 →
            ∃ F : C(S, E), p.comp F = f := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let a : Additive (Abelianization (FundamentalGroup X x₀)) ≃+ ℤ :=
    (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x₀).trans l
  let ψ : FundamentalGroup X x₀ →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicativeRight a.toAddMonoidHom).comp Abelianization.of
  have hψ : Function.Surjective ψ := fun k => by
    obtain ⟨g, hg⟩ : ∃ g, Abelianization.of g = Additive.toMul (a.symm (Multiplicative.toAdd k)) :=
      QuotientGroup.mk_surjective _
    refine ⟨g, ?_⟩
    change Multiplicative.ofAdd (a (Additive.ofMul (Abelianization.of g))) = k
    rw [hg, ofMul_toMul, AddEquiv.apply_symm_apply, ofAdd_toAdd]
  obtain ⟨E, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Multiplicative ℤ)
      ((MulOpposite.opMulEquiv (M := Multiplicative ℤ)).toMonoidHom.comp ψ) hX
  have hc : ContinuousConstSMul (Multiplicative ℤ) E := hp.toContinuousConstSMul
  let t : E ≃ₜ E := Homeomorph.smul (Multiplicative.ofAdd (1 : ℤ))
  have hpow : ∀ (n : ℤ) (a : E), (t ^ n) a = Multiplicative.ofAdd n • a := fun n a => by
    rw [Homeomorph.zpow_smul_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hE : PathConnectedSpace E := by
    refine hp.pathConnectedSpace_of_surjective e ?_
    rw [he]
    exact (MulOpposite.opMulEquiv (M := Multiplicative ℤ)).surjective.comp hψ
  refine ⟨E, inferInstance, ⟨p, hp.continuous⟩, t, ⟨hp.isCoveringMap, hp.surjective, hE,
    fun a b => ?_, fun n a hn => ?_⟩, fun S _ _ _ f s hf => ?_⟩
  · show p a = p b ↔ _
    rw [eq_comm, hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨Multiplicative.toAdd g, (hpow _ a).trans hg⟩
    · rintro ⟨n, hn⟩
      exact ⟨Multiplicative.ofAdd n, (hpow n a).symm.trans hn⟩
  · exact Multiplicative.ofAdd.injective (hp.eq_one_of_smul_eq ((hpow n a).symm.trans hn))
  · obtain ⟨y, hy⟩ := hp.surjective (f s)
    obtain ⟨F, -, hF, -⟩ := FarTopology.CG.exists_lift_of_range_le_derivedSeries
      (q := ⟨p, hp.continuous⟩) hp f (n := 0) hy hf
    exact ⟨F, hF⟩

end MixedLemmas.HalfSolvable
