/-
The direct limit of the Floer groups of a based manifold is the group of each diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.Proofs.HomologySystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops
import Canon.StatementNotions.FloerLimit

/-!
# Naturality maps in the direct limit

By naturality the group of every diagram of a based manifold is the direct limit, and naturality
maps of the complexes do not change the elements of the limit.

## Main results

* `RefinedNotions.floerLimit_of_apply`: naturality maps.
* `RefinedNotions.bijective_floerLimit_of`: the group of a diagram.
-/

open HeegaardFloer FloerAnalysis FurtherProofs.FloerNaturality StatementNotions
open scoped Polynomial DirectSum

noncomputable section

namespace RefinedNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The canonical isomorphisms are induced by naturality maps and do not change the elements of the
direct limit. -/
private theorem exists_system (n₀ : FloerVertex X f s) :
    ∃ Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsJoinedSystem Φ ∧ ∀ n n', (∀ φ, IsNaturalityMap n n' φ →
        InducesOnHomology φ (Φ n n').toLinearMap) ∧
          ∀ a, FloerLimit.of n' (Φ n n' a) = FloerLimit.of n a := by
  have S : HasNaturalityMaps f s := hasNaturalityMaps s
  have : Nonempty (FloerVertex X f s) := ⟨n₀⟩
  obtain ⟨Φ, hΦ⟩ := exists_isJoinedSystem S.exists_map S.areHomotopic
  refine ⟨Φ, hΦ, fun n n' => ?_⟩
  have key : (∃ ψ, IsNaturalityMap n n' ψ ∧ InducesOnHomology ψ (Φ n n').toLinearMap) ∧
      ∀ a, FloerLimit.of n' (Φ n n' a) = FloerLimit.of n a := by
    induction hΦ.joined n n' with
    | refl =>
      rw [hΦ.isTransitiveSystem.1]
      exact ⟨⟨_, .refl n, .id⟩, fun a => rfl⟩
    | @tail b c _ h ih =>
      obtain ⟨⟨ψ, hψ, hi⟩, ih⟩ := ih
      obtain ⟨φ, hφ, hj⟩ := exists_isNaturalityMap_of_isStepMap S.exists_map S.areHomotopic h
      rw [← hΦ.isTransitiveSystem.2 n b c]
      exact ⟨⟨_, hψ.trans hφ, hj.comp hi⟩, fun a => Eq.trans ((Submodule.Quotient.eq _).2
        (Submodule.subset_span ⟨b, c, _, Φ n b a, h, rfl⟩)) (ih a)⟩
  obtain ⟨⟨ψ, hψ, hi⟩, ha⟩ := key
  exact ⟨fun φ hφ => inducesOnHomology_of_areHomotopic hi (S.areHomotopic _ _ _ _ hψ hφ), ha⟩

variable {n n' : FloerVertex X f s}

/-- **Naturality maps** do not change the element of the direct limit. -/
theorem floerLimit_of_apply {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsNaturalityMap n n' φ)
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : InducesOnHomology φ m)
    (a : n.floerGroup) : FloerLimit.of n' (m a) = FloerLimit.of n a := by
  obtain ⟨Φ, -, h⟩ := exists_system n
  rw [hm.unique ((h n n').1 φ hφ)]
  exact (h n n').2 a

variable (n) in
/-- **The group of a diagram** is the direct limit. -/
theorem bijective_floerLimit_of : Function.Bijective (FloerLimit.of n) := by
  classical
  obtain ⟨Φ, hΦ, h⟩ := exists_system n
  let F : (⨁ k : FloerVertex X f s, k.floerGroup) →ₗ[(ZMod 2)[X]] n.floerGroup :=
    DirectSum.toModule _ _ _ fun k => (Φ k n).toLinearMap
  have hF : ∀ k a, F (DirectSum.of (fun k : FloerVertex X f s => k.floerGroup) k a) = Φ k n a :=
    fun k a => DirectSum.toModule_lof _ _ _
  have hker : FloerLimit.relations (fun k k' : FloerVertex X f s => IsStepMap k k') ≤
      LinearMap.ker F := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, k', m, a, hm, rfl⟩
    have e := hΦ.eq_of_isStepMap k k' m hm
    subst e
    refine (map_sub F _ _).trans (sub_eq_zero.2 ((hF _ _).trans (Eq.trans ?_ (hF _ _).symm)))
    exact LinearEquiv.congr_fun (hΦ.isTransitiveSystem.2 k k' n) a
  let G : FloerLimit X f s →ₗ[(ZMod 2)[X]] n.floerGroup := Submodule.liftQ _ F hker
  refine ⟨Function.LeftInverse.injective (g := G) fun a => ?_, fun x => ⟨G x, ?_⟩⟩
  · refine (hF n a).trans ?_
    rw [hΦ.isTransitiveSystem.1]
    rfl
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    have e : FloerLimit.of n ∘ₗ F = Submodule.mkQ _ := DirectSum.linearMap_ext _ fun k =>
      LinearMap.ext fun a => (congrArg (FloerLimit.of n) (hF k a)).trans ((h k n).2 a)
    exact LinearMap.congr_fun e x

end RefinedNotions

end
