/-
Every Floer group of a based three-manifold is the direct limit, by naturality.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.VertexExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.Proofs.HomologySystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops
import Canon.StatementNotions.FloerLimit

/-!
# The Floer groups and their direct limit

By naturality the maps of moves form a transitive system of isomorphisms.  So the direct limit of
the Floer groups along the moves is each one of them: every Floer group maps isomorphically to it,
and the isomorphisms of the system are those that the limit gives.

## Main results

* `StatementNotions.FloerLimit.bijective`: the maps to the limit are isomorphisms.
* `StatementNotions.FloerLimit.exists_isTransitiveSystem`: the isomorphisms of the groups.
-/

open FloerAnalysis HeegaardFloer FurtherProofs.FloerNaturality

open scoped DirectSum Polynomial

namespace StatementNotions.FloerLimit

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}

private theorem of_apply_eq (hΦ : IsJoinedSystem Φ) (n n' : FloerVertex X f s) (x : n.floerGroup) :
    FloerLimit.of n' (Φ n n' x) = FloerLimit.of n x := by
  classical
  induction hΦ.joined n n' with
  | refl => rw [hΦ.isTransitiveSystem.1, LinearEquiv.refl_apply]
  | @tail b c _ h ih =>
    rw [← ih, ← hΦ.isTransitiveSystem.2 n b c, LinearEquiv.trans_apply]
    exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨b, c, _, _, h, rfl⟩)

private theorem exists_isJoinedSystem' :
    ∃ Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsJoinedSystem Φ :=
  have := nonempty_floerVertex X f s FloerTheory.GenericPaths.nonempty_genericPaths
  exists_isJoinedSystem (hasNaturalityMaps s).exists_map (hasNaturalityMaps s).areHomotopic

/-- **Every Floer group maps isomorphically to the direct limit.** -/
theorem bijective (n : FloerVertex X f s) : Function.Bijective (FloerLimit.of n) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_isJoinedSystem' (X := X) (f := f) (s := s)
  let F : (⨁ k : FloerVertex X f s, k.floerGroup) →ₗ[(ZMod 2)[X]] n.floerGroup :=
    DirectSum.toModule _ _ _ fun k => (Φ k n).toLinearMap
  have hF (k : FloerVertex X f s) (x : k.floerGroup) :
      F (DirectSum.lof (ZMod 2)[X] _ (fun k : FloerVertex X f s => k.floerGroup) k x) = Φ k n x :=
    DirectSum.toModule_lof _ _ _
  let G : FloerLimit X f s →ₗ[(ZMod 2)[X]] n.floerGroup :=
    Submodule.liftQ _ F <| Submodule.span_le.2 <| by
      rintro _ ⟨k, k', m, x, hm, rfl⟩
      obtain rfl := hΦ.eq_of_isStepMap k k' m hm
      exact (map_sub F _ _).trans (sub_eq_zero.2 ((hF k' _).trans
        ((LinearEquiv.congr_fun (hΦ.isTransitiveSystem.2 k k' n) x).trans (hF k x).symm)))
  have hG (k : FloerVertex X f s) (x : k.floerGroup) : G (FloerLimit.of k x) = Φ k n x := hF k x
  refine Function.bijective_iff_has_inverse.2 ⟨G, fun x => ?_, fun y => ?_⟩
  · rw [hG, hΦ.isTransitiveSystem.1, LinearEquiv.refl_apply]
  · have h : FloerLimit.of n ∘ₗ G = LinearMap.id :=
      Submodule.linearMap_qext _ (DirectSum.linearMap_ext _ fun k => LinearMap.ext fun x =>
        (congrArg (FloerLimit.of n) (hG k x)).trans (of_apply_eq hΦ k n x))
    exact LinearMap.congr_fun h y

/-- **The isomorphisms of the Floer groups.**  There are isomorphisms `Φ` that compose, contain the
maps of all moves and agree with the maps to the direct limit. -/
theorem exists_isTransitiveSystem (X : BasedThreeManifold) (f : Flavour) (s : X.SpinClass) :
    ∃ Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsTransitiveSystem Φ ∧ (∀ n n' m, IsStepMap n n' m → m = (Φ n n').toLinearMap) ∧
        ∀ n n' x x', Φ n n' x = x' ↔ FloerLimit.of n x = FloerLimit.of n' x' := by
  obtain ⟨Φ, hΦ⟩ := exists_isJoinedSystem' (X := X) (f := f) (s := s)
  exact ⟨Φ, hΦ.isTransitiveSystem, hΦ.eq_of_isStepMap, fun n n' x x' => by
    rw [← of_apply_eq hΦ n n' x, (bijective n').1.eq_iff]⟩

end StatementNotions.FloerLimit
