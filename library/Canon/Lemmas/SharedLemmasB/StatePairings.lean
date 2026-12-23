/-
The maps of decorated cobordisms and the universal pairing.
-/
import Canon.CGP.UniversalPairing

/-!
# Disjoint unions, cobordism maps and the universal pairing

The vector spaces `V(S)` of decorated surfaces come with the maps of the disjoint union, with the
maps of decorated cobordisms and with the pairing of the universal construction. The first are the
maps of the lax monoidal structure, and the second are the adjoints of the composition of
decorated cobordisms for the pairing.

## Main results

* `isUnionMap_iff`: the disjoint union map is that of the lax monoidal structure.
* `isStateMap_iff`: the map of a decorated cobordism is the adjoint of the gluing to it.
-/

noncomputable section

namespace SharedLemmasB.StatePairings

open CGP
open scoped TensorProduct

variable {r : ℕ} [NeZero r] {S T : DecoratedSurface r}

/-- A bilinear map is the disjoint union map exactly when it is the one of the lax monoidal
structure. -/
theorem isUnionMap_iff {u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T)} :
    IsUnionMap u ↔ u = TensorProduct.curry ((SymmetricCob.tqftDisjointUnion r).union S T) := by
  refine ⟨fun h => ?_, fun h => h ▸ (SymmetricCob.tqftDisjointUnion r).isUnionMap S T⟩
  refine StateSpace.linearMap_ext fun M => StateSpace.linearMap_ext fun N => ?_
  have := M.1.2
  have := N.1.2
  obtain ⟨X, hX⟩ := M.2.exists_isDisjointUnion N.2
  exact (h _ _ M.2 N.2 X hX).trans
    ((SymmetricCob.tqftDisjointUnion r).isUnionMap S T _ _ M.2 N.2 X hX).symm

/-- The class in `V′(S)` of a decorated cobordism from `S` to a surface without points. -/
abbrev coClass (N : Cofilling S) : UniversalConstruction.coSpace (pairingNumber (S := S)) :=
  Submodule.Quotient.mk (Finsupp.single N 1)

/-- The pairing of the class of `N` with the class of a combination. -/
theorem statePairing_coClass (N : Cofilling S) (x : Filling S →₀ ℂ) :
    statePairing S (coClass N) (Submodule.Quotient.mk x) =
      Finsupp.linearCombination ℂ (pairingNumber N) x :=
  LinearMap.congr_fun ((Finsupp.linearCombination_single ℂ _ _).trans (one_smul ℂ _)) x

/-- The pairing of two classes is the value of `Z` on a gluing. -/
theorem statePairing_of {E : DecoratedSurface r} [hE : IsEmpty E.surface.carrier] (N : Cofilling S)
    (W : DecoratedCobordism E S) (X : DecoratedCobordism E N.1.1) (hX : W.IsGluing N.2 X) :
    statePairing S (coClass N) (StateSpace.of W) = soleValue {v | X.IsValue v} :=
  (statePairing_coClass N _).trans <| (Finsupp.linearCombination_single ℂ _ _).trans <|
    (one_smul ℂ _).trans <| congrArg soleValue <| pairingValues_eq N.2 ⟨⟨E, hE⟩, W⟩ hX

/-- When `Z` is single valued, a vector whose pairings vanish is zero. -/
theorem eq_zero_of_statePairing (hZ : IsSingleValued r) {v : StateSpace r S}
    (h : ∀ N, statePairing S (coClass N) v = 0) : v = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  rintro E N ⟨z, hz⟩
  have he : z = pairingNumber (⟨E, N⟩ : Cofilling S) := funext fun M => by
    have := E.2
    change z M = soleValue (pairingValues N M)
    rcases (hz M).1 with h₁ | ⟨h₁, h₂⟩
    · rw [(subsingleton_pairingValues hZ N M).eq_singleton_of_mem h₁, soleValue_singleton]
    · rw [h₂, soleValue, dif_neg]
      rintro ⟨v, hv⟩
      exact Set.singleton_ne_empty v (hv ▸ h₁)
  exact he ▸ (statePairing_coClass _ x).symm.trans (h _)

/-- When `Z` is single valued, a linear map is the map `V(M)` of a decorated cobordism `M` exactly
when it is adjoint to the gluing of `M`: the pairing of `N` with the image of a vector is that of
`N ∘ M` with the vector. -/
theorem isStateMap_iff (hZ : IsSingleValued r) {M : DecoratedCobordism S T}
    {f : StateSpace r S →ₗ[ℂ] StateSpace r T} :
    IsStateMap M f ↔ ∀ (N : Cofilling T) (X : DecoratedCobordism S N.1.1), M.IsGluing N.2 X →
      ∀ v, statePairing T (coClass N) (f v) = statePairing S (coClass ⟨N.1, X⟩) v := by
  have key {E : DecoratedSurface r} [hE : IsEmpty E.surface.carrier] (W : DecoratedCobordism E S)
      {Y : DecoratedCobordism E T} (hY : W.IsGluing M Y) (N : Cofilling T)
      {X : DecoratedCobordism S N.1.1} (hX : M.IsGluing N.2 X) :
      statePairing T (coClass N) (StateSpace.of Y) =
        statePairing S (coClass ⟨N.1, X⟩) (StateSpace.of W) := by
    obtain ⟨P, hP⟩ := Y.exists_isGluing N.2
    rw [statePairing_of N Y P hP, statePairing_of ⟨N.1, X⟩ W P (hY.assoc hX hP)]
  refine ⟨fun h N X hX v => ?_, fun h E _ W Y hY => ?_⟩
  · revert v
    refine LinearMap.congr_fun (StateSpace.linearMap_ext (f := statePairing T (coClass N) ∘ₗ f)
      fun W => ?_)
    have := W.1.2
    obtain ⟨Y, hY⟩ := W.2.exists_isGluing M
    exact (congrArg (statePairing T (coClass N)) (h _ W.2 Y hY)).trans (key W.2 hY N hX)
  · refine sub_eq_zero.1 (eq_zero_of_statePairing hZ fun N => ?_)
    obtain ⟨X, hX⟩ := M.exists_isGluing N.2
    rw [map_sub, h N X hX, key W hY N hX, sub_self]

end SharedLemmasB.StatePairings
