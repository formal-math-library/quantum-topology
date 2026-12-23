import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv

/-!
# Maps out of a contractible space

For a contractible space `E`, the constant maps form a deformation retract of the space `C(E, X)`
of all maps with the compact-open topology, with no assumption of local compactness on `E`:
the inclusion of `X` as the constant maps is a homotopy equivalence.

## Main results

* `ContinuousMap.continuous_comp_curry`: for a homotopy `c : I × E → E`, the map
  `(t, f) ↦ f ∘ c (t, ·)` is continuous on `I × C(E, X)`.
* `ContinuousMap.exists_homotopyEquiv_const`: the inclusion of the constant maps is a homotopy
  equivalence `X ≃ₕ C(E, X)` when `E` is contractible.
-/

open Set Topology unitInterval

namespace ContinuousMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- Composition with the stages of a homotopy of self-maps of `E` is jointly continuous in the
time and in the map out of `E`, for the compact-open topology. -/
theorem continuous_comp_curry (c : C(I × E, E)) :
    Continuous fun p : I × C(E, X) => p.2.comp (c.curry p.1) := by
  refine continuous_compactOpen.2 fun K hK U hU => isOpen_iff_mem_nhds.2 ?_
  rintro ⟨t₀, f₀⟩ h₀
  have hn : IsOpen {q : I × E | f₀ (c q) ∈ U} := hU.preimage (f₀.continuous.comp c.continuous)
  have hsub : ({t₀} : Set I) ×ˢ K ⊆ {q : I × E | f₀ (c q) ∈ U} := by
    rintro ⟨t, e⟩ ⟨ht, he⟩
    obtain rfl : t = t₀ := ht
    exact h₀ he
  obtain ⟨u, v, hu, -, htu, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hn hsub
  obtain ⟨L, hL, htL, hLu⟩ := exists_compact_subset hu (htu rfl)
  have hK' : IsCompact (c '' (L ×ˢ K)) := (hL.prod hK).image c.continuous
  have hf₀ : MapsTo f₀ (c '' (L ×ˢ K)) U := by
    rintro _ ⟨⟨t, e⟩, ⟨ht, he⟩, rfl⟩
    exact huv ⟨hLu ht, hKv he⟩
  have hmem : interior L ×ˢ {f : C(E, X) | MapsTo f (c '' (L ×ˢ K)) U} ∈ 𝓝 (t₀, f₀) :=
    prod_mem_nhds (isOpen_interior.mem_nhds htL)
      ((isOpen_setOfPred_mapsTo hK' hU).mem_nhds hf₀)
  refine Filter.mem_of_superset hmem ?_
  rintro ⟨t, f⟩ ⟨ht, hf⟩ e he
  exact hf ⟨(t, e), ⟨interior_subset ht, he⟩, rfl⟩

/-- The inclusion of a space `X` as the constant maps out of a contractible space `E` is a
homotopy equivalence onto the space of all maps from `E` to `X`. -/
theorem exists_homotopyEquiv_const (E X : Type*) [TopologicalSpace E] [TopologicalSpace X]
    [ContractibleSpace E] : ∃ h : X ≃ₕ C(E, X), ∀ x, h x = const E x := by
  obtain ⟨e₀, ⟨H⟩⟩ := id_nullhomotopic E
  let F : Homotopy (ContinuousMap.id C(E, X))
      ((⟨const E, continuous_const'⟩ : C(X, C(E, X))).comp
        ⟨fun f => f e₀, continuous_eval_const e₀⟩) :=
    { toFun := fun p => p.2.comp (H.toContinuousMap.curry p.1)
      continuous_toFun := continuous_comp_curry H.toContinuousMap
      map_zero_left := fun f => by
        ext e
        simp
      map_one_left := fun f => by
        ext e
        simp }
  exact ⟨{ toFun := ⟨const E, continuous_const'⟩
           invFun := ⟨fun f => f e₀, continuous_eval_const e₀⟩
           left_inv := by
             have : (⟨fun f => f e₀, continuous_eval_const e₀⟩ : C(C(E, X), X)).comp
                 ⟨const E, continuous_const'⟩ = ContinuousMap.id X := by
               ext x
               rfl
             rw [this]
           right_inv := ⟨F.symm⟩ }, fun x => rfl⟩

end ContinuousMap
