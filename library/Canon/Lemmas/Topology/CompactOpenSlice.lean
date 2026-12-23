import Mathlib.Topology.CompactOpen

/-!
# Two continuity lemmas for the compact-open topology

* For a continuous map `c : E × T → E'` with `T` locally compact, the map
  `C(E', Z) × T → C(E, Z)` sending `(f, s)` to `e ↦ f (c (e, s))` is continuous. No local
  compactness of `E` or `E'` is needed, which makes this usable where the joint continuity of
  composition fails.
* Extending a map on `A` to the disjoint union `A ⊕ B` by a constant on `B` is continuous.
-/

open Set Topology

namespace ContinuousMap

variable {E E' T Z : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace T]
  [TopologicalSpace Z]

/-- The slice `e ↦ c (e, s)` of a continuous map `c : E × T → E'` at a parameter `s`. -/
def slice (c : C(E × T, E')) (s : T) : C(E, E') :=
  c.comp ((ContinuousMap.id E).prodMk (ContinuousMap.const E s))

/-- The slice of a continuous map `c : E × T → E'` at a parameter `s` takes a point `e` to `c (e,
s)`. -/
@[simp]
theorem slice_apply (c : C(E × T, E')) (s : T) (e : E) : c.slice s e = c (e, s) := rfl

/-- Precomposition with the slices of a continuous map `c : E × T → E'` is jointly continuous in
the map and the parameter, when the parameter space is locally compact. -/
theorem continuous_comp_slice [LocallyCompactSpace T] (c : C(E × T, E')) :
    Continuous fun p : C(E', Z) × T => p.1.comp (c.slice p.2) := by
  refine continuous_compactOpen.2 fun K hK U hU => isOpen_iff_mem_nhds.2 ?_
  rintro ⟨f₀, s₀⟩ h₀
  have hW : IsOpen {q : E × T | f₀ (c q) ∈ U} := hU.preimage (f₀.continuous.comp c.continuous)
  obtain ⟨A, B, -, hB, hKA, hsB, hAB⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW
      (fun q hq => by
        obtain ⟨e, s⟩ := q
        obtain ⟨he, hs⟩ := hq
        obtain rfl : s = s₀ := hs
        exact h₀ he)
  obtain ⟨J, hJ, hsJ, hJB⟩ := exists_compact_subset hB (hsB rfl)
  have hK' : IsCompact (c '' (K ×ˢ J)) := (hK.prod hJ).image c.continuous
  have hmem : {f : C(E', Z) | MapsTo f (c '' (K ×ˢ J)) U} ×ˢ interior J ∈ 𝓝 (f₀, s₀) := by
    refine prod_mem_nhds ((isOpen_setOfPred_mapsTo hK' hU).mem_nhds ?_)
      (isOpen_interior.mem_nhds hsJ)
    rintro _ ⟨q, hq, rfl⟩
    exact hAB (mk_mem_prod (hKA hq.1) (hJB hq.2))
  refine Filter.mem_of_superset hmem ?_
  rintro ⟨f, s⟩ ⟨hf, hs⟩ e he
  exact hf ⟨(e, s), mk_mem_prod he (interior_subset hs), rfl⟩

/-- Extending a continuous map on `A` to the disjoint union `A ⊕ B` by the constant `z₀` on `B`
is continuous for the compact-open topologies. -/
theorem continuous_sumElim_const {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (z₀ : Z) :
    Continuous fun f : C(A, Z) =>
      (⟨Sum.elim f fun _ : B => z₀, f.continuous.sumElim continuous_const⟩ : C(A ⊕ B, Z)) := by
  refine continuous_compactOpen.2 fun K hK U hU => ?_
  have h : {f : C(A, Z) | MapsTo (⟨Sum.elim f fun _ : B => z₀,
        f.continuous.sumElim continuous_const⟩ : C(A ⊕ B, Z)) K U} =
      {f : C(A, Z) | MapsTo f (Sum.inl ⁻¹' K) U} ∩ {_f : C(A, Z) | ∀ b : B, Sum.inr b ∈ K → z₀ ∈ U} := by
    ext f
    constructor
    · intro hf
      exact ⟨fun a ha => hf ha, fun b hb => hf hb⟩
    · rintro ⟨hf, hb⟩ (a | b) hx
      · exact hf hx
      · exact hb b hx
  rw [h]
  exact (isOpen_setOfPred_mapsTo (IsClosedEmbedding.inl.isCompact_preimage hK) hU).inter
    isOpen_const

end ContinuousMap
