/-
Weights of finite-dimensional representations of the restricted quantum group in finite type:
maximal weights, and the weights of quotients and of subrepresentations.
-/
import Canon.Lemmas.Tilting.General.QuotientRange

/-!
# Maximal weights

Let `U` be the restricted quantum group of a Cartan datum at a unit `ζ` of a field, and write
`y ≤ x` for two weights when `x - y` is a sum of simple roots.

* `QuantumGroup.CartanDatum.IsFiniteType.eq_of_sub_mem_closure`: in finite type, `y ≤ x` and
  `x ≤ y` imply `x = y`.
* `QuantumGroup.RestrictedUq.eq_of_mem_weightSpace_of_mem_weightSpace`: a nonzero vector has at
  most one weight.
* `QuantumGroup.RestrictedUq.weightSpace_ne_bot_of_surjective`,
  `QuantumGroup.RestrictedUq.weightSpace_ne_bot_of_injective`: the weights of a quotient of a
  representation of type 1, and those of a subrepresentation, are weights of the
  representation.
* `QuantumGroup.RestrictedUq.IsTypeOne.exists_weightSpace_ne_bot`: a nonzero representation of
  type 1 has a weight.
* `QuantumGroup.RestrictedUq.exists_maximal_weight_ge`: in finite type every weight of a
  finite-dimensional representation lies below a maximal weight.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- In finite type the order of the weights by sums of simple roots is antisymmetric: two
weights each of which is the other plus a sum of simple roots are equal. -/
theorem IsFiniteType.eq_of_sub_mem_closure (hC : C.IsFiniteType) {x y : I → ℤ}
    (h : x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot))
    (h' : y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) : x = y :=
  sub_eq_zero.1 (hC.eq_zero_of_mem_closure_of_neg_mem h (by rwa [neg_sub]))

end QuantumGroup.CartanDatum

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}

/-- Over a field a nonzero vector has at most one weight. -/
theorem eq_of_mem_weightSpace_of_mem_weightSpace {x y : I → ℤ} {v : V}
    (hx : v ∈ weightSpace ρ x) (hy : v ∈ weightSpace ρ y) (hv : v ≠ 0) : x = y := by
  by_contra hne
  exact hv (Submodule.disjoint_def.1 ((iSupIndep_weightSpace ρ).pairwiseDisjoint hne) v hx hy)

/-- A weight of the image of a representation of type 1 under a surjective homomorphism is a
weight of the representation. -/
theorem weightSpace_ne_bot_of_surjective {f : V →ₗ[k] W} (hf : Hopf.IsRepHom ρ σ f)
    (hs : Function.Surjective f) (h : IsTypeOne ρ) {x : I → ℤ} (hx : weightSpace σ x ≠ ⊥) :
    weightSpace ρ x ≠ ⊥ := by
  intro h0
  rw [← h.map_weightSpace_eq hf hs x, h0, Submodule.map_bot] at hx
  exact hx rfl

/-- A weight of a representation that embeds in a second one is a weight of the second. -/
theorem weightSpace_ne_bot_of_injective {f : V →ₗ[k] W} (hf : Hopf.IsRepHom ρ σ f)
    (hi : Function.Injective f) {x : I → ℤ} (hx : weightSpace ρ x ≠ ⊥) :
    weightSpace σ x ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hx
  exact (Submodule.ne_bot_iff _).2 ⟨f v, map_weightSpace_le hf x ⟨v, hv, rfl⟩,
    fun h0 => hv0 (hi (by rw [h0, map_zero]))⟩

/-- A nonzero representation of type 1 has a weight. -/
theorem IsTypeOne.exists_weightSpace_ne_bot [Nontrivial V] (h : IsTypeOne ρ) :
    ∃ x : I → ℤ, weightSpace ρ x ≠ ⊥ := by
  by_contra hcon
  push Not at hcon
  unfold IsTypeOne at h
  rw [iSup_congr hcon, iSup_bot] at h
  exact not_subsingleton V ((Submodule.subsingleton_iff k).1 (subsingleton_of_bot_eq_top h))

variable [Fintype I]

/-- For a Cartan datum of finite type, every weight `y` of a finite-dimensional representation
lies below a maximal weight `x` of it: `x - y` is a sum of simple roots, and no weight other
than `x` is `x` plus a sum of simple roots. -/
theorem exists_maximal_weight_ge (hC : C.IsFiniteType) [Module.Finite k V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) {y : I → ℤ}
    (hy : weightSpace ρ y ≠ ⊥) :
    ∃ x : I → ℤ, weightSpace ρ x ≠ ⊥ ∧
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) ∧
      ∀ z : I → ℤ, weightSpace ρ z ≠ ⊥ →
        z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x := by
  classical
  have hfin := finite_setOf_weightSpace_ne_bot ρ
  -- among the weights above `y`, take one with the least number of weights above it
  have hyT : y ∈ hfin.toFinset.filter
      (fun z => z - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :=
    Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hy, by rw [sub_self]; exact zero_mem _⟩
  obtain ⟨x, hxT, hmin⟩ := Finset.exists_min_image _
    (fun z => (hfin.toFinset.filter
      (fun w => w - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot))).card) ⟨y, hyT⟩
  obtain ⟨hxS, hxy⟩ := Finset.mem_filter.1 hxT
  refine ⟨x, hfin.mem_toFinset.1 hxS, hxy, fun z hz hzx => ?_⟩
  have hzT : z ∈ hfin.toFinset.filter
      (fun z => z - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :=
    Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hz, by
      have := add_mem hzx hxy
      rwa [sub_add_sub_cancel] at this⟩
  have hsub : hfin.toFinset.filter
        (fun w => w - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) ⊆
      hfin.toFinset.filter
        (fun w => w - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) := by
    intro w hw
    obtain ⟨hwS, hwz⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨hwS, by
      have := add_mem hwz hzx
      rwa [sub_add_sub_cancel] at this⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (hmin z hzT)
  have hx' : x ∈ hfin.toFinset.filter
      (fun w => w - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) := by
    rw [heq]
    exact Finset.mem_filter.2 ⟨hxS, by rw [sub_self]; exact zero_mem _⟩
  exact hC.eq_of_sub_mem_closure hzx (Finset.mem_filter.1 hx').2

end QuantumGroup.RestrictedUq
