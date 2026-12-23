/-
Neighbourhoods of tori in the symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Neighbourhoods of tori

The torus of a family of sets consists of the unordered tuples with one point in each set.  The
torus of disjoint compact sets has the tori of disjoint open sets as neighbourhoods, and a connected
set of tuples with points in disjoint open sets lies in their torus or does not meet it.

## Main results

* `SymmetricProductSpace.exists_torus_subset`: the neighbourhoods.
* `SymmetricProductSpace.subset_torus_of_isPreconnected`: connected sets of tuples.
-/

open Filter HeegaardFloer Set Topology

namespace SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The torus of disjoint compact sets has the tori of disjoint open sets as neighbourhoods. -/
theorem exists_torus_subset [T2Space S] {c : Fin d → Set S} (hc : ∀ j, IsCompact (c j))
    (hd : Pairwise (Function.onFun Disjoint c)) {N : Set (SymmetricProductSpace S d)}
    (hN : IsOpen N) (hcN : torus c ⊆ N) :
    ∃ U : Fin d → Set S, (∀ j, IsOpen (U j) ∧ c j ⊆ U j) ∧
      Pairwise (Function.onFun Disjoint U) ∧ torus U ⊆ N := by
  obtain ⟨V, hV, hVd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun j => 𝓝ˢ (c j))
    fun i j hij => separatedNhds_iff_disjoint.1 (.of_isCompact_isCompact (hc i) (hc j) (hd hij))
  have h : mk ⁻¹' N ∈ Filter.pi fun j => 𝓝ˢ (c j) := by
    refine mem_iff_ultrafilter.2 fun u hu => ?_
    have hx (j : Fin d) : ∃ x ∈ c j, Tendsto (fun p : Fin d → S => p j) u (𝓝 x) := by
      by_contra! hx
      have h1 : Disjoint (𝓝ˢ (c j)) (u.map fun p => p j) :=
        (hc j).disjoint_nhdsSet_left.2 fun x hxc =>
          (Ultrafilter.disjoint_iff_not_le.2 (hx x hxc)).symm
      exact Ultrafilter.disjoint_iff_not_le.1 h1.symm (le_pi.1 hu j)
    choose x hxc hx using hx
    exact tendsto_pi_nhds.2 hx ((hN.preimage mk.continuous).mem_nhds (hcN ⟨x, hxc, rfl⟩))
  obtain ⟨I, -, W, hW, hWN⟩ := mem_pi.1 h
  refine ⟨fun j => interior (V j ∩ W j), fun j => ⟨isOpen_interior,
    subset_interior_iff_mem_nhdsSet.2 (inter_mem (hV j) (hW j))⟩, fun i j hij => ?_, ?_⟩
  · exact (hVd hij).mono (interior_subset.trans inter_subset_left)
      (interior_subset.trans inter_subset_left)
  · rintro _ ⟨p, hp, rfl⟩
    exact hWN fun j _ => (interior_subset (hp j)).2

/-- A connected set of tuples with points in disjoint open sets, one of which has one point in each,
consists of such tuples. -/
theorem subset_torus_of_isPreconnected {U : Fin d → Set S} (hU : ∀ j, IsOpen (U j))
    (hd : Pairwise (Function.onFun Disjoint U)) {Q : Set (SymmetricProductSpace S d)}
    (hQ : IsPreconnected Q) (h : ∀ x ∈ Q, ∀ p ∈ points x, p ∈ ⋃ j, U j)
    (h0 : (Q ∩ torus U).Nonempty) : Q ⊆ torus U := by
  have hopen (σ : Fin d → Fin d) : IsOpen (torus fun j => U (σ j)) := by
    refine isOpenMap_mk _ ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => (hU (σ j)).preimage (continuous_apply j)
  refine hQ.subset_left_of_subset_union (v := ⋃ σ ∈ {σ : Fin d → Fin d | ¬ σ.Bijective},
    torus fun j => U (σ j)) (hopen id) (isOpen_biUnion fun σ _ => hopen σ) ?_ (fun x hx => ?_) h0
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hx
    obtain ⟨σ, hσ, p', hp', hpp'⟩ := mem_iUnion₂.1 hx
    obtain ⟨π, rfl⟩ := (mk_eq_mk_iff p p').1 hpp'.symm
    refine hσ ?_
    convert π.bijective using 1
    funext k
    by_contra hk
    exact disjoint_left.1 (hd hk) (hp' k) (hp (π k))
  · obtain ⟨p, rfl⟩ := mk_surjective x
    choose σ hσ using fun k => mem_iUnion.1 (h _ hx (p k) (mem_points_mk.2 ⟨k, rfl⟩))
    by_cases hb : σ.Bijective
    · refine .inl ⟨p ∘ (Equiv.ofBijective σ hb).symm, fun k => ?_,
        ((mk_eq_mk_iff _ _).2 ⟨_, rfl⟩).symm⟩
      have := hσ ((Equiv.ofBijective σ hb).symm k)
      rwa [show σ ((Equiv.ofBijective σ hb).symm k) = k from
        (Equiv.ofBijective σ hb).apply_symm_apply k] at this
    · exact .inr (mem_iUnion₂.2 ⟨σ, hb, p, hσ, rfl⟩)

end SymmetricProductSpace
