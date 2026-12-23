/-
Nodal curves of genus zero with one or two marks.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.MarkedTails

/-!
# Nodal curves of genus zero with few marks

A connected nodal curve of genus zero whose unstable components have a mark has few components.  It
is a sphere if it has one mark, and a sphere or two spheres with a node if it has two marks.

## Main results

* `StableMappingClass.Moduli.NodalCurve.card_connectedComponents_add_two_le`
* `StableMappingClass.Moduli.NodalCurve.exists_node`: two spheres with a node.
-/

open Set Function Topology

noncomputable section

namespace StableMappingClass.Moduli.NodalCurve

/-- A finite set is counted on the parts of a partition. -/
theorem sum_ncard_inter_preimage {X ι : Type*} [Fintype ι] (f : X → ι) {S : Set X}
    (hS : S.Finite) : ∑ k, (S ∩ f ⁻¹' {k}).ncard = S.ncard := by
  classical
  rw [ncard_eq_toFinset_card _ hS, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ncard_coe_finset, Finset.coe_filter]
  exact congrArg ncard (Set.ext fun x => by simp)

variable {n : ℕ} {C : NodalCurve n} [ConnectedSpace C.Glued]

/-- A component that is not everything is left through a node. -/
theorem exists_branch_mem {x y : C.carrier} (h : y ∉ connectedComponent x) :
    ∃ k b, C.branch (k, b) ∈ connectedComponent x ∧ C.branch (k, !b) ∉ connectedComponent x := by
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  by_contra! hin
  exact h ((C.eq_univ_of_branch_mem ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    ⟨x, mem_connectedComponent⟩ hin).symm.subset (mem_univ y))

/-- **The number of components** of a curve of genus zero whose unstable components have marks. -/
theorem card_connectedComponents_add_two_le (hgenus : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        0 + Nat.card (ConnectedComponents C.carrier))
    (hm : ∀ x, 2 * Surface.genus (connectedComponent x) +
      (C.specialSet ∩ connectedComponent x).ncard ≤ 2 → ∃ i, C.mark i ∈ connectedComponent x)
    (h1 : 1 < Nat.card (ConnectedComponents C.carrier)) :
    Nat.card (ConnectedComponents C.carrier) + 2 ≤ 2 * n := by
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  have hK : ∀ K : ConnectedComponents C.carrier, 3 ≤
      2 * Surface.genus {x // ConnectedComponents.mk x = K} +
        (C.specialSet ∩ ConnectedComponents.mk ⁻¹' {K}).ncard +
          (range C.mark ∩ ConnectedComponents.mk ⁻¹' {K}).ncard := by
    intro K
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    rw [connectedComponents_preimage_singleton, genus_component]
    by_cases hx : ∃ i, C.mark i ∈ connectedComponent x
    swap
    · have := mt (hm x) hx
      omega
    obtain ⟨i, hi⟩ := hx
    obtain ⟨L, hL⟩ := Fintype.exists_ne_of_one_lt_card (by rwa [← Nat.card_eq_fintype_card])
      (ConnectedComponents.mk x)
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
    obtain ⟨k, b, hb, -⟩ := exists_branch_mem fun h => hL (ConnectedComponents.coe_eq_coe'.2 h)
    have h2 : 1 ≤ (range C.mark ∩ connectedComponent x).ncard :=
      Nat.one_le_iff_ne_zero.2 (ncard_ne_zero_of_mem ⟨mem_range_self i, hi⟩ (toFinite _))
    have h3 : C.branch (k, b) ∉ range C.mark ∩ connectedComponent x := fun ⟨⟨l, hl⟩, _⟩ =>
      C.mark_ne_branch l (k, b) hl
    have h4 := ncard_le_ncard (t := C.specialSet ∩ connectedComponent x)
      (insert_subset ⟨.inl (mem_range_self (k, b)), hb⟩ (inter_subset_inter_left _
        subset_union_right)) (C.finite_specialSet.inter_of_left _)
    rw [ncard_insert_of_notMem h3 (toFinite _)] at h4
    omega
  have hle := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hK K
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_ncard_inter_preimage _ C.finite_specialSet, sum_ncard_inter_preimage _ (finite_range _),
    C.ncard_specialSet, ncard_range_of_injective C.injective_mark, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_fin] at hle
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hgenus
  rw [Nat.card_eq_fintype_card]
  omega

omit [ConnectedSpace C.Glued] in
/-- A curve of genus zero with one component is a sphere. -/
theorem connectedSpace_of_card_eq_one (hgenus : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        0 + Nat.card (ConnectedComponents C.carrier))
    (h1 : Nat.card (ConnectedComponents C.carrier) = 1) :
    ConnectedSpace C.carrier ∧ C.nodes = 0 ∧ Surface.genus C.carrier = 0 := by
  obtain ⟨_, ⟨K⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
  obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe K
  have : ConnectedSpace C.carrier := connectedSpace_iff_connectedComponent.2
    ⟨x, eq_univ_of_forall fun y => ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _)⟩
  rw [sum_genus_of_connected.1, sum_genus_of_connected.2] at hgenus
  exact ⟨this, by omega, by omega⟩

/-- **A curve of genus zero with two marks** and several components consists of two spheres with a
node, and each of them has a mark. -/
theorem exists_node {C : NodalCurve 2} [ConnectedSpace C.Glued]
    (hgenus : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        0 + Nat.card (ConnectedComponents C.carrier))
    (hm : ∀ x, 2 * Surface.genus (connectedComponent x) +
      (C.specialSet ∩ connectedComponent x).ncard ≤ 2 → ∃ i, C.mark i ∈ connectedComponent x)
    (h1 : 1 < Nat.card (ConnectedComponents C.carrier)) :
    ∃ b : Fin 2 → C.carrier, C.nodePairs = {s(b 0, b 1)} ∧
      (∀ k, b k ∈ connectedComponent (C.mark k)) ∧
        (∀ k, Surface.genus (connectedComponent (C.mark k)) = 0) ∧
          ∀ x, ∃! k, x ∈ connectedComponent (C.mark k) := by
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have h2 : Nat.card (ConnectedComponents C.carrier) = 2 := by
    have := card_connectedComponents_add_two_le hgenus hm h1
    omega
  obtain ⟨K, L, hKL, hu⟩ := Nat.card_eq_two_iff.1 h2
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
  obtain ⟨k, b, hb, hb'⟩ := exists_branch_mem fun h =>
    hKL (ConnectedComponents.coe_eq_coe'.2 h).symm
  have hN : C.nodes = 1 := by
    have := k.pos
    omega
  have hG : ∀ z, Surface.genus (connectedComponent z) = 0 := fun z => by
    let := Fintype.ofFinite (ConnectedComponents C.carrier)
    have h3 : ∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K} = 0 := by omega
    rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero_iff] at h3
    exact (genus_component z).symm.trans (h3 _ (Finset.mem_univ _))
  -- the two branches are in the two components
  set β : Bool → C.carrier := fun c => C.branch (k, c)
  have hβ : ∀ c c', β c ∈ connectedComponent (β c') → c = c' := by
    have h3 : β (!b) ∉ connectedComponent (β b) := by rwa [← connectedComponent_eq hb]
    intro c c' hc
    by_contra hcc
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    · obtain rfl : c' = !c := by cases c <;> cases c' <;> simp_all
      exact h3 (connectedComponent_eq hc ▸ mem_connectedComponent)
    · obtain rfl : c' = b := by cases b <;> cases c' <;> simp_all
      exact h3 hc
  have hall : ∀ z, ∃ c, z ∈ connectedComponent (β c) := fun z => by
    have h3 : ∀ w, w ∈ connectedComponent x ∨ w ∈ connectedComponent y := fun w =>
      (hu.symm.subset (mem_univ (ConnectedComponents.mk w))).imp ConnectedComponents.coe_eq_coe'.1
        ConnectedComponents.coe_eq_coe'.1
    rcases h3 z with hz | hz
    · exact ⟨b, connectedComponent_eq hb ▸ hz⟩
    · exact ⟨!b, connectedComponent_eq ((h3 _).resolve_left hb') ▸ hz⟩
  have hk : ∀ k', k' = k := fun k' => Fin.ext (by omega)
  have hmark : ∀ c, ∃ i, C.mark i ∈ connectedComponent (β c) := fun c => by
    by_contra! h
    obtain ⟨i, hi⟩ := hm (β c) (by
      have h3 : C.specialSet ∩ connectedComponent (β c) ⊆ {β c} := by
        rintro _ ⟨⟨⟨k', c'⟩, rfl⟩ | ⟨i, rfl⟩, hc⟩
        · obtain rfl := hk k'
          exact congrArg β (hβ c' c hc)
        · exact absurd hc (h i)
      have := ncard_le_ncard h3 (toFinite _)
      rw [ncard_singleton] at this
      rw [hG]
      omega)
    exact h i hi
  choose i hi using hmark
  have hinj : Injective i := fun c c' h => hβ c c' <| by
    rw [connectedComponent_eq (hi c'), ← h, ← connectedComponent_eq (hi c)]
    exact mem_connectedComponent
  have hsurj : Surjective i := ((Fintype.bijective_iff_injective_and_card i).2 ⟨hinj, rfl⟩).2
  choose κ hκ using hsurj
  have hκm : ∀ l, C.mark l ∈ connectedComponent (β (κ l)) := fun l => by
    have := hi (κ l)
    rwa [hκ] at this
  refine ⟨β ∘ κ, ?_, fun l => ?_, fun l => hG _, fun z => ?_⟩
  · have h01 : κ 0 ≠ κ 1 := fun h => zero_ne_one ((hκ 0).symm.trans ((congrArg i h).trans (hκ 1)))
    have h3 : s(β (κ 0), β (κ 1)) = s((C.node k).1, (C.node k).2) := by
      rcases h : κ 0 <;> rcases h' : κ 1
      exacts [absurd (h.trans h'.symm) h01, rfl, Sym2.eq_swap, absurd (h.trans h'.symm) h01]
    rw [comp_apply, comp_apply, h3]
    exact Subset.antisymm (range_subset_iff.2 fun k' => hk k' ▸ rfl)
      (singleton_subset_iff.2 (mem_range_self k))
  · rw [← connectedComponent_eq (hκm l)]
    exact mem_connectedComponent
  · obtain ⟨c, hc⟩ := hall z
    refine ⟨i c, (connectedComponent_eq (hi c)).subset hc, fun l hl => ?_⟩
    have h3 : z ∈ connectedComponent (β (κ l)) := connectedComponent_eq (hκm l) ▸ hl
    rw [hβ c (κ l) (by
      rw [connectedComponent_eq h3, ← connectedComponent_eq hc]
      exact mem_connectedComponent), hκ]

end StableMappingClass.Moduli.NodalCurve
