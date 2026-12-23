import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Primitives of cocycles on covers of simply connected sets

An open simply connected set covered by open preconnected sets carries, for each cocycle on the
pairs of members that meet, a function on the members whose quotients are the cocycle.

## Main results

* `Canon.exists_primitive`
-/

noncomputable section

open Set Topology Filter

namespace Canon

variable {X κ : Type*} [TopologicalSpace X] {S : Set X} {U : κ → Set X}

/-- A function on the members of a cover of a preconnected set that takes equal values on
members that meet is constant on the members that meet the set. -/
theorem eq_of_forall_meet (hS : IsPreconnected S) (hUo : ∀ j, IsOpen (U j))
    (hcov : S ⊆ ⋃ j, U j) {α : Type*} (c : κ → α)
    (hc : ∀ i j, (U i ∩ U j).Nonempty → c i = c j) {i j : κ} (hi : (U i ∩ S).Nonempty)
    (hj : (U j ∩ S).Nonempty) : c i = c j := by
  by_contra hne
  obtain ⟨p, -, hp, hp'⟩ := hS (⋃ k ∈ {k | c k = c i}, U k) (⋃ k ∈ {k | c k ≠ c i}, U k)
    (isOpen_biUnion fun k _ => hUo k) (isOpen_biUnion fun k _ => hUo k)
    (fun p hp => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hp)
      by_cases hki : c k = c i
      · exact .inl (mem_biUnion hki hk)
      · exact .inr (mem_biUnion hki hk))
    (hi.mono fun p hp => ⟨hp.2, mem_biUnion (show c i = c i from rfl) hp.1⟩)
    (hj.mono fun p hp => ⟨hp.2, mem_biUnion (show c j ≠ c i from Ne.symm hne) hp.1⟩)
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq] at hp hp'
  obtain ⟨k, hk, hpk⟩ := hp
  obtain ⟨l, hl, hpl⟩ := hp'
  exact hl ((hc k l ⟨p, hpk, hpl⟩).symm.trans hk)

variable {G : Type*} [Group G]

/-- On an open simply connected set covered by open preconnected sets every cocycle on the pairs
of members that meet is the quotient of a function on the members. -/
theorem exists_primitive [LocallyPathConnectedSpace X] (hS : IsOpen S) [SimplyConnectedSpace S]
    (hUo : ∀ j, IsOpen (U j)) (hUc : ∀ j, IsPreconnected (U j)) (hUS : ∀ j, U j ⊆ S)
    (hcov : S ⊆ ⋃ j, U j) (a : κ → κ → G)
    (ha : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → a i j * a j k = a i k) :
    ∃ b : κ → G, ∀ i j, (U i ∩ U j).Nonempty → a i j = b i * (b j)⁻¹ := by
  classical
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  obtain ⟨p₀⟩ : Nonempty S := (inferInstance : PathConnectedSpace S).nonempty
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  choose at_ hat using fun p : S => mem_iUnion.1 (hcov p.2)
  let Z : FiberBundleCore κ S G :=
    { baseSet := fun j => Subtype.val ⁻¹' U j
      isOpen_baseSet := fun j => (hUo j).preimage continuous_subtype_val
      indexAt := at_
      mem_baseSet_at := hat
      coordChange := fun i j _ g => g * a i j
      coordChange_self := fun i p hp g => by
        have h := ha i i i ⟨p.1, ⟨hp, hp⟩, hp⟩
        rw [mul_eq_left.1 h, mul_one]
      continuousOn_coordChange := fun i j =>
        ((continuous_of_discreteTopology (f := fun g : G => g * a i j)).comp
          continuous_snd).continuousOn
      coordChange_comp := fun i j k p hp g => by
        rw [mul_assoc, ha i j k ⟨p.1, hp⟩] }
  have cov : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → S) := FiberBundle.isCoveringMap
  obtain ⟨s, ⟨-, hs⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id S) p₀
    ⟨p₀, (1 : G)⟩ rfl
  have hproj : ∀ p, (s p).1 = p := congrFun hs
  -- the value of the section in the chart of a member is constant on it
  set v : κ → S → G := fun j p => (Z.localTriv j (s p)).2
  have hv : ∀ j (p q : S), p.1 ∈ U j → q.1 ∈ U j → v j p = v j q := fun j p q hp hq => by
    have hpre : IsPreconnected (Subtype.val ⁻¹' U j : Set S) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right (hUS j)]
        exact hUc j)
    refine hpre.constant ?_ hp hq
    refine continuous_snd.comp_continuousOn
      ((Z.localTriv j).continuousOn.comp s.continuous.continuousOn fun x hx => ?_)
    rw [Z.mem_localTriv_source]
    show ((s x).1 : S).1 ∈ U j
    rwa [hproj]
  refine ⟨fun j => if hj : ∃ p : S, p.1 ∈ U j then (v j hj.choose)⁻¹ else 1,
    fun i j ⟨p, hpi, hpj⟩ => ?_⟩
  have hi : ∃ q : S, q.1 ∈ U i := ⟨⟨p, hUS i hpi⟩, hpi⟩
  have hj : ∃ q : S, q.1 ∈ U j := ⟨⟨p, hUS i hpi⟩, hpj⟩
  have key : v i ⟨p, hUS i hpi⟩ * a i j = v j ⟨p, hUS i hpi⟩ := by
    simp only [v, FiberBundleCore.localTriv_apply]
    refine Z.coordChange_comp _ i j _ ⟨⟨?_, ?_⟩, ?_⟩ _ <;> rw [hproj]
    exacts [hat _, hpi, hpj]
  simp only [dif_pos hi, dif_pos hj, inv_inv]
  rw [hv i _ ⟨p, hUS i hpi⟩ hi.choose_spec hpi, hv j _ ⟨p, hUS i hpi⟩ hj.choose_spec hpj, ← key,
    inv_mul_cancel_left]

end Canon

end
