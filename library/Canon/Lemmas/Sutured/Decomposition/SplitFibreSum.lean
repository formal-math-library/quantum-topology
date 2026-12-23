/-
Periodic domains pushed along local homeomorphisms with finite fibres.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.Sutured.Decomposition.FibreSum

/-!
# Split functions summed over fibres

Let a local homeomorphism with finite fibres carry two sets upstairs into two sets downstairs.
The sum over the fibres of a function that splits along the sets upstairs and has compact support
off them splits along the sets downstairs: near a point, each sheet through the fibre gives a
continuous part off each set.

## Main results

* `FloerAnalysis.IsSplit.fibreSum`: the sum splits.
-/

open Set Filter Topology

namespace FloerAnalysis

variable {S T : Type*} [TopologicalSpace S] [T2Space S] [TopologicalSpace T] [T2Space T]
  {π : T → S}

/-- **The sum over the fibres of a split function splits.** -/
theorem IsSplit.fibreSum (hπ : IsLocalHomeomorph π) (hfib : ∀ q, (π ⁻¹' {q}).Finite)
    {A B : Set S} {A' B' : Set T} (hA : A' ⊆ π ⁻¹' A) (hB : B' ⊆ π ⁻¹' B) {φ : T → ℤ}
    (hφ : IsSplit A' B' φ) {K : Set T} (hK : IsCompact K)
    (hsupp : ∀ z, z ∉ K → π z ∉ A ∪ B → φ z = 0) : IsSplit A B (Sheet.fibreSum π φ) := by
  classical
  intro p
  choose e hze he using id hπ
  choose V hV hzV f g hf hg hfg using hφ
  let φ' : T → ℤ := (π ⁻¹' (A ∪ B))ᶜ.indicator φ
  set Z := (hfib p).toFinset
  have hZ : ∀ z ∈ Z, π z = p := fun z hz => (hfib p).mem_toFinset.1 hz
  have hsheet : ∀ z, π z = p → z ∈ (e z).source ∧ EqOn π (e z) (e z).source :=
    fun z _ => ⟨hze z, fun w _ => congrFun (he z) w⟩
  have hsum := Sheet.eventually_fibreSum_eq_sum (f := φ') hπ hK isOpen_univ
    (fun z hzK _ => by
      by_cases hz : π z ∈ A ∪ B
      · exact indicator_of_notMem (fun h : z ∈ (π ⁻¹' (A ∪ B))ᶜ => h hz) φ
      · exact (indicator_of_mem hz φ).trans (hsupp z hzK hz))
    (mem_univ p) (hfib p) hsheet
  have hnear : ∀ z ∈ Z, ∀ᶠ q in 𝓝 p, q ∈ (e z).target ∧ (e z).symm q ∈ V z := fun z hz => by
    have heq : e z z = p := (congrFun (he z) z).symm.trans (hZ z hz)
    have htgt : p ∈ (e z).target := heq ▸ (e z).map_source (hze z)
    have hlim : Tendsto (e z).symm (𝓝 p) (𝓝 z) := by
      have h := (e z).continuousAt_symm htgt
      rwa [ContinuousAt, show (e z).symm p = z by rw [← heq, (e z).left_inv (hze z)]] at h
    filter_upwards [(e z).open_target.mem_nhds htgt,
      hlim.eventually ((hV z).mem_nhds (hzV z))] with q h1 h2 using ⟨h1, h2⟩
  obtain ⟨U, hU, hUo, hpU⟩ :=
    eventually_nhds_iff.1 (hsum.and ((Filter.eventually_all_finset Z).2 hnear))
  have hover : ∀ z ∈ Z, ∀ q ∈ U, π ((e z).symm q) = q := fun z hz q hq => by
    rw [congrFun (he z) ((e z).symm q), (e z).right_inv ((hU q hq).2 z hz).1]
  have hpart : ∀ {D : Set S} {D' : Set T} {k : T → T → ℤ}, D' ⊆ π ⁻¹' D →
      (∀ z, ContinuousOn (k z) (V z \ D')) →
      ContinuousOn (fun q => ∑ z ∈ Z, k z ((e z).symm q)) (U \ D) := fun {D D' k} hD hk => by
    refine continuousOn_finsetSum _ fun z hz => (hk z).comp
      ((e z).continuousOn_symm.mono fun q hq => ((hU q hq.1).2 z hz).1) fun q hq => ?_
    refine ⟨((hU q hq.1).2 z hz).2, fun h => hq.2 ?_⟩
    rw [← hover z hz q hq.1]
    exact hD h
  refine ⟨U, hUo, hpU, fun q => ∑ z ∈ Z, f z ((e z).symm q),
    fun q => ∑ z ∈ Z, g z ((e z).symm q), hpart hA hf, hpart hB hg, fun q hq => ?_⟩
  have hmem : ∀ z, π z = q → z ∈ (π ⁻¹' (A ∪ B))ᶜ := fun z hz h => hq.2 (hz ▸ h)
  calc Sheet.fibreSum π φ q = Sheet.fibreSum π φ' q :=
        finsum_mem_congr rfl fun z hz => (indicator_of_mem (hmem z hz) φ).symm
    _ = ∑ z ∈ Z, φ' ((e z).symm q) := (hU q hq.1).1
    _ = ∑ z ∈ Z, (f z ((e z).symm q) + g z ((e z).symm q)) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := hover z hz q hq.1
      show (π ⁻¹' (A ∪ B))ᶜ.indicator φ _ = _
      rw [indicator_of_mem (hmem _ hz') φ]
      refine hfg z _ ⟨((hU q hq.1).2 z hz).2, fun h => hq.2 ?_⟩
      rcases h with h | h
      · exact Or.inl (hz' ▸ hA h)
      · exact Or.inr (hz' ▸ hB h)
    _ = _ := Finset.sum_add_distrib

end FloerAnalysis
