/-
Sets that are disjoint from their translates under a group action, and fundamental domains.
-/
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.GroupTheory.Complement

/-!
# Sets disjoint from their translates, and fundamental domains

Let a group `G` act on a measurable space `E` with an invariant measure `μ`. A set `B` that is
disjoint from its translates `g • B`, `g ≠ 1`, injects into the orbit space. This file compares
the measure of such sets with the measure of sets that meet every orbit and with the measure of
fundamental domains, and constructs a measurable set containing exactly one point of every orbit
for an action on a second countable space under which every point has a neighbourhood disjoint
from its nontrivial translates.

## Main results

* `Set.pairwise_disjoint_smul_of_forall_ne_one`: the translates of such a set are pairwise
  disjoint.
* `MeasureTheory.measure_le_of_forall_disjoint_of_covers`: `μ B ≤ μ F` if `B` is disjoint from its
  nontrivial translates and `F` meets every orbit.
* `MeasureTheory.IsFundamentalDomain.measure_le_of_forall_disjoint`: the same for a fundamental
  domain `F`.
* `MeasureTheory.IsFundamentalDomain.exists_measurableSet_forall_disjoint`: a measurable
  fundamental domain contains a measurable set of the same measure that is disjoint from its
  nontrivial translates.
* `MulAction.exists_measurableSet_forall_existsUnique_smul_mem`: a measurable set containing
  exactly one point of every orbit.
* `MulAction.exists_measurableSet_forall_existsUnique_smul_mem_subgroup`: from such a set for a
  group, one for a subgroup of finite index, of measure multiplied by the index.
-/

open Set MeasureTheory Topology Function
open scoped Pointwise

variable {G E : Type*} [Group G] [MulAction G E]

/-- If a set is disjoint from its translates by the nontrivial elements of a group, then its
translates are pairwise disjoint. -/
theorem Set.pairwise_disjoint_smul_of_forall_ne_one {B : Set E}
    (hB : ∀ g : G, g ≠ 1 → Disjoint (g • B) B) : Pairwise (Disjoint on fun g : G => g • B) := by
  intro g h hgh
  have hne : h⁻¹ * g ≠ 1 := fun h1 => hgh (inv_mul_eq_one.1 h1).symm
  have h2 := (Set.disjoint_smul_set (a := h)).2 (hB _ hne)
  rwa [smul_smul, mul_inv_cancel_left] at h2

namespace MeasureTheory

variable [MeasurableSpace E] {μ : Measure E}

/-- If a measurable set `B` is disjoint from its translates by the nontrivial elements of a
countable group acting by measure preserving maps, and a measurable set `F` meets every orbit,
then the measure of `B` is at most the measure of `F`. -/
theorem measure_le_of_forall_disjoint_of_covers [Countable G] [MeasurableConstSMul G E]
    [SMulInvariantMeasure G E μ] {B F : Set E} (hBm : MeasurableSet B)
    (hB : ∀ g : G, g ≠ 1 → Disjoint (g • B) B) (hF : MeasurableSet F)
    (hcov : ∀ p : E, ∃ g : G, g • p ∈ F) : μ B ≤ μ F := by
  have hsub : B ⊆ ⋃ g : G, B ∩ g⁻¹ • F := by
    intro p hp
    obtain ⟨g, hg⟩ := hcov p
    exact mem_iUnion.2 ⟨g, hp, mem_inv_smul_set_iff.2 hg⟩
  calc μ B ≤ μ (⋃ g : G, B ∩ g⁻¹ • F) := measure_mono hsub
    _ ≤ ∑' g : G, μ (B ∩ g⁻¹ • F) := measure_iUnion_le _
    _ = ∑' g : G, μ (g • B ∩ F) := tsum_congr fun g => measure_inter_inv_smul μ g B F
    _ = μ (⋃ g : G, g • B ∩ F) := by
        refine (measure_iUnion ?_ fun g => (hBm.const_smul g).inter hF).symm
        exact fun g h hgh => ((Set.pairwise_disjoint_smul_of_forall_ne_one hB) hgh).mono
          inter_subset_left inter_subset_left
    _ ≤ μ F := measure_mono (iUnion_subset fun g => inter_subset_right)

/-- If a null measurable set `B` is disjoint from its translates by the nontrivial elements of a
countable group acting by measure preserving maps, then its measure is at most the measure of any
fundamental domain of the action. -/
theorem IsFundamentalDomain.measure_le_of_forall_disjoint [Countable G] [MeasurableConstSMul G E]
    [SMulInvariantMeasure G E μ] {B F : Set E} (hF : IsFundamentalDomain G F μ)
    (hBm : NullMeasurableSet B μ) (hB : ∀ g : G, g ≠ 1 → Disjoint (g • B) B) : μ B ≤ μ F :=
  hF.measure_le_of_pairwise_disjoint hBm fun _ _ hgh =>
    (((Set.pairwise_disjoint_smul_of_forall_ne_one hB) hgh).mono inter_subset_left
      inter_subset_left).aedisjoint

/-- A measurable fundamental domain of a countable group acting by measurable maps contains a
measurable set of the same measure that is disjoint from its translates by the nontrivial
elements of the group. -/
theorem IsFundamentalDomain.exists_measurableSet_forall_disjoint [Countable G]
    [MeasurableConstSMul G E] {F : Set E} (hF : IsFundamentalDomain G F μ)
    (hFm : MeasurableSet F) :
    ∃ B ⊆ F, MeasurableSet B ∧ (∀ g : G, g ≠ 1 → Disjoint (g • B) B) ∧ μ B = μ F := by
  refine ⟨F \ ⋃ g ∈ {g : G | g ≠ 1}, g • F, sdiff_subset, ?_, fun g hg => ?_, ?_⟩
  · exact hFm.diff (MeasurableSet.biUnion (to_countable _) fun g _ => hFm.const_smul g)
  · rw [Set.disjoint_left]
    rintro x ⟨b, hb, rfl⟩ hx
    exact hx.2 (mem_iUnion₂.2 ⟨g, hg, smul_mem_smul_set hb.1⟩)
  · refine measure_sdiff_null' ?_
    rw [inter_iUnion₂]
    refine (measure_biUnion_null_iff (to_countable _)).2 fun g hg => ?_
    rw [inter_comm]
    have h1 := hF.aedisjoint (show g ≠ 1 from hg)
    rwa [Function.onFun, one_smul] at h1

end MeasureTheory

/-- If a group acts by homeomorphisms on a second countable space in such a way that every point
has a neighbourhood that is disjoint from its translates by the nontrivial elements of the group,
then some measurable set contains exactly one point of every orbit. -/
theorem MulAction.exists_measurableSet_forall_existsUnique_smul_mem [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [ContinuousConstSMul G E]
    (h : ∀ e : E, ∃ U ∈ 𝓝 e, ∀ g : G, ((fun p => g • p) '' U ∩ U).Nonempty → g = 1) :
    ∃ F : Set E, MeasurableSet F ∧ ∀ p : E, ∃! g : G, g • p ∈ F := by
  classical
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨∅, MeasurableSet.empty, fun p => isEmptyElim p⟩
  -- open neighbourhoods that are disjoint from their nontrivial translates
  have hnhds : ∀ e : E, ∃ V : Set E, IsOpen V ∧ e ∈ V ∧
      ∀ g : G, ((fun p => g • p) '' V ∩ V).Nonempty → g = 1 := by
    intro e
    obtain ⟨U, hU, hUd⟩ := h e
    refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, fun g hg => hUd g ?_⟩
    exact hg.mono (inter_subset_inter (image_mono interior_subset) interior_subset)
  choose V hVo hVe hVd using hnhds
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds fun e => (hVo e).mem_nhds (hVe e)
  have hsne : s.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    obtain ⟨e⟩ := hE
    have he : e ∈ (univ : Set E) := mem_univ _
    rw [← hsU] at he
    simp at he
  obtain ⟨f, rfl⟩ := hs.exists_eq_range hsne
  have hUcov : ∀ p : E, ∃ n, p ∈ V (f n) := by
    intro p
    have hp : p ∈ ⋃ x ∈ range f, V x := hsU ▸ mem_univ p
    simpa using hp
  -- the saturations of the chosen neighbourhoods
  set Sat : ℕ → Set E := fun m => ⋃ g : G, (fun p => g • p) '' V (f m) with hSat
  have hSato : ∀ m, IsOpen (Sat m) := fun m =>
    isOpen_iUnion fun g => isOpenMap_smul g _ (hVo _)
  refine ⟨⋃ n : ℕ, V (f n) \ ⋃ m ∈ Finset.range n, Sat m, ?_, fun p => ?_⟩
  · refine MeasurableSet.iUnion fun n => (hVo _).measurableSet.diff ?_
    exact Finset.measurableSet_biUnion _ fun m _ => (hSato m).measurableSet
  · have hex : ∃ n, ∃ g : G, g • p ∈ V (f n) := by
      obtain ⟨n, hn⟩ := hUcov p
      exact ⟨n, 1, by rwa [one_smul]⟩
    obtain ⟨g, hg⟩ := Nat.find_spec hex
    have hmin : ∀ m < Nat.find hex, ∀ k : G, k • p ∉ V (f m) :=
      fun m hm k hk => Nat.find_min hex hm ⟨k, hk⟩
    have hnotSat : ∀ m < Nat.find hex, ∀ k : G, k • p ∉ Sat m := by
      intro m hm k hk
      obtain ⟨l, u, hu, hlu⟩ := mem_iUnion.1 hk
      refine hmin m hm (l⁻¹ * k) ?_
      have hu' : (l⁻¹ * k) • p = u := by
        rw [mul_smul, ← hlu]
        exact inv_smul_smul l u
      rw [hu']
      exact hu
    refine ⟨g, ?_, ?_⟩
    · refine mem_iUnion.2 ⟨Nat.find hex, hg, ?_⟩
      simp only [mem_iUnion, Finset.mem_range, not_exists]
      exact fun m hm => hnotSat m hm g
    · intro g' hg'
      obtain ⟨n', hn', hn'not⟩ := mem_iUnion.1 hg'
      simp only [mem_iUnion, Finset.mem_range, not_exists] at hn'not
      have hle : Nat.find hex ≤ n' := Nat.find_min' hex ⟨g', hn'⟩
      have hge : n' ≤ Nat.find hex := by
        by_contra hlt
        push Not at hlt
        exact hn'not _ hlt (mem_iUnion.2 ⟨g' * g⁻¹, g • p, hg, by
          change (g' * g⁻¹) • g • p = g' • p
          rw [mul_smul, inv_smul_smul]⟩)
      have hn : n' = Nat.find hex := le_antisymm hge hle
      subst hn
      have h1 : g' * g⁻¹ = 1 := by
        refine hVd _ _ ⟨g' • p, ⟨g • p, hg, ?_⟩, hn'⟩
        change (g' * g⁻¹) • g • p = g' • p
        rw [mul_smul, inv_smul_smul]
      exact mul_inv_eq_one.1 h1

/-- Let `F` be a measurable set such that every point is carried into `F` by exactly one element
of a group `G` acting by measure preserving maps. For a subgroup `H` of finite index there is a
measurable set with the same property for `H`, of measure the index of `H` times the measure of
`F`: the union of the translates of `F` by the inverses of representatives of the left cosets of
`H`. -/
theorem MulAction.exists_measurableSet_forall_existsUnique_smul_mem_subgroup [MeasurableSpace E]
    {μ : Measure E} [MeasurableConstSMul G E] [SMulInvariantMeasure G E μ] (H : Subgroup G)
    [H.FiniteIndex] {F : Set E} (hF : MeasurableSet F) (hu : ∀ p : E, ∃! g : G, g • p ∈ F) :
    ∃ F' : Set E, MeasurableSet F' ∧ (∀ p : E, ∃! h : H, h • p ∈ F') ∧
      μ F' = H.index * μ F := by
  obtain ⟨T, hT, -⟩ := H.exists_isComplement_left 1
  have hTfin : T.Finite := hT.finite_left
  refine ⟨⋃ t ∈ T, (t⁻¹ : G) • F, ?_, ?_, ?_⟩
  · exact hTfin.measurableSet_biUnion fun t _ => hF.const_smul _
  · intro p
    obtain ⟨g, hg, hguniq⟩ := hu p
    obtain ⟨⟨t, h⟩, hth, hthuniq⟩ := hT.existsUnique g
    refine ⟨h, ?_, ?_⟩
    · refine mem_iUnion₂.2 ⟨t, t.2, ?_⟩
      rw [mem_inv_smul_set_iff]
      have h1 : (t : G) • (h • p) = g • p := by
        rw [← hth, mul_smul]
        rfl
      rw [h1]
      exact hg
    · intro h' hh'
      obtain ⟨t', ht', hmem⟩ := mem_iUnion₂.1 hh'
      rw [mem_inv_smul_set_iff] at hmem
      have h0 : (t' * (h' : G)) • p ∈ F := by
        rw [mul_smul]
        exact hmem
      have h1 : t' * (h' : G) = g := hguniq _ h0
      exact congrArg Prod.snd (hthuniq (⟨t', ht'⟩, h') h1)
  · have hd : (T : Set G).PairwiseDisjoint fun t => (t⁻¹ : G) • F := by
      intro s hs t ht hst
      refine Set.disjoint_left.2 fun x hxs hxt => hst ?_
      have hxs' : s • x ∈ F := mem_inv_smul_set_iff.1 hxs
      have hxt' : t • x ∈ F := mem_inv_smul_set_iff.1 hxt
      exact (hu x).unique hxs' hxt'
    have h2 : (⋃ t ∈ T, (t⁻¹ : G) • F) = ⋃ t ∈ hTfin.toFinset, (t⁻¹ : G) • F := by
      simp
    rw [h2, measure_biUnion_finset (by simpa using hd) fun t _ => hF.const_smul _]
    simp only [measure_smul, Finset.sum_const, nsmul_eq_mul]
    rw [← hT.ncard_left, Set.ncard_eq_toFinset_card T hTfin]
