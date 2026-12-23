/-
The two sheets over a disc.
-/
import Canon.Lemmas.BranchedCover.Disc

/-!
# Two sheets over a disc

A continuous map of a compact space that is one to one near every point and takes two points to
each point of the target is a two-sheeted covering, so a disc lifts to two disjoint discs that
fill the preimage.

## Main results

* `LowDimensionalTopology.Tower.isDoubleBranchedCover_of_two_to_one`.
* `LowDimensionalTopology.Tower.exists_two_sheets`: **the two sheets**.

This file contains auxiliary lemmas only.
-/

open Set Metric Function Topology Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y] [CompactSpace K] [T2Space K]
  [T2Space Y] {p : K → Y}

/-- A two to one map of a compact space that is one to one near every point is an unbranched double
cover. -/
theorem isDoubleBranchedCover_of_two_to_one (hp : Continuous p)
    (hloc : ∀ a, ∃ U ∈ 𝓝 a, InjOn p U) (htwo : ∀ y, (p ⁻¹' {y}).ncard = 2) :
    IsDoubleBranchedCover p ∅ := by
  have hopen : IsOpenMap p := by
    intro W hW
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a, haW, rfl⟩
    obtain ⟨x, y, hxy, hfib⟩ := ncard_eq_two.1 (htwo (p a))
    obtain ⟨b, hba, hab⟩ : ∃ b, b ≠ a ∧ p ⁻¹' {p a} = {a, b} := by
      have ha : a ∈ ({x, y} : Set K) := hfib.subset rfl
      rcases ha with rfl | rfl
      · exact ⟨y, hxy.symm, hfib⟩
      · exact ⟨x, hxy, hfib.trans (pair_comm _ _)⟩
    obtain ⟨U', hU', hinj'⟩ := hloc b
    obtain ⟨A, B, hA, hB, haA, hbB, hAB⟩ := t2_separation hba.symm
    set W₁ := W ∩ A
    set W₂ := interior U' ∩ B
    have hW₁ : IsOpen W₁ := hW.inter hA
    have hW₂ : IsOpen W₂ := isOpen_interior.inter hB
    refine Filter.mem_of_superset
      ((((hW₁.union hW₂).isClosed_compl.isCompact.image hp).isClosed.isOpen_compl).mem_nhds ?_)
      fun z hz => ?_
    · rintro ⟨c, hc, hce⟩
      rcases hab.subset (show c ∈ p ⁻¹' {p a} from hce) with rfl | rfl
      exacts [hc (.inl ⟨haW, haA⟩), hc (.inr ⟨mem_interior_iff_mem_nhds.2 hU', hbB⟩)]
    · have hmem : ∀ c, p c = z → c ∈ W₁ ∨ c ∈ W₂ := fun c hc => by
        by_contra h
        exact hz ⟨c, h, hc⟩
      obtain ⟨u, v, huv, hzfib⟩ := ncard_eq_two.1 (htwo z)
      have hu : p u = z := hzfib.symm.subset (Or.inl rfl)
      have hv : p v = z := hzfib.symm.subset (Or.inr rfl)
      rcases hmem u hu with h | h
      · exact ⟨u, h.1, hu⟩
      rcases hmem v hv with h' | h'
      · exact ⟨v, h'.1, hv⟩
      · exact absurd (hinj' (interior_subset h.1) (interior_subset h'.1) (hu.trans hv.symm)) huv
  have hlh : IsLocalHomeomorph p := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro a
    obtain ⟨U, hU, hinj⟩ := hloc a
    exact ⟨interior U, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU),
      .of_continuous_injective_isOpenMap (hp.comp continuous_subtype_val)
        (injOn_iff_injective.1 (hinj.mono interior_subset))
        (hopen.comp isOpen_interior.isOpenMap_subtype_val)⟩
  have cov : IsCoveringMap p := isCoveringMap_iff_isCoveringMapOn_univ.2
    (IsCoveringMapOn.of_isLocalHomeomorphOn hp hlh.isLocalHomeomorphOn)
  refine ⟨fun y _ => ?_, fun b hb => hb.elim⟩
  have hcard : Nat.card (p ⁻¹' {y}) = 2 := by rw [Nat.card_coe_set_eq, htwo]
  have : Finite (p ⁻¹' {y}) := Nat.finite_of_card_ne_zero (by omega)
  have : DiscreteTopology (p ⁻¹' {y}) := (cov y).1
  exact (cov y).of_fiber_homeomorph
    ((Finite.equivFin _).trans (finCongr hcard)).toHomeomorphOfDiscrete

/-- **The two sheets.**  Over an embedded disc that fills the target such a map has two disjoint
discs that fill the source, each carried one to one onto the target. -/
theorem exists_two_sheets (hp : Continuous p) (hloc : ∀ a, ∃ U ∈ 𝓝 a, InjOn p U)
    (htwo : ∀ y, (p ⁻¹' {y}).ncard = 2) {f : closedBall (0 : ℂ) 1 → Y} (hf : Continuous f)
    (hinj : Injective f) (hsurj : Surjective f) :
    ∃ F : Fin 2 → closedBall (0 : ℂ) 1 → K, (∀ i, IsEmbedding (F i)) ∧
      (∀ i z, p (F i z) = f z) ∧ range (F 0) ∪ range (F 1) = univ ∧
      Disjoint (range (F 0)) (range (F 1)) := by
  obtain ⟨F, hF, hpF, hne, hall⟩ := BranchedCover.exists_discs_of_disc
    (isDoubleBranchedCover_of_two_to_one hp hloc htwo) hf hinj fun z => notMem_empty _
  refine ⟨F, hF, hpF, eq_univ_of_forall fun a => ?_, disjoint_left.2 ?_⟩
  · obtain ⟨z, hz⟩ := hsurj (p a)
    obtain ⟨i, rfl⟩ := hall a z hz.symm
    revert i
    exact Fin.forall_fin_two.2 ⟨fun _ => .inl (mem_range_self _), fun _ => .inr (mem_range_self _)⟩
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    obtain rfl : w = z := hinj ((hpF 1 w).symm.trans ((congrArg p hw).trans (hpF 0 z)))
    exact hne w hw.symm

end LowDimensionalTopology.Tower
