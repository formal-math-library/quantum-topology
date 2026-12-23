import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# A cut of an interval by two open sets

Two disjoint open sets of levels, the upper one missing near the bottom of an interval and the
lower one near the top, leave a level in neither of them with no upper level below it and levels
arbitrarily close above it that are not lower ones.

## Main definitions

* `Canon.GordonLuecke.IsCut`

## Main results

* `Canon.GordonLuecke.exists_isCut`
-/

open Set Filter Topology

namespace Canon.GordonLuecke

/-- A level of an interval in neither of two sets, with no level of the second below it and levels
outside the first arbitrarily close above it. -/
structure IsCut (lo hi : ℝ) (A B : Set ℝ) (c : ℝ) : Prop where
  mem : c ∈ Ioo lo hi
  notMem_low : c ∉ A
  notMem_high : c ∉ B
  left : ∀ a ∈ Ioo lo c, a ∉ B
  right : ∃ᶠ a in 𝓝[>] c, a ∉ A

/-- Two disjoint open sets, the second missing next to the bottom of an interval and the first
next to its top, have a cut. -/
theorem exists_isCut {lo hi : ℝ} (h : lo < hi) {A B : Set ℝ} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hbot : ∀ᶠ a in 𝓝[>] lo, a ∉ B) (htop : ∀ᶠ a in 𝓝[<] hi, a ∉ A) :
    ∃ c, IsCut lo hi A B c := by
  obtain ⟨l, hl, hlB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hbot
  obtain ⟨m, hm, hmA⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 htop
  replace hl : lo < l := hl
  replace hm : m < hi := hm
  set mid := (lo + hi) / 2
  have hmid : lo < mid ∧ mid < hi := ⟨left_lt_add_div_two.2 h, add_div_two_lt_right.2 h⟩
  set C := B ∩ Ioo lo hi ∪ Ioo (max m mid) hi
  have hC : IsOpen C := (hB.inter isOpen_Ioo).union isOpen_Ioo
  have hsub : C ⊆ Ioo lo hi :=
    union_subset inter_subset_right (Ioo_subset_Ioo (hmid.1.le.trans (le_max_right _ _)) le_rfl)
  have hne : C.Nonempty := (nonempty_Ioo.2 (max_lt hm hmid.2)).mono subset_union_right
  have hbdd : BddBelow C := ⟨lo, fun a ha => (hsub ha).1.le⟩
  have hCA : ∀ a ∈ C, a ∉ A := by
    rintro a (⟨ha, -⟩ | ha)
    · exact disjoint_right.1 hAB ha
    · exact hmA ⟨(le_max_left _ _).trans_lt ha.1, ha.2⟩
  set c := sInf C
  have hcC : c ∉ C := fun hc => by
    obtain ⟨a, b, ⟨hac, hcb⟩, hab⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (hC.mem_nhds hc)
    obtain ⟨a', ha, ha'⟩ := exists_between hac
    exact ha'.not_ge (csInf_le hbdd (hab ⟨ha, ha'.trans hcb⟩))
  have hright : ∃ᶠ a in 𝓝[>] c, a ∉ A := by
    refine Frequently.mono ?_ fun a ha => hCA a ha
    rw [(nhdsGT_basis c).frequently_iff]
    intro u hu
    obtain ⟨a, ha, hau⟩ := exists_lt_of_csInf_lt hne hu
    exact ⟨a, ⟨lt_of_le_of_ne (csInf_le hbdd ha) (fun e => hcC (e ▸ ha)), hau⟩, ha⟩
  obtain ⟨a₀, ha₀⟩ := hne
  have hchi : c < hi := (csInf_le hbdd ha₀).trans_lt (hsub ha₀).2
  have hlc : lo < c := by
    refine (lt_min hl hmid.1).trans_le (le_csInf ⟨a₀, ha₀⟩ fun a ha => not_lt.1 fun hau => ?_)
    rcases ha with ⟨haB, haI⟩ | haI
    · exact hlB ⟨haI.1, hau.trans_le (min_le_left _ _)⟩ haB
    · exact (hau.trans_le ((min_le_right _ _).trans (le_max_right _ _))).not_gt haI.1
  exact ⟨c, ⟨hlc, hchi⟩, fun hc => by
    obtain ⟨a, haC, haA⟩ := (hright.and_eventually
      (nhdsWithin_le_nhds (hA.mem_nhds hc))).exists
    exact haC haA,
    fun hc => hcC (Or.inl ⟨hc, hlc, hchi⟩),
    fun a ha hb => ha.2.not_ge (csInf_le hbdd (Or.inl ⟨hb, ha.1, ha.2.trans hchi⟩)), hright⟩

end Canon.GordonLuecke
