/-
A flow pushing a closed set through a collar.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pushing a closed set through a collar

A closed set has a collar of height one along its frontier, and the flow raises the height in it at
speed one.  Then its map at the time one carries the set onto what is left without the collar.

## Main results

* `Topology.image_eq_of_collar_flow`: the image of the set.
-/

open Set Filter Topology

namespace Topology

variable {X : Type*} [TopologicalSpace X] {χ : ℝ → X → X} {P R : Set X} {G : Set (X × ℝ)}

/-- What runs in a closed set of places and times for a while runs in it to the end. -/
theorem mem_of_forall_exists_flow (hχ : ∀ x, Continuous fun t => χ t x) (h0 : ∀ x, χ 0 x = x)
    (hadd : ∀ s t x, χ (s + t) x = χ s (χ t x)) (hG : IsClosed G)
    (hflow : ∀ z τ, (z, τ) ∈ G → τ < 1 → ∃ ε > 0, ∀ r ∈ Icc 0 ε, (χ r z, τ + r) ∈ G) {z : X} {τ : ℝ}
    (hz : (z, τ) ∈ G) {s : ℝ} (hs : s ∈ Icc 0 (1 - τ)) : (χ s z, τ + s) ∈ G := by
  refine IsClosed.Icc_subset_of_forall_exists_gt (s := {r | (χ r z, τ + r) ∈ G}) (a := 0)
    (b := 1 - τ) ?_ (by simpa [h0] using hz) ?_ hs
  · exact (hG.preimage ((hχ z).prodMk (continuous_const.add continuous_id))).inter isClosed_Icc
  · rintro r ⟨hr, hr0, hr1⟩ y hy
    obtain ⟨ε, hε, h⟩ := hflow _ _ hr (by linarith)
    have hm : 0 < min ε (y - r) := lt_min hε (sub_pos.2 hy)
    refine ⟨min ε (y - r) + r, ?_, by linarith, by linarith [min_le_right ε (y - r)]⟩
    have h1 := h _ ⟨hm.le, min_le_left _ _⟩
    rw [← hadd] at h1
    rwa [mem_ofPred_eq, add_comm (min ε (y - r)) r, ← add_assoc, add_comm r]

/-- **A flow pushes a closed set through a collar.**  The collar is given by the set `G` of its
points with their heights. -/
theorem image_eq_of_collar_flow [T2Space X] (hχ : ∀ x, Continuous fun t => χ t x)
    (h0 : ∀ x, χ 0 x = x) (hadd : ∀ s t x, χ (s + t) x = χ s (χ t x)) (hP : IsClosed P)
    (hRP : R ⊆ P) (hG : IsCompact G)
    (hG1 : ∀ z τ, (z, τ) ∈ G → τ ∈ Icc (0 : ℝ) 1) (hRG : ∀ z τ, (z, τ) ∈ G → (z ∈ R ↔ τ = 1))
    (hcov : ∀ z ∈ P, z ∉ R → ∃ τ, (z, τ) ∈ G) (hfr : ∀ z ∈ frontier P, (z, (0 : ℝ)) ∈ G)
    (hnhd : ∀ z τ, (z, τ) ∈ G → τ < 1 → ∀ᶠ y in 𝓝 z, y ∈ P → ∃ σ, (y, σ) ∈ G)
    (hflow : ∀ z τ, (z, τ) ∈ G → τ < 1 → ∃ ε > 0, ∀ r ∈ Icc 0 ε, (χ r z, τ + r) ∈ G) :
    χ 1 '' P = R := by
  have hmove := fun {z τ} =>
    mem_of_forall_exists_flow hχ h0 hadd hG.isClosed hflow (z := z) (τ := τ)
  have hR : IsClosed R := by
    refine isClosed_of_closure_subset fun z hz => by_contra fun hn => ?_
    obtain ⟨τ, hτ⟩ := hcov z (closure_minimal hRP hP hz) hn
    have h1 : τ < 1 := lt_of_le_of_ne (hG1 z τ hτ).2 fun e => hn ((hRG z τ hτ).2 e)
    refine hn ((hRG z 1 (hG.isClosed.closure_subset (mem_closure_iff_frequently.2 ?_))).2 rfl)
    have hc : Tendsto (fun y : X => (y, (1 : ℝ))) (𝓝 z) (𝓝 (z, 1)) :=
      (Continuous.prodMk_left (1 : ℝ)).tendsto z
    refine hc.frequently (((mem_closure_iff_frequently.1 hz).and_eventually (hnhd z τ hτ h1)).mono
      fun y hy => ?_)
    obtain ⟨σ, hσ⟩ := hy.2 (hRP hy.1)
    exact (hRG y σ hσ).1 hy.1 ▸ hσ
  -- the smaller set is kept in positive time
  have hkeep : ∀ y ∈ R, ∀ s, 0 ≤ s → χ s y ∈ R := by
    intro y hy s hs
    by_contra hn
    set A : Set ℝ := {t | χ t y ∈ R} ∩ Icc 0 s with hA
    have hAc : IsClosed A := (hR.preimage (hχ y)).inter isClosed_Icc
    have hAn : A.Nonempty := ⟨0, by simpa [h0] using hy, le_rfl, hs⟩
    have hAb : BddAbove A := ⟨s, fun t ht => ht.2.2⟩
    obtain ⟨ht, ht0, hts⟩ := hAc.csSup_mem hAn hAb
    set t := sSup A with htd
    have hlt : t < s := lt_of_le_of_ne hts fun e => hn (e ▸ ht)
    have hnot : ∀ r ∈ Ioc t s, χ r y ∉ R := fun r hr h =>
      absurd (le_csSup hAb ⟨h, ht0.trans hr.1.le, hr.2⟩) hr.1.not_ge
    have hint : χ t y ∈ interior P := by
      by_contra hi
      have h1 := hfr (χ t y) ⟨subset_closure (hRP ht), hi⟩
      exact zero_ne_one ((hRG _ _ h1).1 ht)
    have hC : IsClosed (Prod.fst '' (G ∩ univ ×ˢ Iic (1 - (s - t) / 2))) :=
      ((hG.inter_right (isClosed_univ.prod isClosed_Iic)).image continuous_fst).isClosed
    have hev : ∀ᶠ r in 𝓝[>] t, χ r y ∈ Prod.fst '' (G ∩ univ ×ˢ Iic (1 - (s - t) / 2)) := by
      have h1 : ∀ᶠ r in 𝓝[>] t, χ r y ∈ interior P :=
        ((hχ y).tendsto t).mono_left nhdsWithin_le_nhds (isOpen_interior.mem_nhds hint)
      filter_upwards [h1, Ioo_mem_nhdsGT (show t < (s + t) / 2 by linarith)] with r hr hr'
      have hrR := hnot r ⟨hr'.1, by linarith [hr'.2]⟩
      obtain ⟨τ, hτ⟩ := hcov _ (interior_subset hr) hrR
      refine ⟨_, ⟨hτ, trivial, ?_⟩, rfl⟩
      by_contra hτ'
      have h2 := hmove hτ (s := 1 - τ) ⟨by linarith [(hG1 _ _ hτ).2], le_rfl⟩
      rw [← hadd, add_sub_cancel] at h2
      refine hnot _ ⟨by linarith [(hG1 _ _ hτ).2, hr'.1], ?_⟩ ((hRG _ _ h2).2 rfl)
      rw [mem_Iic, not_le] at hτ'
      linarith [hr'.2]
    obtain ⟨⟨_, τ⟩, ⟨hτ, -, hτ1⟩, rfl⟩ :=
      hC.mem_of_tendsto (((hχ y).tendsto t).mono_left nhdsWithin_le_nhds) hev
    have h1 := (hRG _ _ hτ).1 ht
    rw [mem_Iic] at hτ1
    linarith
  refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun y hy => ?_
  · by_cases hzR : z ∈ R
    · exact hkeep z hzR 1 zero_le_one
    · obtain ⟨τ, hτ⟩ := hcov z hz hzR
      have h1 := hmove hτ (s := 1 - τ) ⟨by linarith [(hG1 _ _ hτ).2], le_rfl⟩
      have h2 := hkeep _ ((hRG _ _ h1).2 (by ring)) τ (hG1 _ _ hτ).1
      rw [← hadd] at h2
      simpa using h2
  · have hy1 : χ 1 (χ (-1) y) = y := by rw [← hadd]; simp [h0]
    refine ⟨χ (-1) y, ?_, hy1⟩
    by_contra hn
    set z := χ (-1) y with hz
    set A : Set ℝ := {t | χ t z ∈ P} ∩ Icc 0 1 with hA
    have hAc : IsClosed A := (hP.preimage (hχ z)).inter isClosed_Icc
    have hAn : A.Nonempty := ⟨1, by simpa [hy1] using hRP hy, zero_le_one, le_rfl⟩
    have hAb : BddBelow A := ⟨0, fun t ht => ht.2.1⟩
    obtain ⟨ht, ht0, ht1⟩ := hAc.csInf_mem hAn hAb
    set t := sInf A with htd
    have hpos : 0 < t := lt_of_le_of_ne ht0 fun e => hn (by simpa [← e, h0] using ht)
    have hni : χ t z ∉ interior P := fun hi => by
      have h1 : ∀ᶠ r in 𝓝[<] t, χ r z ∈ interior P :=
        ((hχ z).tendsto t).mono_left nhdsWithin_le_nhds (isOpen_interior.mem_nhds hi)
      obtain ⟨r, hr, hr'⟩ := (h1.and (Ioo_mem_nhdsLT hpos)).exists
      have hrP : χ r z ∈ P := interior_subset hr
      exact absurd (csInf_le hAb ⟨hrP, hr'.1.le, hr'.2.le.trans ht1⟩) hr'.2.not_ge
    have h1 := hmove (hfr _ ⟨subset_closure ht, hni⟩) (s := 1 - t) ⟨by linarith, by linarith⟩
    rw [← hadd, sub_add_cancel, hy1, zero_add] at h1
    have h2 := (hRG _ _ h1).1 hy
    linarith

end Topology
