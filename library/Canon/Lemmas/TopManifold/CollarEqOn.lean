/-
A collar that agrees with a given one over a part.
-/
import Canon.Lemmas.TopManifold.CollarAgree

/-!
# Collars that agree with a given one over a part

Let `c` be a collar of a compact space in a space and `k` a shorter one of a part of it.  Some
collar with the same range as `c` starts over a compact set inside of the part as `k` does: the
product of the compact space and the interval is changed by a homeomorphism that fixes its bottom.

## Main results

* `TopManifold.exists_collar_eqOn`
-/

open Set Topology Function

namespace TopManifold

variable {Y M : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace M]
  [T2Space M]

/-- **A collar is changed to agree with a given one over a part.**  Let `c` be a collar of a compact
space `Y` in a space and `k` one of a part of `Y`, shorter than `c`.  Some collar of `Y` with the
same range as `c` starts over a compact set inside of the part as `k` does. -/
theorem exists_collar_eqOn {c : Y × Icc (0 : ℝ) 1 → M} (hc : Continuous c) (hci : Injective c)
    {B W K : Set Y} (hB : IsCompact B) (hW : IsOpen W) (hWB : W ⊆ B) (hK : IsCompact K)
    (hKW : K ⊆ W) {k : Y × ℝ → M} (hk : ContinuousOn k (B ×ˢ Icc 0 1))
    (hki : InjOn k (B ×ˢ Icc 0 1)) (hk0 : ∀ y ∈ B, k (y, 0) = c (y, 0))
    (hkr : ∀ y ∈ B, ∀ r ∈ Icc (0 : ℝ) 1, ∃ q, c q = k (y, r) ∧ (q.2 = 0 → r = 0))
    {D : Set M} (hD : IsOpen D)
    (hkD : ∀ q, c q ∈ D ↔ ∃ y ∈ W, ∃ r ∈ Ico (0 : ℝ) 1, k (y, r) = c q) :
    ∃ (c' : Y × Icc (0 : ℝ) 1 → M) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ Continuous c' ∧ Injective c' ∧
      range c' = range c ∧ (∀ y, c' (y, 0) = c (y, 0)) ∧
      ∀ y ∈ K, ∀ r : Icc (0 : ℝ) 1, (r : ℝ) ≤ δ → c' (y, r) = k (y, r) := by
  classical
  have : T2Space Y := .of_injective_continuous (f := fun y => c (y, 0))
    (fun y y' h => congrArg Prod.fst (hci h)) (by fun_prop)
  have hce : IsClosedEmbedding c := hc.isClosedEmbedding hci
  let g : Y × ℝ → Y × Icc (0 : ℝ) 1 := fun p =>
    if h : ∃ q, c q = k p then h.choose else (p.1, 0)
  have hg : ∀ y ∈ B, ∀ r ∈ Icc (0 : ℝ) 1, c (g (y, r)) = k (y, r) := fun y hy r hr => by
    have h : ∃ q, c q = k (y, r) := (hkr y hy r hr).imp fun q hq => hq.1
    simp only [g, dif_pos h]
    exact h.choose_spec
  let Z : Set (Y × Icc (0 : ℝ) 1) := {q | q.2 = 0}
  have hZ : IsClosed Z := isClosed_eq continuous_snd continuous_const
  let lift : (Y × Icc (0 : ℝ) 1) × ℝ → Y × ℝ := fun p => (p.1.1, p.2)
  have h₁ : IsCollarChart Z (Z ∩ {q | q.1 ∈ B}) {q | q.1 ∈ W} (c ⁻¹' D) (g ∘ lift) := by
    have hmem : ∀ p ∈ (Z ∩ {q : Y × Icc (0 : ℝ) 1 | q.1 ∈ B}) ×ˢ Icc (0 : ℝ) 1,
        lift p ∈ B ×ˢ Icc (0 : ℝ) 1 := fun p hp => ⟨hp.1.2, hp.2⟩
    refine ⟨(hZ.inter (hB.isClosed.preimage continuous_fst)).isCompact, inter_subset_left,
      fun q hq => ⟨hq.1, hWB hq.2⟩, ?_, ?_, ?_, ?_, hD.preimage hc, fun q => ?_⟩
    · refine hce.isInducing.continuousOn_iff.2 ?_
      refine (hk.comp (f := lift) (by fun_prop) hmem).congr fun p hp => ?_
      exact hg _ (hmem p hp).1 _ (hmem p hp).2
    · intro p hp p' hp' h
      have := hki (hmem p hp) (hmem p' hp') (by
        rw [← hg _ (hmem p hp).1 _ (hmem p hp).2, ← hg _ (hmem p' hp').1 _ (hmem p' hp').2]
        exact congrArg c h)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
      exact Prod.ext (Prod.ext h1 (hp.1.1.trans hp'.1.1.symm)) h2
    · rintro ⟨y, s⟩ ⟨hs, hy⟩
      obtain rfl : s = 0 := hs
      exact hci ((hg y hy 0 (by simp)).trans (hk0 y hy))
    · rintro ⟨y, s⟩ ⟨-, hy⟩ r hr h
      obtain ⟨q, hq, h0⟩ := hkr y hy r hr
      exact h0 (by rw [hci (hq.trans (hg y hy r hr).symm)]; exact h)
    · rw [mem_preimage, hkD]
      constructor
      · rintro ⟨y, hy, r, hr, h⟩
        exact ⟨(y, 0), ⟨⟨rfl, hWB hy⟩, hy⟩, r, hr,
          hci ((hg y (hWB hy) r (Ico_subset_Icc_self hr)).trans h)⟩
      · rintro ⟨q', ⟨hq', hW'⟩, r, hr, h⟩
        exact ⟨q'.1, hW', r, hr, by
          rw [← h]; exact (hg _ hq'.2 r (Ico_subset_Icc_self hr)).symm⟩
  have h₂ : IsCollarChart Z Z univ {q | q.2 < 1}
      (fun p => (p.1.1, projIcc (0 : ℝ) 1 zero_le_one p.2)) := by
    refine ⟨hZ.isCompact, subset_rfl, inter_subset_left, by fun_prop, ?_, ?_, ?_,
      isOpen_lt continuous_snd continuous_const, fun q => ?_⟩
    · rintro ⟨⟨y, s⟩, r⟩ ⟨hs, hr⟩ ⟨⟨y', s'⟩, r'⟩ ⟨hs', hr'⟩ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have h3 := (strictMonoOn_projIcc (zero_le_one (α := ℝ))).injOn hr hr' h2
      exact Prod.ext (Prod.ext h1 (hs.trans hs'.symm)) h3
    · rintro ⟨y, s⟩ hs
      exact Prod.ext rfl ((projIcc_left (h := zero_le_one)).trans hs.symm)
    · rintro ⟨y, s⟩ - r hr h
      have := congrArg Subtype.val (h : projIcc (0 : ℝ) 1 zero_le_one r = 0)
      rwa [projIcc_of_mem _ hr] at this
    · constructor
      · intro hq
        exact ⟨(q.1, 0), ⟨rfl, trivial⟩, q.2, ⟨q.2.2.1, hq⟩,
          congrArg (Prod.mk q.1) (projIcc_val zero_le_one q.2)⟩
      · rintro ⟨y, -, r, hr, rfl⟩
        show (projIcc (0 : ℝ) 1 zero_le_one r : Icc (0 : ℝ) 1) < 1
        rw [projIcc_of_mem _ (Ico_subset_Icc_self hr)]
        exact hr.2
  obtain ⟨e, δ, hδ, hδ1, heZ, heK⟩ := h₁.exists_homeomorph_eq_collar h₂
    (hW.preimage continuous_fst) (K := Z ∩ {q | q.1 ∈ K})
    (hZ.inter (hK.isClosed.preimage continuous_fst)).isCompact fun q hq => ⟨hq.1, hKW hq.2⟩
  refine ⟨c ∘ e.symm, δ, hδ, hδ1, hc.comp e.symm.continuous, hci.comp e.symm.injective,
    e.symm.surjective.range_comp c, fun y => ?_, fun y hy r hr => ?_⟩
  · have := heZ (y, 0) rfl
    rw [comp_apply, e.symm_apply_eq.2 this.symm]
  · have h3 := heK (y, 0) ⟨rfl, hy⟩ r ⟨r.2.1, hr⟩
    have h4 : e.symm (y, r) = g (y, r) := by
      rw [e.symm_apply_eq]
      exact (h3.trans (congrArg (Prod.mk y) (projIcc_val _ r))).symm
    rw [comp_apply, h4]
    exact hg y (hWB (hKW hy)) r r.2

end TopManifold
