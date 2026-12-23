import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Sliding a surface along the fibres of its band

A closed set of a compact space with a band is carried to the graph of a small height over it by
an ambient motion that moves each fibre in itself and leaves the fibres of height zero fixed.

## Main results

* `Canon.exists_bandShift`: the motion.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

private abbrev J := Ioo (-1 : ℝ) 1

/-- The height in a fibre after the shift by `m`. -/
private def shiftHeight (m u : ℝ) : ℝ := u + m * max 0 (1 - 2 * |u|)

private theorem shiftHeight_of_le {m u : ℝ} (hu : 1 / 2 ≤ |u|) : shiftHeight m u = u := by
  simp [shiftHeight, max_eq_left (by linarith : 1 - 2 * |u| ≤ 0)]

private theorem continuous_shiftHeight :
    Continuous fun q : ℝ × ℝ => shiftHeight q.1 q.2 := by
  unfold shiftHeight
  fun_prop

private theorem strictMono_shiftHeight {m : ℝ} (hm : |m| ≤ 1 / 4) :
    StrictMono (shiftHeight m) := by
  intro u v huv
  have hl : |max 0 (1 - 2 * |v|) - max 0 (1 - 2 * |u|)| ≤ 2 * (v - u) := by
    have h1 := abs_max_sub_max_le_abs (1 - 2 * |v|) (1 - 2 * |u|) 0
    rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ),
      show 1 - 2 * |v| - (1 - 2 * |u|) = 2 * (|u| - |v|) by ring, abs_mul, abs_two] at h1
    have h2 := abs_abs_sub_abs_le_abs_sub u v
    rw [abs_sub_comm u v, abs_of_pos (sub_pos.2 huv)] at h2
    linarith
  have h := (abs_mul m (max 0 (1 - 2 * |v|) - max 0 (1 - 2 * |u|))).le.trans
    (mul_le_mul hm hl (abs_nonneg _) (by norm_num))
  rw [abs_le] at h
  simp only [shiftHeight]
  linarith [h.1]

private theorem shiftHeight_mem {m : ℝ} (hm : |m| ≤ 1 / 4) {u : ℝ} (hu : u ∈ J) :
    shiftHeight m u ∈ J := by
  have h := strictMono_shiftHeight hm
  have h1 := h hu.1
  have h2 := h hu.2
  rw [shiftHeight_of_le (u := -1) (by norm_num)] at h1
  rw [shiftHeight_of_le (u := 1) (by norm_num)] at h2
  exact ⟨h1, h2⟩

private theorem exists_shiftHeight_eq {m : ℝ} {v : ℝ} (hv : v ∈ J) :
    ∃ u ∈ J, shiftHeight m u = v := by
  have := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num)
    (show ContinuousOn (shiftHeight m) (Icc (-1) 1) from
      (continuous_shiftHeight.comp (continuous_const.prodMk continuous_id)).continuousOn)
  rw [shiftHeight_of_le (u := -1) (by norm_num),
    shiftHeight_of_le (u := 1) (by norm_num)] at this
  exact this hv

/-- A set with a band is carried to the graph of a small height over it by a motion that keeps
each fibre of the band and is still on the fibres of height zero and off the band. -/
theorem exists_bandShift {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
    (hS : IsClosed S) {k : S × Ioo (-1 : ℝ) 1 → X} (hk : IsOpenEmbedding k) {μ : S → ℝ}
    (hμ : Continuous μ) (hb : ∀ s, |μ s| ≤ 1 / 4) :
    ∃ Φ : I → X → X, Continuous (fun p : I × X => Φ p.1 p.2) ∧ (∀ t, Bijective (Φ t)) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t, ∀ x ∉ range k, Φ t x = x) ∧
      (∀ t s u, ∃ u', Φ t (k (s, u)) = k (s, u') ∧ (μ s = 0 → u' = u)) ∧
      ∀ s, ∃ h : μ s ∈ Ioo (-1 : ℝ) 1, Φ 1 (k (s, ⟨0, by simp⟩)) = k (s, ⟨μ s, h⟩) := by
  classical
  have hbt : ∀ (t : I) s, |(t : ℝ) * μ s| ≤ 1 / 4 := fun t s => by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans (hb s)
  let K : I → S × J → S × J := fun t q =>
    (q.1, ⟨shiftHeight (t * μ q.1) q.2, shiftHeight_mem (hbt t q.1) q.2.2⟩)
  have hK : Continuous fun p : I × (S × J) => K p.1 p.2 :=
    continuous_snd.fst.prodMk ((continuous_shiftHeight.comp
      (((continuous_subtype_val.comp continuous_fst).mul (hμ.comp continuous_snd.fst)).prodMk
        (continuous_subtype_val.comp continuous_snd.snd))).subtype_mk _)
  have hKb : ∀ t, Bijective (K t) := fun t => by
    refine ⟨fun a b e => ?_, fun q => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have e₂' := congrArg Subtype.val e₂
      simp only [← e₁] at e₂'
      exact Prod.ext e₁ (Subtype.ext ((strictMono_shiftHeight (hbt t a.1)).injective e₂'))
    · obtain ⟨u, hu, he⟩ := exists_shiftHeight_eq (m := t * μ q.1) q.2.2
      exact ⟨(q.1, ⟨u, hu⟩), Prod.ext rfl (Subtype.ext he)⟩
  let Φ : I → X → X := fun t x => if h : x ∈ range k then k (K t h.choose) else x
  have happ : ∀ t q, Φ t (k q) = k (K t q) := fun t q => by
    simp only [Φ, dif_pos (mem_range_self q),
      hk.injective (mem_range_self (f := k) q).choose_spec]
  have hout : ∀ t, ∀ x ∉ range k, Φ t x = x := fun t x hx => dif_neg hx
  have hid : ∀ t q, (1 / 2 : ℝ) ≤ |(q.2 : ℝ)| → K t q = q := fun t q hq =>
    Prod.ext rfl (Subtype.ext (shiftHeight_of_le hq))
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  set L := k '' (univ ×ˢ {u : J | |(u : ℝ)| ≤ 1 / 2})
  have hL : IsClosed L := by
    refine ((isCompact_univ.prod ?_).image hk.continuous).isClosed
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    rw [show {u : J | |(u : ℝ)| ≤ 1 / 2} = Subtype.val ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2) from
      ext fun u => by simp [abs_le], Subtype.image_preimage_coe,
      inter_eq_right.2 (Icc_subset_Ioo (by norm_num) (by norm_num))]
    exact isCompact_Icc
  refine ⟨Φ, ?_, fun t => ⟨fun x y e => ?_, fun y => ?_⟩, fun x => ?_, hout,
    fun t s u => ⟨(K t (s, u)).2, happ t _, fun h => Subtype.ext ?_⟩, fun s => ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ range k
    · let e := hk.isEmbedding.toHomeomorph
      have hco : ContinuousOn (fun p : I × X => Φ p.1 p.2) (univ ×ˢ range k) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (hk.continuous.comp (hK.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (e.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk
            fun p => p.2.2))))).congr fun q => ?_
        obtain ⟨⟨t, x⟩, -, a, ha⟩ := q
        change k a = x at ha
        subst ha
        show k (K t (e.symm ⟨k a, _⟩)) = Φ t (k a)
        rw [happ, show e.symm ⟨k a, _⟩ = a from e.symm_apply_apply a]
      exact hco.continuousAt ((isOpen_univ.prod hk.isOpen_range).mem_nhds ⟨trivial, hp⟩)
    · refine continuousAt_snd.congr (Filter.eventually_of_mem
        ((hL.isOpen_compl.preimage continuous_snd).mem_nhds
          fun h => hp (image_subset_range _ _ h)) fun q hq => ?_)
      by_cases hq' : q.2 ∈ range k
      · obtain ⟨a, ha⟩ := hq'
        show q.2 = Φ q.1 q.2
        rw [← ha, happ, hid _ _ (not_lt.1 fun h => hq ⟨a, ⟨trivial, h.le⟩, ha⟩)]
      · exact (hout q.1 _ hq').symm
  · by_cases hx : x ∈ range k <;> by_cases hy : y ∈ range k
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      rw [happ, happ] at e
      rw [(hKb t).1 (hk.injective e)]
    · obtain ⟨a, rfl⟩ := hx
      rw [happ, hout t y hy] at e
      exact absurd ⟨_, e⟩ hy
    · obtain ⟨b, rfl⟩ := hy
      rw [happ, hout t x hx] at e
      exact absurd ⟨_, e.symm⟩ hx
    · rwa [hout t x hx, hout t y hy] at e
  · by_cases hy : y ∈ range k
    · obtain ⟨b, rfl⟩ := hy
      obtain ⟨a, rfl⟩ := (hKb t).2 b
      exact ⟨k a, happ t a⟩
    · exact ⟨y, hout t y hy⟩
  · by_cases hx : x ∈ range k
    · obtain ⟨a, rfl⟩ := hx
      rw [happ]
      exact congrArg k (Prod.ext rfl (Subtype.ext (by simp [K, shiftHeight])))
    · exact hout 0 x hx
  · show shiftHeight (t * μ s) u = u
    simp [shiftHeight, h]
  · refine ⟨abs_lt.1 ((hb s).trans_lt (by norm_num)), (happ 1 _).trans (congrArg k ?_)⟩
    exact Prod.ext rfl (Subtype.ext (by simp [K, shiftHeight]))

end Canon

end
