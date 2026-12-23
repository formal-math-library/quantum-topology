/-
Thin cores along an orbit from a minimum to a maximum.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Cores
import Canon.Lemmas.FurtherProofs.FloerNaturality.GenericSide.Proofs.SpineOrbits

/-!
# Thin cores along an orbit

An orbit of a pseudo-gradient through a point `w` comes from a minimum. In every neighbourhood of
its backward half there is a low core through `w`: the part below a cut that has only this minimum
below it. In the same way an orbit that tends to a maximum gives high cores.

## Main results

* `RefinedNotions.exists_isLowCore`, `RefinedNotions.exists_isHighCore`: the thin cores.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open Canon HandleCalculus FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {f : M → ℝ} {X : M → E3} {φ : ℝ → M → M} {w m : M} {O : Set M}

/-- A cut through `w` close to the orbit that leads from a minimum to `w`. -/
private theorem exists_cut (hf : IsMorseFunction (𝓡 3) f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) (hm : IsLinearZero X m 0) (hw : ¬IsCriticalPoint (𝓡 3) f w)
    (hbot : Tendsto (fun t => φ t w) atBot (𝓝 m)) (hO : IsOpen O) (hmO : m ∈ O)
    (hwO : ∀ t ≤ 0, φ t w ∈ O) :
    ∃ a, IsFlowCut X a ∧ a w = 0 ∧ (∀ x, a x ≤ 0 → x ∈ O) ∧ (∀ x, a x ≤ 0 → x ≠ w → f x < f w) ∧
      ∀ p, IsCriticalPoint (𝓡 3) f p → a p < 0 → p = m := by
  have hXs := hX.contMDiff_field
  have hψ := hX.isLyapunovFlow hf hφ
  have hm0 : X m = 0 := hm.field_eq_zero
  have hXw : X w ≠ 0 := fun h => hw (hX.eq_zero_iff.1 h)
  have hmono : StrictMono fun t => f (φ t w) := hψ.strictMono w hXw
  have hfix : ∀ {p}, X p = 0 → ∀ t, φ t p = p := fun h t => hφ.eq_self_of_field_eq_zero hXs h t
  have hsrc : ∀ {x}, Tendsto (fun t => φ t x) atTop (𝓝 m) → x = m := fun h =>
    hm.eq_of_tendsto_atTop hφ hXs h
  have hbots : ∀ x, ∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a) := fun x => by
    obtain ⟨a, ha, hal⟩ := hψ.reverse.exists_tendsto x
    exact ⟨a, ha, by simpa [comp_def] using hal.comp tendsto_neg_atBot_atTop⟩
  -- a cut with the minimum alone below it
  have hno : HasNoConnection X φ {m} := fun x a b _ _ ha hb hlim hlim' => ha <| by
    rw [mem_singleton_iff] at hb ⊢
    subst hb
    obtain rfl := hsrc hlim'
    simp only [hfix hm0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨n, hn, hnz, -, -⟩ := hno.exists_isFlowCut hXs hφ hψ.finite hψ.continuous_height
    hψ.strictMono
  obtain ⟨l, hl, hlf⟩ := hX.exists_isFlowCut_eq_sub hf hw
  obtain ⟨m', hm', hlim⟩ := hψ.exists_tendsto w
  have hne : m' ≠ m := fun h => hXw (hsrc (h ▸ hlim) ▸ hm0)
  -- the two halves of the orbit
  have hco : Continuous fun t => φ t w := hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hn' : Tendsto (fun t : ℝ => ‖t‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  let A : Set M := insert m (range fun t : ℝ => φ (-‖t‖) w)
  let B : Set M := insert m' (range fun t : ℝ => φ ‖t‖ w)
  have hA : IsClosed A := ((hbot.comp (tendsto_neg_atTop_atBot.comp hn'))
    |>.isCompact_insert_range_of_cocompact (hco.comp continuous_norm.neg)).isClosed
  have hB : IsClosed B := ((hlim.comp hn').isCompact_insert_range_of_cocompact
    (hco.comp continuous_norm)).isClosed
  have hwA : w ∈ A := .inr ⟨0, by simp [hφ.map_zero]⟩
  have hwB : w ∈ B := .inr ⟨0, by simp [hφ.map_zero]⟩
  have hfm : f m < f w := neg_lt_neg_iff.1 <|
    hψ.reverse.height_lt hXw (hbot.comp tendsto_neg_atTop_atBot)
  have hfm' : f w < f m' := hψ.height_lt hXw hlim
  have hflt : ∀ {s t : ℝ}, s < t → f (φ s w) < f (φ t w) := fun h => hmono h
  have hAlt : ∀ x ∈ A, x ≠ w → f x < f w := by
    rintro x (rfl | ⟨t, rfl⟩) hxw
    · exact hfm
    · have ht : t ≠ 0 := fun h => hxw (by simp [h, hφ.map_zero])
      simpa [hφ.map_zero] using hflt (neg_lt_zero.2 (norm_pos_iff.2 ht))
  have hBlt : ∀ x ∈ B, x ≠ w → f w < f x := by
    rintro x (rfl | ⟨t, rfl⟩) hxw
    · exact hfm'
    · have ht : t ≠ 0 := fun h => hxw (by simp [h, hφ.map_zero])
      simpa [hφ.map_zero] using hflt (norm_pos_iff.2 ht)
  have hzero : ∀ {t}, X (φ t w) ≠ 0 := fun {t} h => hXw <| by
    have h1 := hfix h (-t)
    rw [hφ.neg_apply] at h1
    rwa [h1]
  obtain ⟨k, hk, hkz, -, -, hkl⟩ := exists_cut_between hn hl hφ hXs hbots
    (fun x => hψ.exists_tendsto x) hA hB (w := w) (by
      rintro x (rfl | ⟨s, rfl⟩) t ht
      · rw [hfix hm0]
        exact mem_insert _ _
      · refine .inr ⟨t - ‖s‖, ?_⟩
        show φ (-‖t - ‖s‖‖) w = φ t (φ (-‖s‖) w)
        rw [← hφ.map_add, Real.norm_of_nonpos (by linarith [norm_nonneg s]), neg_neg,
          sub_eq_add_neg])
    (by
      rintro x (rfl | ⟨s, rfl⟩) t ht
      · rw [hfix hm']
        exact mem_insert _ _
      · refine .inr ⟨t + ‖s‖, ?_⟩
        show φ ‖t + ‖s‖‖ w = φ t (φ ‖s‖ w)
        rw [← hφ.map_add, Real.norm_of_nonneg (by linarith [norm_nonneg s])])
    (by
      rintro p (rfl | ⟨s, rfl⟩) hp
      · exact (hnz _ hp).2 rfl
      · exact absurd hp hzero)
    (by
      rintro p (rfl | ⟨s, rfl⟩) hp
      · exact lt_of_le_of_ne (not_lt.1 fun h => hne ((hnz _ hp).1 h))
          (hn.ne_zero_of_field_eq_zero hp).symm
      · exact absurd hp hzero)
    (Subset.antisymm (fun x hx => by_contra fun hxw =>
      (hAlt x hx.1 hxw).asymm (hBlt x hx.2 hxw)) (singleton_subset_iff.2 ⟨hwA, hwB⟩))
    (hlf.eq_of_nhds.trans (sub_self _)) (by
      filter_upwards [hlf] with x h1 hx h0
      by_contra hxw
      rw [h1, sub_eq_zero] at h0
      exact hx.elim (fun hx => (hAlt x hx hxw).ne h0) fun hx => (hBlt x hx hxw).ne' h0)
  have hkf : k =ᶠ[𝓝 w] fun x => f x - f w := hkl.trans hlf
  have hkm : ∀ {p}, X p = 0 → k p < 0 → p = m := fun hp h => (hnz _ hp).1 ((hkz _ hp).1 h)
  -- thin it
  obtain ⟨N, hN, hNo, hwN⟩ := eventually_nhds_iff.1 hkf
  obtain ⟨a, ha, haO, haw, hak, hac⟩ := exists_thin_low hk hφ (hkf.eq_of_nhds.trans (sub_self _))
    (O := O ∩ (N ∪ {x | f x < f w}))
    (hO.inter (hNo.union (isOpen_lt hf.1.continuous continuous_const))) (fun x hx => by
      obtain ⟨b, hb, hbx⟩ := hψ.exists_tendsto x
      have h1 : k b ≤ 0 := le_of_tendsto ((hk.contMDiff.continuous.tendsto b).comp hbx)
        (.of_forall fun t => (hx t).le)
      obtain rfl := hkm hb (lt_of_le_of_ne h1 (hk.ne_zero_of_field_eq_zero hb))
      obtain rfl := hsrc hbx
      exact ⟨hmO, .inr hfm⟩) fun t ht => ⟨hwO t ht, by
        rcases ht.eq_or_lt with rfl | ht
        · exact .inl (by rwa [hφ.map_zero])
        · refine .inr ?_
          simpa [hφ.map_zero] using hflt ht⟩
  refine ⟨a, ha, haw, fun x hx => (haO x hx).1, fun x hx hxw => ?_, fun p hp hap => ?_⟩
  · refine (haO x hx).2.elim (fun hxN => ?_) id
    have := hak x hx hxw
    rw [hN x hxN] at this
    linarith
  · have hp0 := hX.eq_zero p hp
    refine hkm hp0 ?_
    rwa [← hac p fun ⟨t, ht⟩ => hk.ne_zero_of_field_eq_zero hp0 (by rwa [hfix hp0] at ht)]

/-- **Thin low cores.** In every neighbourhood of the orbit that leads from a minimum to `w` there
is a low core through `w`. -/
theorem exists_isLowCore (hf : IsMorseFunction (𝓡 3) f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) (hm : IsLinearZero X m 0) (hw : ¬IsCriticalPoint (𝓡 3) f w)
    (hbot : Tendsto (fun t => φ t w) atBot (𝓝 m)) (hO : IsOpen O) (hmO : m ∈ O)
    (hwO : ∀ t ≤ 0, φ t w ∈ O) : ∃ S A, IsLowCore f X S A w ∧ A ⊆ O := by
  obtain ⟨a, ha, haw, haO, hlt, hc⟩ := exists_cut hf hX hφ hm hw hbot hO hmO hwO
  exact ⟨_, _, isLowCore_of_cut hf hX ha haw hlt fun p hp hap => hc p hp hap ▸
    (isLowCritical_iff hf hX hm).2 zero_le_one, haO⟩

/-- **Thin high cores.** In every neighbourhood of the orbit that leads from `w` to a maximum there
is a high core through `w`. -/
theorem exists_isHighCore (hf : IsMorseFunction (𝓡 3) f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) (hm : IsLinearZero X m 3) (hw : ¬IsCriticalPoint (𝓡 3) f w)
    (htop : Tendsto (fun t => φ t w) atTop (𝓝 m)) (hO : IsOpen O) (hmO : m ∈ O)
    (hwO : ∀ t, 0 ≤ t → φ t w ∈ O) : ∃ S B, IsHighCore f X S B w ∧ B ⊆ O := by
  obtain ⟨a, ha, haw, haO, hlt, hc⟩ := exists_cut hf.neg hX.opposite hφ.reverse
    ((isLinearZero_opposite_iff (Nat.zero_le 3)).2 hm) (fun h => hw (isCriticalPoint_neg_iff.1 h))
    (by simpa [comp_def] using htop.comp tendsto_neg_atBot_atTop) hO hmO
    fun t ht => hwO (-t) (neg_nonneg.2 ht)
  have hb : IsFlowCut X fun x => -a x := by simpa using ha.opposite
  exact ⟨_, _, isHighCore_of_cut hf hX hb (by simp [haw])
    (fun x hx hxw => neg_lt_neg_iff.1 (hlt x (neg_nonneg.1 hx) hxw)) fun p hp hap hl => by
      obtain rfl := hc p (isCriticalPoint_neg_iff.2 hp) (neg_pos.1 hap)
      exact absurd ((isLowCritical_iff hf hX hm).1 hl) (by norm_num), fun x hx =>
        haO x (neg_nonneg.1 hx)⟩

end RefinedNotions

end
