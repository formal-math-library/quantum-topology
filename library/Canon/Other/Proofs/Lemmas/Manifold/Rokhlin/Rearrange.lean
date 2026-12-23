import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Double
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.IndexShift
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MorseFilling

/-!
# Ordered Morse functions on fillings

An adapted Morse function of a filling of a three-manifold extends to the double, where a shift
orders its critical values below one by index. Brought back to the filling and rescaled, the sum
is an ordered Morse function.

## Main results

* `Canon.Bordism.exists_isOrderedMorse`: every filling has an ordered Morse function.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

/-- Every filling of a closed three-manifold has an ordered Morse function. -/
theorem exists_isOrderedMorse {M : ClosedOrientedManifold 3}
    (W : Bordism M (ClosedOrientedManifold.empty 3)) : ∃ f a b, W.IsOrderedMorse f a b := by
  obtain ⟨f, hf, hfc⟩ := exists_isAdaptedMorseFunction_filling W
  obtain ⟨D, _, _, _, _, _, j, F, hj, hjd, hF, hFj, hrange, hF1⟩ := exists_double hf hfc
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, (∀ p ∈ {p | IsCriticalPoint (𝓡 4) F p}, δ < |F p - 1|) ∧
      δ ∈ Ioi 0 :=
    (((hF.finite_setOf_isCriticalPoint.eventually_all (l := 𝓝[>] (0 : ℝ))).2 fun p hp =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds
        (abs_pos.2 (sub_ne_zero.2 fun h => hF1 p h hp)))).and self_mem_nhdsWithin).exists
  set C := {y | |F y - 1| ≤ δ}
  have hC : IsClosed C := isClosed_le ((hF.1.continuous.sub continuous_const).abs) continuous_const
  obtain ⟨G, hG, hGC, -, hiff, hval, hchart⟩ :=
    exists_isMorseFunction_forall_isMorseChart_of_finite hF hF.finite_setOf_isCriticalPoint hC
  have hG1 : ∀ p, IsCriticalPoint (𝓡 4) G p → G p ≠ 1 := fun p hp => by
    rw [hval p ((hiff p).1 hp)]
    exact fun h => hF1 p h ((hiff p).1 hp)
  obtain ⟨s, X, hs, hs04, ⟨c₁, hc₁, hs4⟩, hGX, hsX, hsp⟩ := exists_index_shift hG
    (fun p hp => hchart p ((hiff p).1 hp) fun h => (hδ p ((hiff p).1 hp)).not_ge h) hG1
  have hcritF : ∀ w, (collarModel 3).IsInteriorPoint w →
      (IsCriticalPoint (𝓡 4) F (j w) ↔ IsCriticalPoint (collarModel 3) f w) := fun w hw => by
    rw [← isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hjd w hw)
      (hF.1.mdifferentiableAt (by simp)), show F ∘ j = f from funext hFj]
  -- the values of the changed function on the filling
  have hlow : ∀ y, 0 ≤ G y := fun y => by
    have : Nonempty D := ⟨y⟩
    obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hG.1.continuous.continuousOn
    refine le_trans ?_ (hz (mem_univ y))
    have hzc := isCriticalPoint_of_isLocalExtr hG.1 BoundarylessManifold.isInteriorPoint
      (Or.inl (hz.isLocalMin univ_mem))
    rw [hval z ((hiff z).1 hzc)]
    rcases le_or_gt (F z) 1 with h | h
    · obtain ⟨w, rfl⟩ := hrange z h
      rw [hFj]
      exact (hf.mem_Icc w).1
    · linarith
  have hbd : ∀ w, ¬(collarModel 3).IsInteriorPoint w → f w = 1 := fun w hw => by
    have h : w ∈ (collarModel 3).boundary W.carrier :=
      ((collarModel 3).isBoundaryPoint_iff_not_isInteriorPoint w).2 hw
    rw [W.boundary_eq_inBoundary_of_empty, ← hf.preimage_one] at h
    exact h
  have hGbd : ∀ w, ¬(collarModel 3).IsInteriorPoint w → (G ∘ j) =ᶠ[𝓝 w] f := fun w hw => by
    have h : ∀ᶠ z in 𝓝 w, |f z - 1| < δ := by
      refine ((hf.isMorse.1.continuous.sub continuous_const).abs.tendsto w).eventually
        (eventually_lt_nhds ?_)
      show |f w - 1| < δ
      rw [hbd w hw, sub_self, abs_zero]
      exact hδ0
    filter_upwards [h] with z hz
    exact (hGC (show |F (j z) - 1| ≤ δ by rw [hFj]; exact hz.le)).trans (hFj z)
  have hGj : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ (G ∘ j) := hG.1.comp hj
  have hcritG : ∀ w, (collarModel 3).IsInteriorPoint w →
      (IsCriticalPoint (collarModel 3) (G ∘ j) w ↔ IsCriticalPoint (collarModel 3) f w) :=
    fun w hw => (isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hjd w hw)
      (hG.1.mdifferentiableAt (by simp))).trans ((hiff _).trans (hcritF w hw))
  have hGval : ∀ w, IsCriticalPoint (collarModel 3) f w → G (j w) = f w := fun w hw => by
    rw [hval _ ((hcritF w (hf.isMorse.2 w hw).1).2 hw), hFj]
  have hhigh : ∀ w, (collarModel 3).IsInteriorPoint w → G (j w) < 1 := fun w hw => by
    have : Nonempty W.carrier := ⟨w⟩
    obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hGj.continuous.continuousOn
    have hmax : ∀ v, (collarModel 3).IsInteriorPoint v → (∀ u, G (j u) ≤ G (j v)) →
        G (j v) < 1 := fun v hv hle => by
      have := (hcritG v hv).1 (isCriticalPoint_of_isLocalExtr hGj hv
        (Or.inr (Eventually.of_forall hle)))
      rw [hGval v this]
      exact (hf.criticalValue_mem_Ioo this).2
    by_cases hzi : (collarModel 3).IsInteriorPoint z
    · exact (hz (mem_univ w)).trans_lt (hmax z hzi fun u => hz (mem_univ u))
    · have h1 : G (j z) = 1 := (hGbd z hzi).eq_of_nhds.trans (hbd z hzi)
      exact lt_of_le_of_ne (h1 ▸ hz (mem_univ w)) fun h => (hmax w hw fun u =>
        (h.trans h1.symm) ▸ hz (mem_univ u)).ne h
  -- the ordered function
  obtain ⟨K, hK⟩ : ∃ K : D → ℝ, K = fun y => G y + s y := ⟨_, rfl⟩
  obtain ⟨H, hHK⟩ : ∃ H : D → ℝ, H = fun y => 1 / 6 + 1 / 6 * K y := ⟨_, rfl⟩
  have hHe : ∀ y, H y = 1 / 6 + 1 / 6 * (G y + s y) := fun y => by rw [hHK, hK]
  obtain ⟨h, hhdef⟩ : ∃ h : W.carrier → ℝ, h = H ∘ j := ⟨_, rfl⟩
  have hh : ∀ w, h w = 1 / 6 + 1 / 6 * (G (j w) + s (j w)) := fun w => by
    rw [hhdef, comp_apply, hHe]
  have hKs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ K := hK ▸ hG.1.add hs
  have hHs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ H :=
    hHK ▸ contMDiff_const.add (contMDiff_const.mul hKs)
  have hhs : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ h := hhdef ▸ hHs.comp hj
  have hH : ∀ y, ¬IsCriticalPoint (𝓡 4) G y → ¬IsCriticalPoint (𝓡 4) H y := fun y hy hc => by
    rw [hHK] at hc
    have hc' := ((isCriticalPoint_affine_iff (hKs.mdifferentiableAt (by simp)) (1 / 6 : ℝ)
      (by norm_num : (1 / 6 : ℝ) ≠ 0)).1 hc).2
    rw [hK] at hc'
    have h0 := DFunLike.congr_fun ((((hG.1.mdifferentiableAt (by simp)).hasMFDerivAt.add
      (hs.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv).symm.trans hc') (X y)
    change differential (𝓡 4) 𝓘(ℝ, ℝ) G y (X y) + differential (𝓡 4) 𝓘(ℝ, ℝ) s y (X y) = (0 : ℝ)
      at h0
    linarith [hGX y hy, hsX y]
  have hbdh : ∀ w, ¬(collarModel 3).IsInteriorPoint w →
      h =ᶠ[𝓝 w] fun z => 5 / 6 + 1 / 6 * f z := fun w hw => by
    filter_upwards [hGbd w hw, (hf.isMorse.1.continuous.tendsto w).eventually
      (eventually_gt_nhds (show c₁ < f w by rw [hbd w hw]; exact hc₁))] with z hz hz'
    rw [comp_apply] at hz
    rw [hh, hz, hs4 (j z) (hz.symm ▸ hz'.le)]
    ring
  have hcrit : ∀ w, IsCriticalPoint (collarModel 3) h w → IsCriticalPoint (collarModel 3) f w :=
    fun w hw => by
      by_cases hwi : (collarModel 3).IsInteriorPoint w
      · refine (hcritG w hwi).1 ((isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hjd w hwi)
          (hG.1.mdifferentiableAt (by simp))).2 (by_contra fun hy => hH _ hy ?_))
        exact (isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hjd w hwi)
          (hHs.mdifferentiableAt (by simp))).1 (hhdef ▸ hw)
      · refine (isCriticalPoint_affine_iff (hf.isMorse.1.mdifferentiableAt (by simp)) (5 / 6 : ℝ)
          (by norm_num : (1 / 6 : ℝ) ≠ 0)).1 ⟨?_, ?_⟩
        · exact hw.1.congr_of_eventuallyEq (hbdh w hwi).symm
        · exact (hbdh w hwi).mfderiv_eq.symm.trans hw.2
  -- the values and indices at the critical points
  have hat : ∀ w, IsCriticalPoint (collarModel 3) f w →
      IsNondegenerateCriticalPoint (collarModel 3) h w ∧
      h w = 1 / 6 + 1 / 6 * (f w + s (j w)) ∧
      ∃ i, hessianIndex (collarModel 3) h w = i ∧
        (i ≤ 1 → s (j w) = 0) ∧ (i = 2 → s (j w) = 2) ∧ (3 ≤ i → s (j w) = 4) := by
    intro w hw
    have hwi := (hf.isMorse.2 w hw).1
    have hp : IsCriticalPoint (𝓡 4) G (j w) := (hiff _).2 ((hcritF w hwi).2 hw)
    obtain ⟨i, χ, hχ⟩ := hchart _ ((hiff _).1 hp) fun hh => (hδ _ ((hiff _).1 hp)).not_ge hh
    have hi : HasMorseIndex 4 G (j w) (min i 4) :=
      ⟨min_le_right _ _, χ, hχ.1, hχ.2.1, hχ.2.2.1, fun x hx => by
        simpa only [morseSign_min] using hχ.2.2.2 x hx⟩
    obtain ⟨hsloc, hsval⟩ := hsp _ hp
    obtain ⟨hi4, ψ, hψ⟩ := hi.affine (1 / 6 + 1 / 6 * s (j w)) (c := 1 / 6) (by norm_num)
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hsloc
    have hψH : IsMorseChart H (j w) (min i 4) (ψ.restr U) :=
      hψ.restr hUo hpU fun x hx => by rw [hHe, hU x hx]; ring
    have hH2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) 2 H (j w) :=
      hHs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
    have hGw : G (j w) = f w := hGval w hw
    refine ⟨hhdef ▸ (hψH.isNondegenerateCriticalPoint hH2).comp_isLocalDiffeomorphAt (hjd w hwi),
      by rw [hh, hGw], min i 4, ?_,
      hsval (hGw.symm ▸ (hf.criticalValue_mem_Ioo hw).2) _ hi⟩
    rw [hhdef]
    exact (hessianIndex_comp_isLocalDiffeomorphAt (hjd w hwi)
      BoundarylessManifold.isInteriorPoint hH2
      (hψH.isNondegenerateCriticalPoint hH2).2.2.1).trans (hψH.hessianIndex_eq hi4 hH2)
  have hcases : ∀ w, IsCriticalPoint (collarModel 3) f w →
      (hessianIndex (collarModel 3) h w ≤ 1 ∧ h w < 1 / 3) ∨
      (hessianIndex (collarModel 3) h w = 2 ∧ h w ∈ Ioo (1 / 2) (2 / 3)) ∨
      (3 ≤ hessianIndex (collarModel 3) h w ∧ 5 / 6 < h w) := fun w hw => by
    obtain ⟨-, hv, i, hi, h01, h2, h3⟩ := hat w hw
    obtain ⟨hf0, hf1⟩ := hf.criticalValue_mem_Ioo hw
    rw [hi, hv, mem_Ioo]
    rcases lt_trichotomy i 2 with hlt | rfl | hgt
    · exact Or.inl ⟨by omega, by rw [h01 (by omega)]; linarith⟩
    · exact Or.inr (Or.inl ⟨rfl, by rw [h2 rfl]; constructor <;> linarith⟩)
    · exact Or.inr (Or.inr ⟨by omega, by rw [h3 (by omega)]; linarith⟩)
  have hint : ∀ w, (collarModel 3).IsInteriorPoint w → h w < 1 := fun w hw => by
    have := hhigh w hw
    have := (hs04 (j w)).2
    rw [hh]
    linarith
  have hone : ∀ w, ¬(collarModel 3).IsInteriorPoint w → h w = 1 := fun w hw => by
    rw [(hbdh w hw).eq_of_nhds, hbd w hw]; norm_num
  refine ⟨h, 5 / 12, 3 / 4, ⟨⟨hhs, fun w hw => (hat w (hcrit w hw)).1⟩, fun w => ⟨?_, ?_⟩, ?_, ?_,
    hf.boundary_eq, hf.finite_criticalPoints.subset fun w hw => hcrit w hw,
    fun v hv w hw e => ?_, fun {w} hw => ?_⟩, by norm_num, by norm_num, by norm_num,
    fun w hw => ?_, fun w hw hlt => ?_, fun w hw hmem => ?_, fun w hw hlt => ?_⟩
  · rw [hh]
    linarith [hlow (j w), (hs04 (j w)).1]
  · by_cases hw : (collarModel 3).IsInteriorPoint w
    · exact (hint w hw).le
    · exact (hone w hw).le
  · refine eq_empty_of_forall_notMem fun w hw => ?_
    rw [mem_preimage, mem_singleton_iff, hh] at hw
    linarith [hlow (j w), (hs04 (j w)).1]
  · ext w
    rw [← W.boundary_eq_inBoundary_of_empty]
    change h w = 1 ↔ (collarModel 3).IsBoundaryPoint w
    rw [(collarModel 3).isBoundaryPoint_iff_not_isInteriorPoint]
    exact ⟨fun e hw => (hint w hw).ne e, hone w⟩
  · obtain ⟨-, ev, i, -, v01, v2, v3⟩ := hat v (hcrit v hv)
    obtain ⟨-, ew, k, -, w01, w2, w3⟩ := hat w (hcrit w hw)
    obtain ⟨a0, a1⟩ := hf.criticalValue_mem_Ioo (hcrit v hv)
    obtain ⟨b0, b1⟩ := hf.criticalValue_mem_Ioo (hcrit w hw)
    have hS : ∀ {n : ℕ} {x : ℝ}, (n ≤ 1 → x = 0) → (n = 2 → x = 2) → (3 ≤ n → x = 4) →
        x = 0 ∨ x = 2 ∨ x = 4 := fun {n x} h1 h2 h3 => by
      rcases lt_trichotomy n 2 with hn | hn | hn
      exacts [Or.inl (h1 (by omega)), Or.inr (Or.inl (h2 hn)), Or.inr (Or.inr (h3 (by omega)))]
    rw [ev, ew] at e
    refine hf.injOn_criticalPoints (hcrit v hv) (hcrit w hw) ?_
    rcases hS v01 v2 v3 with x | x | x <;> rcases hS w01 w2 w3 with y | y | y <;>
      rw [x, y] at e <;> linarith
  · exact ⟨by rw [hh]; linarith [hlow (j w), (hs04 (j w)).1],
      hint w (hf.isMorse.2 w (hcrit w hw)).1⟩
  · rcases hcases w (hcrit w hw) with h' | ⟨-, h'⟩ | h'
    · constructor <;> linarith [h'.2]
    · constructor <;> linarith [h'.1, h'.2]
    · constructor <;> linarith [h'.2]
  · rcases hcases w (hcrit w hw) with h' | ⟨-, h'⟩ | h'
    · exact h'.1
    · linarith [h'.1]
    · linarith [h'.2]
  · rcases hcases w (hcrit w hw) with h' | h' | h'
    · linarith [hmem.1, h'.2]
    · exact h'.1
    · linarith [hmem.2, h'.2]
  · rcases hcases w (hcrit w hw) with h' | ⟨-, h'⟩ | h'
    · linarith [h'.2]
    · linarith [h'.2]
    · exact h'.1

end Bordism

end Canon

end
