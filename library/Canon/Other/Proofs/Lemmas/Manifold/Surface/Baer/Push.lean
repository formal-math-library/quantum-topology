import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.BandMoves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing a graph down across a circle

A part of a curve which runs as a graph in the band of a circle is moved down by a given amount,
by an isotopy which only stretches the fibres and leaves the rest of the curve where it is or
below the circle. The rest keeps its meetings with the necklace, provided it stays out of the
region between the circle and the graph.

## Main results

* `Canon.Necklace.IsCircleBand.exists_push`: the push.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace.IsCircleBand

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} {N : Necklace F n} {e : ℝ × ℝ → F} {i : ZMod n}

/-- A smooth periodic function is bounded. -/
theorem exists_bound_of_periodic {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f 1) :
    ∃ M, ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc 0 1))
  refine ⟨M, fun x => ?_⟩
  rw [← hp.sub_int_mul_eq (n := ⌊x⌋) (x := x)]
  exact hM _ ⟨by rw [mul_one]; linarith [Int.floor_le x],
    by rw [mul_one]; linarith [Int.lt_floor_add_one x]⟩

/-- **Push.** Let the closed curve avoid on `[t₁, t₀ + 1]` the points between the circle and the
graph of `h` where `χ` lives. Then an isotopy fixing `P` moves the points below the graph down,
those above the circle by `C * χ`, and this part of the curve keeps its meetings and crossings. -/
theorem exists_push (he : N.IsCircleBand e i) {h χ : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhp : Periodic h 1) (hχ : ContDiff ℝ ∞ χ) (hχp : Periodic χ 1)
    (hχ0 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C) {P : Set F}
    (hP : ∀ x y, e (x, y) ∈ P → χ x = 0) {β : ℝ → F} (hβ : Continuous β) {t₀ t₁ : ℝ}
    (hfree : ∀ u ∈ tsupport χ, ∀ y ∈ Icc 0 (h u), e (u, y) ∉ β '' Icc t₁ (t₀ + 1)) :
    ∃ g : F → F, IsSmoothlyIsotopicToId (𝓡 2) P g ∧
      (∀ u y, y ≤ h u → ∃ y' ≤ y, g (e (u, y)) = e (u, y') ∧ (0 ≤ y → y' = y - C * χ u)) ∧
      ∀ τ ∈ Icc t₁ (t₀ + 1), (g (β τ) ∈ N.graph ↔ β τ ∈ N.graph) ∧
        (β τ ∈ N.core i → g (β τ) = β τ) ∧
        ∀ j, N.IsCrossing β τ j → N.IsCrossing (fun s => g (β s)) τ j := by
  have hb := he.isAnnularBand
  obtain ⟨M, hM⟩ := exists_bound_of_periodic hh.continuous hhp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set O : Set F := β '' Icc t₁ (t₀ + 1) with hOdef
  have hO : IsCompact O := isCompact_Icc.image hβ
  -- the gap above the graph
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ u ∈ tsupport χ, ∀ y, 0 ≤ y → e (u, y) ∈ O → h u + δ < y := by
    set K : Set (ℝ × ℝ) :=
      (e ⁻¹' O) ∩ ((tsupport χ ∩ Icc 0 1) ×ˢ Icc 0 (M + 1)) with hKdef
    have hhc := hh.continuous
    have hK : IsCompact K := by
      refine IsCompact.inter_left ?_ (hO.isClosed.preimage hb.contMDiff.continuous)
      exact (isCompact_Icc.inter_left (isClosed_tsupport χ)).prod isCompact_Icc
    have hpos : ∀ q ∈ K, 0 < q.2 - h q.1 := fun q hq => by
      by_contra hle
      exact hfree q.1 hq.2.1.1 q.2 ⟨hq.2.2.1, by linarith [not_lt.1 hle]⟩ hq.1
    obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ q ∈ K, δ ≤ q.2 - h q.1 := by
      rcases K.eq_empty_or_nonempty with hKe | hne
      · exact ⟨1, one_pos, by simp [hKe]⟩
      · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne
          (f := fun q : ℝ × ℝ => q.2 - h q.1) (by fun_prop)
        exact ⟨_, hpos q hq, fun p hp => hmin hp⟩
    refine ⟨min (δ / 2) (1 / 2), by positivity, fun u hu y hy hO' => ?_⟩
    have hm1 := min_le_left (δ / 2) (1 / 2)
    have hm2 := min_le_right (δ / 2) (1 / 2)
    by_cases hyM : y ≤ M + 1
    · have hu' : Int.fract u ∈ tsupport χ := by
        have : (fun z => z + (⌊u⌋ : ℝ)) ⁻¹' tsupport χ = tsupport χ := by
          rw [tsupport]
          show (Homeomorph.addRight (⌊u⌋ : ℝ)) ⁻¹' closure (support χ) = _
          rw [Homeomorph.preimage_closure]
          congr 1
          ext z
          simp [Function.mem_support, ← hχp.sub_int_mul_eq (n := ⌊u⌋) (x := z + ⌊u⌋)]
        rw [← this, mem_preimage, Int.fract_add_floor]
        exact hu
      have hmem : ((Int.fract u, y) : ℝ × ℝ) ∈ K :=
        ⟨show e (Int.fract u, y) ∈ O by rwa [hb.apply_fract],
          ⟨hu', Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hy, hyM⟩
      have h1 := hδK _ hmem
      have h2 : h (Int.fract u) = h u := by
        rw [← hhp.sub_int_mul_eq (n := ⌊u⌋) (x := u), mul_one, Int.self_sub_floor]
      simp only [h2] at h1
      linarith
    · linarith [(abs_le.1 (hM u)).2]
  -- the displacement
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv_smoothTransition
  set L : ℝ := 2 * (C * B + 1) with hL
  have hL0 : 0 < L := by positivity
  set σ := Real.smoothTransition
  set w : ℝ × ℝ → ℝ := fun q =>
    -(C * χ q.1) * (σ (1 - (q.2 - h q.1) / δ) * σ ((q.2 + M + L) / L)) with hwdef
  have hw : ContDiff ℝ ∞ w := by
    have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    fun_prop
  have hwp : ∀ q, w (q + (1, 0)) = w q := fun q => by simp [hwdef, hχp q.1, hhp q.1]
  have hwr : ∀ q : ℝ × ℝ, 2 * M + L + δ + 1 ≤ |q.2| → w q = 0 := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hM q.1)
    rcases le_or_gt 0 q.2 with hy | hy
    · rw [abs_of_nonneg hy] at hq
      have : σ (1 - (q.2 - h q.1) / δ) = 0 := Real.smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, le_div_iff₀ hδ]; linarith)
      simp [hwdef, this]
    · rw [abs_of_neg hy] at hq
      have : σ ((q.2 + M + L) / L) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le)
      simp [hwdef, this]
  have hwpos : ∀ q, 0 < 1 + fderiv ℝ w q (0, 1) := fun q => by
    have hσd : ∀ z, HasDerivAt σ (deriv σ z) z := fun z =>
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
        (by simp) z).hasDerivAt
    have hline : HasDerivAt (fun s : ℝ => w (q + s • ((0 : ℝ), (1 : ℝ))))
        (-(C * χ q.1) * (deriv σ (1 - (q.2 - h q.1) / δ) * (-(1 / δ)) * σ ((q.2 + M + L) / L) +
          σ (1 - (q.2 - h q.1) / δ) * (deriv σ ((q.2 + M + L) / L) * (1 / L)))) 0 := by
      have e1 : HasDerivAt (fun s : ℝ => 1 - (q.2 + s - h q.1) / δ) (-(1 / δ)) 0 := by
        simpa using
          ((((hasDerivAt_id (0 : ℝ)).const_add q.2).sub_const (h q.1)).div_const δ).const_sub 1
      have e2 : HasDerivAt (fun s : ℝ => (q.2 + s + M + L) / L) (1 / L) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).const_add q.2).add_const M).add_const L).div_const L
      have f1 : HasDerivAt (fun s : ℝ => σ (1 - (q.2 + s - h q.1) / δ))
          (deriv σ (1 - (q.2 - h q.1) / δ) * (-(1 / δ))) 0 :=
        (hσd _).comp_of_eq 0 e1 (by simp)
      have f2 : HasDerivAt (fun s : ℝ => σ ((q.2 + s + M + L) / L))
          (deriv σ ((q.2 + M + L) / L) * (1 / L)) 0 :=
        (hσd _).comp_of_eq 0 e2 (by simp)
      simpa [hwdef, Function.comp_def] using (f1.mul f2).const_mul (-(C * χ q.1))
    have h1 : HasDerivAt (fun s : ℝ => q + s • ((0 : ℝ), (1 : ℝ))) ((0 : ℝ), (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (1 : ℝ))).const_add q
    have h2 := (hw.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    rw [h2.unique hline]
    obtain ⟨hχ1, hχ2⟩ := hχ0 q.1
    have hCχ : 0 ≤ C * χ q.1 := mul_nonneg hC hχ1
    have hCχ' : C * χ q.1 ≤ C := mul_le_of_le_one_right hC hχ2
    set a := deriv σ (1 - (q.2 - h q.1) / δ)
    set b := deriv σ ((q.2 + M + L) / L)
    set u := σ (1 - (q.2 - h q.1) / δ)
    set v := σ ((q.2 + M + L) / L)
    have ha : 0 ≤ a := Real.smoothTransition.monotone.deriv_nonneg
    have hb' : b ≤ B := (le_abs_self b).trans (hB _)
    have hb0 : 0 ≤ b := Real.smoothTransition.monotone.deriv_nonneg
    have hu : u ≤ 1 := Real.smoothTransition.le_one _
    have hu0 : 0 ≤ u := Real.smoothTransition.nonneg _
    have hv0 : 0 ≤ v := Real.smoothTransition.nonneg _
    have hub : u * b ≤ B := (mul_le_of_le_one_left hb0 hu).trans hb'
    have h3 : C * χ q.1 * (u * b) ≤ C * B := mul_le_mul hCχ' hub (by positivity) hC
    have h4 : C * χ q.1 * (u * (b * (1 / L))) < 1 := by
      rw [show C * χ q.1 * (u * (b * (1 / L))) = C * χ q.1 * (u * b) / L by ring,
        div_lt_one hL0]
      nlinarith
    have h5 : 0 ≤ C * χ q.1 * (a * (1 / δ) * v) := by positivity
    nlinarith
  obtain ⟨g, hg, -, hgP⟩ := hb.exists_isotopy_displace hw hwp hwr (0, 1) hwpos
  have hge : ∀ u y, g (e (u, y)) = e (u, y + w (u, y)) := fun u y => by
    rw [hg]; simp
  have hw0 : ∀ u y, χ u = 0 → w (u, y) = 0 := fun u y h => by simp [hwdef, h]
  have hwle : ∀ q, w q ≤ 0 := fun q => mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (mul_nonneg hC (hχ0 _).1))
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
  refine ⟨g, hgP P fun q hq => hw0 q.1 q.2 (hP q.1 q.2 (by simpa using hq)), fun u y hy => ?_,
    fun τ hτ => ?_⟩
  · refine ⟨y + w (u, y), by linarith [hwle (u, y)], hge u y, fun h0 => ?_⟩
    have h1 : σ (1 - (y - h u) / δ) = 1 := Real.smoothTransition.one_of_one_le (by
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) hδ.le])
    have h2 : σ ((y + M + L) / L) = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hL0).2 (by linarith))
    simp only [hwdef, h1, h2]
    ring
  · -- points of the rest are fixed nearby or are below the circle
    by_cases hr : β τ ∈ range e
    swap
    · have hfix : g (β τ) = β τ := by
        obtain ⟨F', G', -, -, -, -, hfx, -, h1⟩ := hgP {β τ} fun q hq => (hr ⟨q, hq⟩).elim
        exact (h1 _).symm.trans (hfx 1 _ rfl)
      refine ⟨by rw [hfix], fun _ => hfix, fun j hj => ?_⟩
      have hev : ∀ᶠ s in 𝓝 τ, g (β s) = β s := by
        have hcl : IsClosed (e '' {q | |q.2| ≤ 2 * M + L + δ + 1}) := by
          have : e '' {q : ℝ × ℝ | |q.2| ≤ 2 * M + L + δ + 1} =
              e '' (Icc 0 1 ×ˢ Icc (-(2 * M + L + δ + 1)) (2 * M + L + δ + 1)) := by
            refine Subset.antisymm ?_ (image_mono fun q hq => abs_le.2 hq.2)
            rintro - ⟨q, hq, rfl⟩
            exact ⟨(Int.fract q.1, q.2),
              ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hq⟩, hb.apply_fract q.1 q.2⟩
          rw [this]
          exact ((isCompact_Icc.prod isCompact_Icc).image hb.contMDiff.continuous).isClosed
        filter_upwards [hβ.continuousAt.eventually_mem
          (hcl.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h))] with s hs
        obtain ⟨F', G', -, -, -, -, hfx, -, h1⟩ := hgP {β s} fun q hq => by
          refine hwr q (le_of_lt (not_le.1 fun h => hs ⟨q, h, hq⟩))
        exact (h1 _).symm.trans (hfx 1 _ rfl)
      obtain ⟨γ, hγ, hu, hrest⟩ := hj
      exact ⟨γ, hγ, Filter.EventuallyEq.trans hev hu, hrest⟩
    obtain ⟨⟨u, y⟩, hq⟩ := hr
    have hO' : e (u, y) ∈ O := hq ▸ mem_image_of_mem β hτ
    rw [← hq, hge]
    rcases lt_or_ge y 0 with hy | hy
    · have hy' : y + w (u, y) < 0 := add_neg_of_neg_of_nonpos hy (hwle _)
      refine ⟨by rw [he.mem_graph_iff, he.mem_graph_iff]; simp [hy.ne, hy'.ne],
        fun h => absurd ((he.mem_core_self_iff u y).1 h) hy.ne, fun j hj => ?_⟩
      have hgr : β τ ∈ N.graph := mem_iUnion.2 ⟨j, hj.mem_core_iff.2 rfl⟩
      rw [← hq, he.mem_graph_iff, or_iff_right hy.ne] at hgr
      obtain ⟨m, hm⟩ : ∃ m : ℤ, u = m / 2 := by
        obtain ⟨m, rfl | rfl⟩ := sin_two_pi_mul_eq_zero_iff.1 hgr
        · exact ⟨2 * m, by push_cast; ring⟩
        · exact ⟨2 * m + 1, by push_cast; ring⟩
      set e' : ℝ × ℝ → F := fun q => e (q.1 + m / 2, q.2)
      have he' : N.IsCircleBand e' i := by
        obtain ⟨ε, η, k, hε, hη, hee⟩ := id he
        rcases hε with rfl | rfl
        · exact ⟨1, η, m + k, .inl rfl, hη, fun q => by
            simp only [e', hee]; push_cast; ring_nf⟩
        · exact ⟨-1, η, k - m, .inr rfl, hη, fun q => by
            simp only [e', hee]; push_cast; ring_nf⟩
      have hq' : β τ = e' (0, y) := by simp [e', ← hq, hm]
      obtain ⟨γ, hγ, hu, hγ0, hd⟩ := he'.exists_coord_fibre hj hq'
      refine he'.isCrossing_fibre (γ := fun s => ((γ s).1, (γ s).2 + w ((γ s).1 + m / 2, (γ s).2)))
        ?_ ?_ (by simp [hγ0]) hd ?_ ?_
      · exact hγ.fst.prodMk (hγ.snd.add
          (hw.contDiffAt.comp τ ((hγ.fst.add contDiffAt_const).prodMk hγ.snd)))
      · filter_upwards [hu] with s hs
        show g (β s) = _
        rw [hs, comp_apply, comp_apply]
        simp only [e', hge]
      · simp only [hγ0, zero_add]
        rw [← hm]
        exact hy'.ne
      · obtain ⟨k, hk1, hk2, hcore, huniq⟩ := he'.exists_fibre
        obtain rfl := huniq y hy.ne j (hq' ▸ hj.mem_core_iff.2 rfl)
        have h0 := hcore (y + w (u, y))
        show g (β τ) ∈ N.core j
        rw [← hq, hge]
        simpa [e', hm] using h0
    · -- nothing moves at or near such a point
      have hgood : χ u = 0 ∨ h u + δ < y := by
        by_cases hu : u ∈ tsupport χ
        · exact .inr (hgap u hu y hy hO')
        · exact .inl (image_eq_zero_of_notMem_tsupport hu)
      have hzero : ∀ᶠ p in 𝓝 ((u, y) : ℝ × ℝ), w p = 0 := by
        by_cases hu : u ∈ tsupport χ
        · have hlt : ((u, y) : ℝ × ℝ) ∈ {p : ℝ × ℝ | h p.1 + δ < p.2} := hgap u hu y hy hO'
          filter_upwards [(isOpen_lt (by fun_prop) continuous_snd).mem_nhds hlt] with p hp
          have : σ (1 - (p.2 - h p.1) / δ) = 0 := Real.smoothTransition.zero_of_nonpos (by
            rw [sub_nonpos, le_div_iff₀ hδ]; linarith [hp.le])
          simp [hwdef, this]
        · filter_upwards [(continuous_fst.tendsto (u, y)).eventually
            ((isClosed_tsupport χ).isOpen_compl.mem_nhds hu)] with p hp
          exact hw0 p.1 p.2 (image_eq_zero_of_notMem_tsupport hp)
      have hfix : ∀ᶠ z in 𝓝 (β τ), g z = z := by
        rw [← hq, ← hb.isLocalDiffeomorph.isLocalHomeomorph.map_nhds_eq (u, y), eventually_map]
        filter_upwards [hzero] with p hp
        rw [hg, hp, zero_smul, add_zero]
      refine ⟨?_, fun _ => ?_, fun j hj => ?_⟩
      · rw [hzero.self_of_nhds, add_zero]
      · rw [hzero.self_of_nhds, add_zero]
      · obtain ⟨γ, hγ, hu, hrest⟩ := hj
        exact ⟨γ, hγ, Filter.EventuallyEq.trans (hβ.continuousAt.eventually hfix) hu, hrest⟩

end Canon.Necklace.IsCircleBand

end
