import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabEndGraph
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFlip
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFramedPoints

/-!
# Slab bands as graphs near a level

Near a level which a slab band crosses transversally, and near each face, the band consists of
finitely many smooth graphs over the level.

## Main definitions

* `Canon.IsLevelGraphs`

## Main results

* `Canon.IsSlabBand.exists_levelGraph`, `Canon.IsSlabBand.exists_levelGraph_bottom`,
  `Canon.IsSlabBand.exists_levelGraph_top`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l k : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- Within `η` of the level `c` the curves consist of the graphs `q` over the level, in the order
of the first coordinate. -/
structure IsLevelGraphs (γ : Fin a ⊕ Fin l → ℝ → E) (c η : ℝ) (q : Fin k → ℝ → E) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (q j)
  apply_two : ∀ j z, q j z 2 = z
  strictMono : StrictMono fun j => q j c 0
  eq_graph : ∀ d, ∀ t ∈ slabTimes d, |γ d t 2 - c| ≤ η → ∃ j, γ d t = q j (γ d t 2)
  exists_time : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1, |z - c| ≤ η → ∃ d, ∃ t ∈ slabTimes d, γ d t = q j z

lemma IsLevelGraphs.anti {c η η' : ℝ} {q : Fin k → ℝ → E} (h : IsLevelGraphs γ c η q)
    (hη : η' ≤ η) : IsLevelGraphs γ c η' q :=
  { h with
    eq_graph := fun d t ht hz => h.eq_graph d t ht (hz.trans hη)
    exists_time := fun j z hz hz' => h.exists_time j z hz (hz'.trans hη) }

/-- The bottom as a level of graphs. -/
theorem IsSlabBand.exists_levelGraph_bottom (h : IsSlabBand e γ W) :
    ∃ η > (0 : ℝ), ∃ q : Fin n → ℝ → E, IsLevelGraphs γ 0 η q ∧
      ∀ j, q j 0 = γ (.inl (e.symm (.inl j)).1) (((e.symm (.inl j)).2 : ℕ) : ℝ) := by
  obtain ⟨η, hη, q, hq, hq2, hex, hmem⟩ := h.exists_endGraph
  have hend : ∀ j, q j 0 = γ (.inl (e.symm (.inl j)).1) (((e.symm (.inl j)).2 : ℕ) : ℝ) :=
    fun j => by
    have hb : (((e.symm (.inl j)).2 : ℕ) : ℝ) ∈ slabTimes (.inl (e.symm (.inl j)).1 :
        Fin a ⊕ Fin l) := by
      generalize (e.symm (.inl j)).2 = b
      fin_cases b <;> simp [slabTimes]
    have hz : γ (.inl (e.symm (.inl j)).1) (((e.symm (.inl j)).2 : ℕ) : ℝ) 2 = 0 := by
      rw [h.end_height, Prod.mk.eta, Equiv.apply_symm_apply, tangleBoundaryPoint_two]
      simp
    obtain ⟨j', hj', hb', he⟩ := hmem _ _ hb (by rw [hz]; exact hη.le)
    rw [he, hz]
    congr
    refine Sum.inl_injective (α := Fin n) (β := Fin m) (e.symm.injective ?_)
    refine Prod.ext (Sum.inl_injective hj') ?_
    revert hb'
    generalize (e.symm (.inl j)).2 = b, (e.symm (.inl j')).2 = b'
    fin_cases b <;> fin_cases b' <;> norm_num [slabEndParam, endDir]
  refine ⟨η, hη, q, ⟨hq, hq2, ?_, fun d t ht hz => ?_, fun j z hz hz' => ?_⟩, hend⟩
  · simpa only [hend] using h.bottom_strictMono
  · obtain ⟨j, -, -, hj⟩ := hmem d t ht (by simpa using (le_abs_self _).trans hz)
    exact ⟨j, hj⟩
  · obtain ⟨t, ht, he⟩ := hex j z ⟨hz.1, by simpa [abs_of_nonneg hz.1] using hz'⟩
    exact ⟨.inl _, t, ht, he⟩

/-- The top as a level of graphs. -/
theorem IsSlabBand.exists_levelGraph_top (h : IsSlabBand e γ W) :
    ∃ η > (0 : ℝ), ∃ q : Fin m → ℝ → E, IsLevelGraphs γ 1 η q ∧
      ∀ j, q j 1 = γ (.inl (e.symm (.inr j)).1) (((e.symm (.inr j)).2 : ℕ) : ℝ) := by
  obtain ⟨η, hη, q, hq, hend⟩ := h.flip.exists_levelGraph_bottom
  refine ⟨η, hη, fun j z => slabFlip (q j (1 - z)),
    ⟨fun j => contDiff_slabFlip.comp ((hq.contDiff j).comp (contDiff_const.sub contDiff_id)),
      fun j z => by simp [hq.apply_two], ?_, fun d t ht hz => ?_, fun j z hz hz' => ?_⟩,
    fun j => ?_⟩
  · simpa using hq.strictMono
  · obtain ⟨j, hj⟩ := hq.eq_graph d t ht (by simpa [flipCurve, abs_sub_comm] using hz)
    refine ⟨j, ?_⟩
    rw [show flipCurve γ d t 2 = 1 - γ d t 2 by simp [flipCurve]] at hj
    show γ d t = slabFlip (q j (1 - γ d t 2))
    rw [← hj, flipCurve, slabFlip_slabFlip]
  · obtain ⟨d, t, ht, he⟩ := hq.exists_time j (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      (by simpa [abs_sub_comm] using hz')
    exact ⟨d, t, ht, by rw [← he, flipCurve, slabFlip_slabFlip]⟩
  · simp only [sub_self, hend, flipCurve, slabFlip_slabFlip]
    rfl

/-- A transversally crossed level inside the slab as a level of graphs, at given points in the
order of their first coordinates. -/
theorem IsSlabBand.exists_levelGraph (h : IsSlabBand e γ W) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {P : Fin k → E} (hP : StrictMono fun j => P j 0)
    (hlev : ∀ d, ∀ t ∈ slabTimes d, γ d t 2 = c → ∃ j, γ d t = P j)
    (hex : ∀ j, ∃ d, ∃ t ∈ slabTimes d, γ d t = P j ∧ γ d t 2 = c)
    (htr : ∀ d, ∀ t ∈ slabTimes d, γ d t 2 = c → derivWithin (γ d) (slabTimes d) t 2 ≠ 0) :
    ∃ η > (0 : ℝ), ∃ q : Fin k → ℝ → E, IsLevelGraphs γ c η q ∧ ∀ j, q j c = P j := by
  classical
  choose dj tj htj hPj hcj using hex
  choose g hg hgγ hgd using fun d => h.exists_extension d
  -- at each crossing the level is a coordinate
  have key : ∀ j, ∃ q : ℝ → E, ContDiff ℝ ∞ q ∧ (∀ z, q z 2 = z) ∧ q c = P j ∧
      (∀ᶠ t in 𝓝 (tj j), g (dj j) t = q (g (dj j) t 2)) ∧
      ∀ᶠ z in 𝓝 c, ∃ t ∈ slabTimes (dj j), g (dj j) t = q z := by
    intro j
    set d := dj j
    set t₀ := tj j
    set v : ℝ → ℝ := fun t => g d t 2
    have hv : ContDiff ℝ ∞ v := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (hg d)
    have hv0 : v t₀ = c := by simp [v, t₀, d, hgγ _ (htj j), hcj]
    have hdv : deriv v t₀ ≠ 0 := by
      rw [show deriv v t₀ = _ from ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
        |>.comp_hasDerivAt t₀ ((hg d).differentiable (by simp) t₀).hasDerivAt).deriv]
      have := htr d t₀ (htj j) (hcj j)
      rwa [← derivWithin_congr (hgγ d) (hgγ d (htj j)),
        ((hg d).differentiable (by simp) t₀).derivWithin (uniqueDiffOn_slabTimes d t₀ (htj j))]
        at this
    obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 < σ * deriv v t₀ := by
      rcases lt_or_gt_of_ne hdv with h' | h'
      exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
    have htimes : slabTimes d ∈ 𝓝 t₀ := by
      have ht : t₀ ∈ slabTimes d := htj j
      have hz : γ d t₀ 2 = c := hcj j
      clear_value d t₀
      rcases d with i | i
      · refine Icc_mem_nhds (lt_of_le_of_ne ht.1 fun h0 => ?_) (lt_of_le_of_ne ht.2 fun h1 => ?_)
        · have := h.end_height i 0
          rw [Fin.val_zero, Nat.cast_zero, h0, hz, tangleBoundaryPoint_two] at this
          split_ifs at this <;> linarith [hc.1, hc.2]
        · have := h.end_height i 1
          rw [Fin.val_one, Nat.cast_one, ← h1, hz, tangleBoundaryPoint_two] at this
          split_ifs at this <;> linarith [hc.1, hc.2]
      · exact univ_mem
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem htimes
      ((continuous_const.mul (hv.continuous_deriv (by simp))).continuousAt.eventually_const_lt
        hpos))
    rw [Real.closedBall_eq_Icc] at hball
    obtain ⟨H, hH, hHd, hHs, hHv⟩ := exists_extension_deriv_pos isOpen_univ
      (show t₀ - r ≤ t₀ + r by linarith) (subset_univ _) (v := fun t => σ * v t)
      (contDiff_const.mul hv).contDiffOn fun t ht => by
        rw [((hv.differentiable (by simp) t).hasDerivAt.const_mul σ).deriv]
        exact (hball ht).2
    set k := (StrictMono.orderIsoOfSurjective H (strictMono_of_deriv_pos hHd) hHs).toHomeomorph
    have hk : ContDiff ℝ ∞ k.symm := k.contDiff_symm_deriv (f' := deriv H) (fun x => (hHd x).ne')
      (fun x => (hH.differentiable (by simp) x).hasDerivAt) hH
    have hk0 : ∀ t ∈ Icc (t₀ - r) (t₀ + r), k.symm (σ * v t) = t := fun t ht => by
      rw [← show H t = σ * v t from hHv ht]
      exact k.symm_apply_apply t
    have hmem0 : t₀ ∈ Icc (t₀ - r) (t₀ + r) := ⟨by linarith, by linarith⟩
    set q : ℝ → E := fun z => !₂[g d (k.symm (σ * z)) 0, g d (k.symm (σ * z)) 1, z]
    have hgq : ∀ t ∈ Icc (t₀ - r) (t₀ + r), g d t = q (v t) := fun t ht => by
      ext i
      fin_cases i <;> simp [q, hk0 t ht, v]
    refine ⟨q, (contDiff_piLp 2).2 fun i => ?_, fun z => by simp [q], ?_, ?_, ?_⟩
    · have hc' := (hg d).comp (hk.comp ((contDiff_const (c := σ)).mul contDiff_id))
      fin_cases i
      exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hc',
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hc', contDiff_id]
    · rw [← hv0, ← hgq t₀ hmem0, hgγ d (htj j)]
      exact hPj j
    · filter_upwards [Icc_mem_nhds (show t₀ - r < t₀ by linarith) (show t₀ < t₀ + r by linarith)]
        with t ht using hgq t ht
    · have hks : ContinuousAt (fun z => k.symm (σ * z)) c :=
        (hk.continuous.comp (continuous_const.mul continuous_id)).continuousAt
      have hval : k.symm (σ * c) = t₀ := by rw [← hv0]; exact hk0 t₀ hmem0
      filter_upwards [hks.preimage_mem_nhds (t := Icc (t₀ - r) (t₀ + r)) (by
        rw [hval]; exact Icc_mem_nhds (by linarith) (by linarith))] with z hz
      refine ⟨_, (hball hz).1, ?_⟩
      have hvz : v (k.symm (σ * z)) = z := by
        have h1 : σ * v (k.symm (σ * z)) = σ * z := (hHv hz).symm.trans (k.apply_symm_apply _)
        exact mul_left_cancel₀ (fun h0 => by simp [h0] at hσ) h1
      conv_rhs => rw [← hvz]
      exact hgq _ hz
  choose q hq hq2 hqc hqev hqex using key
  -- near the level there are only these graphs
  have hloc : ∀ d, ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |g d t 2 - c| ≤ η → ∃ j, g d t = q j (g d t 2) := by
    intro d
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ ht₀ => ?_
    have hcont : Continuous fun t => |g d t 2 - c| :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (hg d).continuous).sub
        continuous_const).abs
    by_cases hz : g d t₀ 2 = c
    · have ht' := Icc_subset_slabTimes d ht₀
      obtain ⟨j, hj⟩ := hlev d t₀ ht' (by rwa [← hgγ d ht'])
      obtain ⟨hdd, hjt⟩ := h.eq_imp _ _ _ (htj j) _ ht' ((hPj j).trans hj.symm)
      obtain ⟨N, hN, hsame⟩ : ∃ N : ℤ, tj j + N = t₀ ∧ ∀ t, g d t = g (dj j) (t - N) := by
        rcases hjt with hjt | ⟨⟨i, hi⟩, N, hN⟩
        · exact ⟨0, by simp [hjt], fun t => by simp [hdd]⟩
        · refine ⟨N, hN.symm, fun t => ?_⟩
          rw [← hdd, hi, hgγ (.inr i) (mem_univ t), hgγ (.inr i) (mem_univ (t - N))]
          have := (h.periodic i).sub_int_mul_eq (x := t) N
          rw [mul_one] at this
          exact this.symm
      have h1 : Tendsto (fun p : ℝ × ℝ => p.2 - N) (𝓝 (0, t₀)) (𝓝 (tj j)) :=
        (continuous_snd.sub continuous_const).tendsto' _ _ (by simp [← hN])
      filter_upwards [h1.eventually (hqev j)] with p hp _
      exact ⟨j, by rw [hsame]; exact hp⟩
    · have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t₀), p.1 < |g d p.2 2 - c| :=
        continuous_fst.continuousAt.eventually_lt (hcont.comp continuous_snd).continuousAt
          (abs_pos.2 (sub_ne_zero.2 hz))
      exact h1.mono fun p hp hle => absurd hle (not_le.2 hp)
  obtain ⟨η₁, hη₁, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (eventually_all.2 fun j => hqex j)
  obtain ⟨η, ⟨hηloc, hη₁'⟩, hη⟩ := ((((eventually_all.2 hloc).and
    (eventually_le_nhds hη₁)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioi 0)).exists
  refine ⟨η, hη, q, ⟨hq, hq2, by simpa only [hqc] using hP, fun d t ht hz => ?_,
    fun j z _ hz => ?_⟩, hqc⟩
  · obtain ⟨t', ht', he⟩ : γ d t ∈ γ d '' Icc 0 1 := h.image_slabTimes d ▸ mem_image_of_mem _ ht
    obtain ⟨j, hj⟩ := hηloc d t' ht' (by rwa [hgγ d (Icc_subset_slabTimes d ht'), he])
    exact ⟨j, by rw [← he, ← hgγ d (Icc_subset_slabTimes d ht')]; exact hj⟩
  · obtain ⟨t, ht, he⟩ := hball (show z ∈ Metric.closedBall c η₁ by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact hz.trans hη₁') j
    exact ⟨_, t, ht, by rw [← hgγ _ ht]; exact he⟩

end Canon
