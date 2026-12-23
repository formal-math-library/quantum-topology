import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStraightening

/-!
# The ends of a slab band as graphs over the level

Near the bottom a slab band consists of smooth graphs over the level, one at each bottom end, and
all points of these graphs at small levels are points of the band.

## Main results

* `Canon.IsSlabBand.exists_endGraph`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- At the bottom the level rises from an end with positive speed. -/
lemma IsSlabBand.exists_levelInverse (h : IsSlabBand e γ W) {i : Fin a} {b : Fin 2} {j : Fin n}
    (hj : e (i, b) = .inl j) :
    ∃ a₀ > (0 : ℝ), ∃ (q : ℝ → E) (H σ : ℝ → ℝ), ContDiff ℝ ∞ q ∧ (∀ z, q z 2 = z) ∧
      Continuous H ∧ StrictMono H ∧ H 0 = 0 ∧ ContDiff ℝ ∞ σ ∧ (∀ z, H (σ z) = z) ∧
      ∀ s ∈ Icc (0 : ℝ) a₀,
        H s = γ (.inl i) (endTimeAt b s) 2 ∧ q (H s) = γ (.inl i) (endTimeAt b s) := by
  set f : ℝ → E := fun s => γ (.inl i) (endTimeAt b s) with hfdef
  have hf : ContDiffOn ℝ ∞ f (Icc 0 1) :=
    (h.smooth (.inl i)).comp (contDiff_endTimeAt b).contDiffOn fun s hs => endTimeAt_mem_Icc hs
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eqOn_Icc zero_lt_one hf
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have he0 : endTimeAt b 0 = ((b : ℕ) : ℝ) := by simp [endTimeAt]
  have hv : ContDiff ℝ ∞ fun s => g s 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hg
  have hv0 : g 0 2 = 0 := by
    rw [hgf h0, hfdef]
    simp [he0, h.end_height, hj, tangleBoundaryPoint_two]
  have hpos : 0 < deriv (fun s => g s 2) 0 := by
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have h1 : HasDerivWithinAt f (endDir b • derivWithin (γ (.inl i)) (Icc 0 1) ((b : ℕ) : ℝ))
        (Icc 0 1) 0 :=
      ((h.smooth (.inl i)).differentiableOn (by simp) _ hb).hasDerivWithinAt.scomp_of_eq 0
        (hasDerivAt_endTimeAt b 0).hasDerivWithinAt (fun s hs => endTimeAt_mem_Icc hs) he0.symm
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 := uniqueDiffOn_Icc_zero_one _ h0
    have h2 := ((hg.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)).congr
      (f₁ := f) (fun s hs => (hgf hs).symm) (hgf h0).symm
    have h3 : deriv g 0 = endDir b • derivWithin (γ (.inl i)) (Icc 0 1) ((b : ℕ) : ℝ) :=
      (h2.derivWithin hu).symm.trans (h1.derivWithin hu)
    have h4 : deriv (fun s => g s 2) 0 = deriv g 0 2 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
        (hg.differentiable (by simp) 0).hasDerivAt).deriv
    rw [h4, h3]
    simpa [hj, faceSign] using h.transverse i b
  have hc : ContinuousAt (deriv fun s => g s 2) 0 := (hv.continuous_deriv (by simp)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hc.eventually_const_lt hpos)
  obtain ⟨a₀, ha₀, har, ha1⟩ : ∃ a₀ > (0 : ℝ), a₀ < r ∧ a₀ ≤ 1 :=
    ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, (min_le_left _ _).trans_lt (by linarith),
      min_le_right _ _⟩
  obtain ⟨H, hH, hHd, hHs, hHv⟩ := exists_extension_deriv_pos isOpen_univ ha₀.le
    (subset_univ (Icc (0 : ℝ) a₀)) hv.contDiffOn fun s hs => hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2])
  set k := (StrictMono.orderIsoOfSurjective H (strictMono_of_deriv_pos hHd) hHs).toHomeomorph
  have hk : ContDiff ℝ ∞ k.symm := k.contDiff_symm_deriv (f' := deriv H) (fun x => (hHd x).ne')
    (fun x => (hH.differentiable (by simp) x).hasDerivAt) hH
  refine ⟨a₀, ha₀, fun z => !₂[g (k.symm z) 0, g (k.symm z) 1, z], H, k.symm, ?_,
    fun z => by simp, hH.continuous, strictMono_of_deriv_pos hHd,
    (hHv ⟨le_rfl, ha₀.le⟩).trans hv0, hk, k.apply_symm_apply, fun s hs => ?_⟩
  · refine (contDiff_piLp 2).2 fun j => ?_
    fin_cases j
    exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (hg.comp hk),
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (hg.comp hk), contDiff_id]
  · have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ha1⟩
    have hz : H s = g s 2 := hHv hs
    refine ⟨by rw [hz, hgf hs1], ?_⟩
    have hks : k.symm (H s) = s := k.symm_apply_apply s
    ext j
    fin_cases j
    exacts [by simp [hks, hgf hs1, hfdef], by simp [hks, hgf hs1, hfdef],
      by simp [hz, hgf hs1, hfdef]]

/-- **The ends as graphs.** Near the bottom a slab band consists of graphs over the level. -/
theorem IsSlabBand.exists_endGraph (h : IsSlabBand e γ W) :
    ∃ η > (0 : ℝ), ∃ q : Fin n → ℝ → E, (∀ j, ContDiff ℝ ∞ (q j)) ∧ (∀ j z, q j z 2 = z) ∧
      (∀ j, ∀ z ∈ Icc (0 : ℝ) η, ∃ t ∈ Icc (0 : ℝ) 1,
        γ (.inl (e.symm (.inl j)).1) t = q j z) ∧
      ∀ c, ∀ t ∈ slabTimes c, γ c t 2 ≤ η → ∃ j,
        c = .inl (e.symm (.inl j)).1 ∧ slabEndParam (e.symm (.inl j)).2 t < 1 / 2 ∧
          γ c t = q j (γ c t 2) := by
  have hgr : ∀ j, ∃ a₀ > (0 : ℝ), ∃ (q : ℝ → E) (H σ : ℝ → ℝ), ContDiff ℝ ∞ q ∧
      (∀ z, q z 2 = z) ∧ Continuous H ∧ StrictMono H ∧ H 0 = 0 ∧ ContDiff ℝ ∞ σ ∧
      (∀ z, H (σ z) = z) ∧ ∀ s ∈ Icc (0 : ℝ) a₀,
        H s = γ (.inl (e.symm (.inl j)).1) (endTimeAt (e.symm (.inl j)).2 s) 2 ∧
          q (H s) = γ (.inl (e.symm (.inl j)).1) (endTimeAt (e.symm (.inl j)).2 s) := fun j =>
    h.exists_levelInverse (j := j) (by simp)
  choose a₀ ha₀ q H _ hq hq2 hHc hHm hH0 _ _ hHq using hgr
  -- windows at the ends: short, and high at the top
  obtain ⟨μ, hμ0, hμ1, hμa, hμtop⟩ : ∃ μ > (0 : ℝ), μ < 1 / 2 ∧ (∀ j, μ ≤ a₀ j) ∧
      ∀ i (b : Fin 2), (e (i, b)).isRight = true → ∀ t ∈ Icc (0 : ℝ) 1, slabEndParam b t < μ →
        1 / 2 < γ (.inl i) t 2 := by
    have key : ∀ i (b : Fin 2), ∀ᶠ μ in 𝓝[>] (0 : ℝ), (e (i, b)).isRight = true →
        ∀ t ∈ Icc (0 : ℝ) 1, slabEndParam b t < μ → 1 / 2 < γ (.inl i) t 2 := by
      intro i b
      rcases hb : (e (i, b)).isRight with - | -
      · exact .of_forall fun _ h' => absurd h' (by simp)
      have hb1 : γ (.inl i) ((b : ℕ) : ℝ) 2 = 1 := by
        rw [h.end_height, tangleBoundaryPoint_two, hb, if_pos rfl]
      have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt
        |>.comp_continuousWithinAt ((h.smooth (.inl i)).continuousOn _ hbI)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1
        (hc.tendsto.eventually_const_lt (u := 1 / 2) (by simp [hb1]; norm_num))
      filter_upwards [Ioo_mem_nhdsGT hδ] with μ hμ _ t ht htμ
      refine hδ' ⟨?_, ht⟩
      rw [Metric.mem_ball, Real.dist_eq]
      refine lt_of_le_of_lt (le_of_eq ?_) (htμ.trans hμ.2)
      rw [← abs_of_nonneg (slabEndParam_mem_Icc ht).1, slabEndParam, abs_mul,
        show |endDir b| = 1 by fin_cases b <;> norm_num [endDir], one_mul]
    obtain ⟨μ, ⟨⟨hμ, hμ2⟩, hμ3⟩, hμ0⟩ := ((((eventually_all.2 fun i => eventually_all.2 (key i))
      ).and (eventually_all.2 fun j => show ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ ≤ a₀ j from
        nhdsWithin_le_nhds (eventually_le_nhds (ha₀ j)))).and
      (show ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ < 1 / 2 from
        nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num)))).and eventually_mem_nhdsWithin
      |>.exists
    exact ⟨μ, hμ0, hμ3, hμ2, hμ⟩
  obtain ⟨F, G, hF, hFG⟩ := SlabHomotopic.refl (p := (γ, W)) h
  obtain ⟨c₀, hc₀, hfar⟩ := hF.exists_faceDistance hμ0
  have hγ : ∀ c, ∀ t ∈ slabTimes c, F c (0, t) = γ c t := fun c t ht => (hFG c t ht).1.1
  obtain ⟨η, ⟨hηc, hηH⟩, hη0⟩ := ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), η < min c₀ (1 / 2) from
      nhdsWithin_le_nhds (eventually_lt_nhds (lt_min hc₀ (by norm_num)))).and
    (eventually_all.2 fun j => show ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ H j μ from
      nhdsWithin_le_nhds (eventually_le_nhds (hH0 j ▸ hHm j hμ0)))).and eventually_mem_nhdsWithin
    |>.exists
  refine ⟨η, hη0, q, hq, hq2, fun j z hz => ?_, fun c t ht hz => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hμ0.le (hHc j).continuousOn
      (show z ∈ Icc (H j 0) (H j μ) from ⟨(hH0 j).symm ▸ hz.1, hz.2.trans (hηH j)⟩)
    exact ⟨_, endTimeAt_mem_Icc ⟨hs.1, by linarith [hs.2]⟩,
      ((hHq j s ⟨hs.1, hs.2.trans (hμa j)⟩).2).symm⟩
  · have hη' := lt_min_iff.1 hηc
    rcases c with i | i
    swap
    · have := ((hfar 0 ⟨le_rfl, zero_le_one⟩).2 i t).1
      rw [hγ _ _ ht] at this
      linarith
    obtain ⟨b, hb⟩ : ∃ b, slabEndParam b t < μ := by
      by_contra hne
      push Not at hne
      have := ((hfar 0 ⟨le_rfl, zero_le_one⟩).1 i t ht hne).1
      rw [hγ _ _ ht] at this
      linarith
    rcases hp : e (i, b) with j | j
    · have hib : e.symm (.inl j) = (i, b) := by rw [← hp, e.symm_apply_apply]
      have hs : slabEndParam b t ∈ Icc (0 : ℝ) (a₀ j) :=
        ⟨(slabEndParam_mem_Icc ht).1, hb.le.trans (hμa j)⟩
      obtain ⟨h1, h2⟩ := hHq j _ hs
      simp only [hib, endTimeAt_slabEndParam] at h1 h2
      refine ⟨j, by rw [hib], by rw [hib]; linarith, ?_⟩
      rw [← h1]
      exact h2.symm
    · linarith [hμtop i b (by simp [hp]) t ht hb]

end Canon
