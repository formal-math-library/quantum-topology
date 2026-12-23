/-
The time of the plug of a Heegaard diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Core
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Frame

/-!
# The time of the plug

The time of a Heegaard plug has no local extrema: its critical points are saddles. So its values in
the plug are those of the flow box that the plug replaces.

## Main results

* `SeibergWitten.HeegaardPlug.Plug.not_isLocalExtr`: the time has no local extrema.
* `SeibergWitten.HeegaardPlug.Plug.time_mem_Icc`: the times outside the image of the sphere.
* `SeibergWitten.HeegaardPlug.Plug.time_mem_Icc_of_mem_core`: the times in the plug.
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
  {β : OpenPartialHomeomorph (ℂ × ℝ) X}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a function vanishes at a local extremum. -/
theorem mfderiv_eq_zero_of_isLocalExtr {f : M → ℝ} {x : M} (h : IsLocalExtr f x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x = 0 := by
  by_cases hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x
  · refine hf.mfderiv.trans ?_
    have h0 : fderivWithin ℝ (writtenInExtChartAt (𝓡 3) 𝓘(ℝ, ℝ) x f) (range (𝓡 3))
        (extChartAt (𝓡 3) x x) = 0 := by
      rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
      refine IsLocalExtr.fderiv_eq_zero ?_
      have h2 := (continuousAt_extChartAt_symm (I := 𝓡 3) x).tendsto
      rw [extChartAt_to_inv] at h2
      refine h.imp (fun h => ?_) fun h => ?_ <;> filter_upwards [h2.eventually h] with z hz <;>
        simpa [writtenInExtChartAt, chartAt_self_eq] using hz
    exact h0
  · exact mfderiv_zero_of_not_mdifferentiableAt hf

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A saddle is no local extremum. -/
theorem not_isLocalExtr_saddle {f : OpenPartialHomeomorph (ℂ × ℝ) M} (h0 : 0 ∈ f.source)
    {t : M → ℝ} {k σ : ℝ} (hσ : σ ≠ 0)
    (ht : ∀ p ∈ f.source, t (f p) = k + σ * (‖p.1‖ ^ 2 - p.2 ^ 2)) : ¬IsLocalExtr t (f 0) := by
  intro h
  have h1 : Tendsto (fun s : ℝ => ((s : ℂ), (0 : ℝ))) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => ((s : ℂ), (0 : ℝ)) := by fun_prop
    exact h1.tendsto' 0 _ (by simp)
  have h2 : Tendsto (fun s : ℝ => ((0 : ℂ), s)) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => ((0 : ℂ), s) := by fun_prop
    exact h1.tendsto' 0 _ (by simp)
  have h3 := (f.continuousAt h0).tendsto
  have hs := f.open_source.mem_nhds h0
  have h4 : ∀ᶠ s : ℝ in 𝓝 0, s = 0 := by
    rcases h with h | h <;>
    · filter_upwards [(h3.comp h1).eventually h, (h3.comp h2).eventually h, h1 hs, h2 hs]
        with s hs1 hs2 hs3 hs4
      simp only [Function.comp_apply] at hs1 hs2
      rw [ht _ h0, ht _ hs3] at hs1
      rw [ht _ h0, ht _ hs4] at hs2
      simp only [norm_real, Real.norm_eq_abs, sq_abs, norm_zero, Prod.fst_zero, Prod.snd_zero]
        at hs1 hs2
      have h5 : σ * s ^ 2 = 0 := by linarith
      simpa [hσ] using h5
  obtain ⟨s, hs⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  exact hs.2 hs.1

namespace Plug

variable (P : Plug o ι a b c μ β)

/-- Let `f` be a function without local maxima outside the image of the rest of the sphere. It is at
most `m` there if this holds in a neighbourhood. -/
theorem le_of_not_isLocalMax [T2Space M] [CompactSpace M] [CompactSpace X] {f : M → ℝ}
    (hf : Continuous f) (hm : ∀ x ∉ P.outer.target, ¬IsLocalMax f x) {m : ℝ}
    (h : ∀ m' > m, ∃ V ⊆ β.source, IsOpen V ∧ cylinder (1 / 2) (1 / 2) (5 / 2) ⊆ V ∧
      ∀ p ∈ V \ cylinder (1 / 2) (1 / 2) (5 / 2), f (P.outer (β p)) ≤ m') :
    ∀ x ∉ P.outer.target, f x ≤ m := by
  by_contra! hc
  obtain ⟨x₁, hx₁, h₁⟩ := hc
  obtain ⟨x₀, hx₀, h₀⟩ := P.outer.open_target.isClosed_compl.isCompact.exists_isMaxOn ⟨x₁, hx₁⟩
    hf.continuousOn
  obtain ⟨V, hVβ, hV, hcV, hVf⟩ := h (f x₀) (h₁.trans_le (h₀ hx₁))
  refine hm x₀ hx₀ ?_
  have h2 : IsOpen (β '' V) := β.isOpen_image_of_subset_source hV hVβ
  have h3 : (β '' V)ᶜ ⊆ P.outer.source := by
    rw [P.outer_source]
    exact compl_subset_compl.2 (image_mono hcV)
  have h4 : IsCompact (P.outer '' (β '' V)ᶜ) :=
    h2.isClosed_compl.isCompact.image_of_continuousOn (P.outer.continuousOn.mono h3)
  have h5 : (P.outer '' (β '' V)ᶜ)ᶜ ∈ 𝓝 x₀ := h4.isClosed.isOpen_compl.mem_nhds
    fun h => hx₀ (image_subset_iff.2 (fun x hx => P.outer.map_source (h3 hx)) h)
  filter_upwards [h5] with y hy
  by_cases hyt : y ∈ P.outer.target
  · have h6 : P.outer.symm y ∈ β '' V := by
      by_contra h6
      exact hy ⟨_, h6, P.outer.right_inv hyt⟩
    obtain ⟨p, hp, hpy⟩ := h6
    rw [← P.outer.right_inv hyt, ← hpy]
    refine hVf p ⟨hp, fun h => ?_⟩
    have h7 := P.outer.map_target hyt
    rw [P.outer_source, ← hpy] at h7
    exact h7 (mem_image_of_mem β h)
  · exact h₀ hyt

/-- The time has no local extrema in the plug. -/
theorem not_isLocalExtr {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e)
    {x : M} (hx : x ∈ core β P.outer) : ¬IsLocalExtr P.time x := by
  by_cases hl : ∃ i, x = P.lower i 0
  · obtain ⟨i, rfl⟩ := hl
    exact not_isLocalExtr_saddle (P.lower_source i) (k := 1) (σ := 1) one_ne_zero fun p hp => by
      rw [P.time_lower i p hp]
      ring
  by_cases hu : ∃ i, x = P.upper i 0
  · obtain ⟨i, rfl⟩ := hu
    exact not_isLocalExtr_saddle (P.upper_source i) (k := 2) (σ := -1) (by norm_num) fun p hp => by
      rw [P.time_upper i p hp]
      ring
  intro h
  have h1 := P.pos x hx (not_exists.1 hl) (not_exists.1 hu) _ (he.orientation x)
  rw [mfderiv_eq_zero_of_isLocalExtr h] at h1
  refine h1.ne (Eq.symm (Finset.sum_eq_zero fun k _ => ?_))
  exact zero_mul _

/-- The plug contains what is not in the image of the sphere. -/
theorem compl_target_subset : P.outer.targetᶜ ⊆ core β P.outer := by
  refine compl_subset_compl.2 (image_subset_iff.2 fun x hx => P.outer.map_source ?_)
  rw [P.outer_source]
  refine fun h => hx (image_mono ?_ h)
  exact prod_mono (closedBall_subset_closedBall (by norm_num)) (Icc_subset_Icc (by norm_num)
    (by norm_num))

/-- The times outside the image of the rest of the sphere. -/
theorem time_mem_Icc [T2Space M] [CompactSpace M] [CompactSpace X]
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e)
    (hβ : cylinder 1 0 3 ⊆ β.source) {x : M} (hx : x ∉ P.outer.target) :
    P.time x ∈ Icc (1 / 2) (5 / 2) := by
  have hsub {s t : ℝ} (hs : s < 1 / 2) (ht : 5 / 2 < t) :
      cylinder (1 / 2) (1 / 2) (5 / 2) ⊆ ball 0 1 ×ˢ Ioo s t :=
    prod_mono (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo hs ht)
  have hsub' {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 3) :
      (ball (0 : ℂ) 1 ×ˢ Ioo s t : Set (ℂ × ℝ)) ⊆ cylinder 1 0 3 :=
    prod_mono ball_subset_closedBall (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs ht))
  constructor
  · have h1 := P.le_of_not_isLocalMax (f := fun x => -P.time x) (m := -(1 / 2))
      P.contMDiff_time.continuous.neg (fun x hx h => P.not_isLocalExtr he
        (P.compl_target_subset hx) (Or.inl (by simpa using! h.neg))) (fun m hm => ?_) x hx
    · linarith
    · refine ⟨ball 0 1 ×ˢ Ioo (max 0 (-m)) 3, (hsub' (le_max_left _ _) le_rfl).trans hβ,
        isOpen_ball.prod isOpen_Ioo, hsub (max_lt (by norm_num) (by linarith)) (by norm_num),
        fun p hp => ?_⟩
      rw [P.time_outer p ⟨hsub' (le_max_left _ _) le_rfl hp.1, hp.2⟩]
      linarith [(le_max_right 0 (-m)).trans_lt hp.1.2.1]
  · refine P.le_of_not_isLocalMax P.contMDiff_time.continuous (fun x hx h => P.not_isLocalExtr he
      (P.compl_target_subset hx) (Or.inr h)) (fun m hm => ?_) x hx
    refine ⟨ball 0 1 ×ˢ Ioo 0 (min 3 m), (hsub' le_rfl (min_le_left _ _)).trans hβ,
      isOpen_ball.prod isOpen_Ioo, hsub (by norm_num) (lt_min (by norm_num) hm), fun p hp => ?_⟩
    rw [P.time_outer p ⟨hsub' le_rfl (min_le_left _ _) hp.1, hp.2⟩]
    exact (hp.1.2.2.trans_le (min_le_right _ _)).le

/-- Points of the sphere outside the box lie outside the plug. -/
theorem apply_notMem_core {x : X} (hx : x ∉ β '' cylinder 1 0 3) : P.outer x ∉ core β P.outer :=
  fun h => h ⟨x, hx, rfl⟩

/-- The points outside the interior of the plug. -/
theorem exists_of_notMem_interior_core [T2Space M] [CompactSpace X]
    (hβ : cylinder 1 0 3 ⊆ β.source) {x : M} (hx : x ∉ interior (core β P.outer)) :
    ∃ x' ∈ P.outer.source, x' ∉ β '' (ball 0 1 ×ˢ Ioo 0 3) ∧ P.outer x' = x := by
  have hsub : (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 3 : Set (ℂ × ℝ)) ⊆ cylinder 1 0 3 :=
    prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have h2 : IsOpen (β '' (ball 0 1 ×ˢ Ioo 0 3)) :=
    β.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) (hsub.trans hβ)
  have h3 : (β '' (ball 0 1 ×ˢ Ioo 0 3))ᶜ ⊆ P.outer.source := by
    rw [P.outer_source]
    exact compl_subset_compl.2 (image_mono (prod_mono (closedBall_subset_ball (by norm_num))
      (Icc_subset_Ioo (by norm_num) (by norm_num))))
  have h4 : IsCompact (P.outer '' (β '' (ball 0 1 ×ˢ Ioo 0 3))ᶜ) :=
    h2.isClosed_compl.isCompact.image_of_continuousOn (P.outer.continuousOn.mono h3)
  by_contra hc
  refine hx (mem_interior.2 ⟨_, compl_subset_compl.2 (image_mono
    (compl_subset_compl.2 (image_mono hsub))), h4.isClosed.isOpen_compl, ?_⟩)
  rintro ⟨x', hx', rfl⟩
  exact hc ⟨x', h3 hx', hx', rfl⟩

/-- The times in the plug. -/
theorem time_mem_Icc_of_mem_core [T2Space M] [CompactSpace M] [CompactSpace X]
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e)
    (hβ : cylinder 1 0 3 ⊆ β.source) {x : M} (hx : x ∈ core β P.outer) : P.time x ∈ Icc 0 3 := by
  by_cases hxt : x ∈ P.outer.target
  · rw [← P.outer.right_inv hxt] at hx ⊢
    obtain ⟨p, hp, hpx⟩ := P.exists_of_mem_core (P.outer.map_target hxt) hx
    rw [← hpx, P.time_outer p hp]
    exact hp.1.2
  · exact Icc_subset_Icc (by norm_num) (by norm_num) (P.time_mem_Icc he hβ hxt)

end Plug

end SeibergWitten.HeegaardPlug
