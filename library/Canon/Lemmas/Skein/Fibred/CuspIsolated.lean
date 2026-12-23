/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.ShadowEvents
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Skein.Fibred.ChartFacts

/-!
# A cusp event is isolated

At a cusp event of the shadows of a smooth family of band germs in a fibred manifold, the shadow
of the cusp is the shadow of one parameter point only.  By compactness this persists nearby:
over a small closed disc about the cusp, at all times near the time of the event, the cores
have points only in a given window of parameters about the cusp.

## Main results

* `Skein.Fibred.IsCuspEvent.exists_isolated`: the cusp is isolated.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **The cusp is isolated.**  At a cusp event of the shadows of a smooth family of
band germs, at an inner time `c`, for every window `|s - s₀| < ρ` of parameters of the `i`-th
core there are `ε > 0` and `δ > 0` such that the closed disc of radius `ε` about the cusp lies
in the image of the base chart, and at all times within `δ` of `c` the only points of the cores
over this disc are points of the window. -/
theorem IsCuspEvent.exists_isolated [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (_hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {i : Fin n} {s₀ : ℝ} (hev : IsCuspEvent o p e (fun u i s => G u i (s, 0)) c i s₀) :
    ∀ ρ > 0, ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      Metric.closedBall (e (p (G c i (s₀, 0)))) ε ⊆ e.target ∧ ∀ u, |u - c| < δ → ∀ j s,
      p (G u j (s, 0)) ∈ e.symm '' Metric.closedBall (e (p (G c i (s₀, 0)))) ε →
      j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ := by
  intro ρ hρ
  have hsrc : p (G c i (s₀, 0)) ∈ e.source := hev.mem_source
  -- the times near `c` are times of the family
  obtain ⟨r, hr0, hrc, hrc'⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ c ∧ r ≤ 1 - c :=
    ⟨min c (1 - c), lt_min hc.1 (sub_pos.2 hc.2), min_le_left _ _, min_le_right _ _⟩
  have hIcc : ∀ u ∈ Set.Icc (c - r) (c + r), u ∈ Set.Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  -- the cores as a map of the component, the time and the parameter
  have hg : Continuous fun x : Fin n × ℝ × ℝ => G x.2.1 x.1 (x.2.2, 0) := by
    refine continuous_prod_of_discrete_left.2 fun j => ?_
    exact (hG.1 j).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  -- a compact set of components, times and parameters, and its part outside the window
  have hKc : IsCompact ((Set.univ : Set (Fin n)) ×ˢ
      (Set.Icc (c - r) (c + r) ×ˢ Set.Icc (s₀ - 1 / 2) (s₀ + 1 / 2))) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hclosed : IsClosed {x : Fin n × ℝ × ℝ | ¬ (x.1 = i ∧ |x.2.2 - s₀| < ρ)} := by
    have hcont : Continuous fun x : Fin n × ℝ × ℝ => |x.2.2 - s₀| := by fun_prop
    have hopen : IsOpen {x : Fin n × ℝ × ℝ | x.1 = i ∧ |x.2.2 - s₀| < ρ} :=
      ((isOpen_discrete {i}).preimage continuous_fst).inter (isOpen_lt hcont continuous_const)
    exact hopen.isClosed_compl
  have hBc := hKc.inter_right hclosed
  have hfB : ContinuousOn (fun x : Fin n × ℝ × ℝ => p (G x.2.1 x.1 (x.2.2, 0)))
      ((Set.univ : Set (Fin n)) ×ˢ
        (Set.Icc (c - r) (c + r) ×ˢ Set.Icc (s₀ - 1 / 2) (s₀ + 1 / 2)) ∩
        {x | ¬ (x.1 = i ∧ |x.2.2 - s₀| < ρ)}) := by
    refine (IsFibred.continuousOn hp.1).comp hg.continuousOn fun x hx => ?_
    exact (hG.2 _ (hIcc _ hx.1.2.1)).2.2.2.2 x.1 x.2.2
  -- at the time `c` the shadow of the cusp is not the shadow of a point outside the window
  have hBcc := hBc.inter_right (isClosed_eq (continuous_fst.comp continuous_snd)
    (continuous_const : Continuous fun _ : Fin n × ℝ × ℝ => c))
  have hnot : p (G c i (s₀, 0)) ∉ (fun x : Fin n × ℝ × ℝ => p (G x.2.1 x.1 (x.2.2, 0))) ''
      ((Set.univ : Set (Fin n)) ×ˢ
        (Set.Icc (c - r) (c + r) ×ˢ Set.Icc (s₀ - 1 / 2) (s₀ + 1 / 2)) ∩
        {x | ¬ (x.1 = i ∧ |x.2.2 - s₀| < ρ)} ∩ {x | x.2.1 = c}) := by
    rintro ⟨⟨j, u, s⟩, ⟨⟨⟨-, -, hs⟩, hbad⟩, hu⟩, hx⟩
    obtain rfl : u = c := hu
    obtain ⟨rfl, k, hk⟩ := hev.eq_of_proj_eq j s hx
    refine hbad ⟨rfl, ?_⟩
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hs.1, hs.2]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    show |s - s₀| < ρ
    rw [hk, hk0, Int.cast_zero, add_zero, sub_self, abs_zero]
    exact hρ
  obtain ⟨V', V, hV'o, hVo, hsub, hyV, hdisj⟩ :=
    (hBcc.image_of_continuousOn (hfB.mono Set.inter_subset_left)).separation_of_notMem hnot
  -- a closed disc about the cusp whose preimage lies in `V`
  have hnhds : e.symm ⁻¹' V ∩ e.target ∈ 𝓝 (e (p (G c i (s₀, 0)))) := by
    refine Filter.inter_mem
      (ContinuousAt.preimage_mem_nhds (e.continuousAt_symm (e.map_source hsrc)) ?_)
      (e.open_target.mem_nhds (e.map_source hsrc))
    rw [e.left_inv hsrc]
    exact hVo.mem_nhds hyV
  obtain ⟨ε, hε, hεsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  -- the points outside the window whose shadow is not in `V'` have times away from `c`
  have hB'c : IsCompact ((Set.univ : Set (Fin n)) ×ˢ
      (Set.Icc (c - r) (c + r) ×ˢ Set.Icc (s₀ - 1 / 2) (s₀ + 1 / 2)) ∩
      {x | ¬ (x.1 = i ∧ |x.2.2 - s₀| < ρ)} ∩
      (fun x : Fin n × ℝ × ℝ => p (G x.2.1 x.1 (x.2.2, 0))) ⁻¹' V'ᶜ) :=
    hBc.of_isClosed_subset (hfB.preimage_isClosed_of_isClosed hBc.isClosed hV'o.isClosed_compl)
      Set.inter_subset_left
  have hPc := (hB'c.image (continuous_fst.comp continuous_snd :
    Continuous fun x : Fin n × ℝ × ℝ => x.2.1)).isClosed
  have hcP : c ∈ ((fun x : Fin n × ℝ × ℝ => x.2.1) ''
      ((Set.univ : Set (Fin n)) ×ˢ
        (Set.Icc (c - r) (c + r) ×ˢ Set.Icc (s₀ - 1 / 2) (s₀ + 1 / 2)) ∩
        {x | ¬ (x.1 = i ∧ |x.2.2 - s₀| < ρ)} ∩
        (fun x : Fin n × ℝ × ℝ => p (G x.2.1 x.1 (x.2.2, 0))) ⁻¹' V'ᶜ))ᶜ := by
    rintro ⟨x, ⟨hxB, hxV⟩, hxc⟩
    exact hxV (hsub ⟨x, ⟨hxB, hxc⟩, rfl⟩)
  obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := Metric.isOpen_iff.1 hPc.isOpen_compl c hcP
  refine ⟨ε, min δ₁ r, hε, lt_min hδ₁ hr0, fun z hz => (hεsub hz).2, fun u hu j s hmem => ?_⟩
  have hu1 : |u - c| < δ₁ := hu.trans_le (min_le_left _ _)
  have hu2 : |u - c| < r := hu.trans_le (min_le_right _ _)
  have huI : u ∈ Set.Icc (c - r) (c + r) := by
    have h1 := abs_lt.1 hu2
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  -- move the parameter into the interval of length one about `s₀`
  have hper : G u j (s + ((-⌊s - s₀ + 1 / 2⌋ : ℤ) : ℝ), 0) = G u j (s, 0) :=
    IsCoreSystem.apply_add_intCast (hG.2 u (hIcc u huI)).isCoreSystem j s _
  have hfl := Int.floor_le (s - s₀ + 1 / 2)
  have hfl' := Int.lt_floor_add_one (s - s₀ + 1 / 2)
  have hsI : s + ((-⌊s - s₀ + 1 / 2⌋ : ℤ) : ℝ) ∈ Set.Icc (s₀ - 1 / 2) (s₀ + 1 / 2) := by
    rw [Int.cast_neg]
    exact ⟨by linarith, by linarith⟩
  by_contra hcon
  have hbad : ¬ (j = i ∧ |s + ((-⌊s - s₀ + 1 / 2⌋ : ℤ) : ℝ) - s₀| < ρ) := fun h =>
    hcon ⟨h.1, _, h.2⟩
  -- the point is outside the window, so its shadow lies in `V'`; but it lies in `V`
  have hV' : p (G u j (s + ((-⌊s - s₀ + 1 / 2⌋ : ℤ) : ℝ), 0)) ∈ V' := by
    by_contra hnV
    exact hδ₁sub (Metric.mem_ball.2 (by rw [Real.dist_eq]; exact hu1))
      ⟨(j, u, s + ((-⌊s - s₀ + 1 / 2⌋ : ℤ) : ℝ)), ⟨⟨⟨Set.mem_univ _, huI, hsI⟩, hbad⟩, hnV⟩, rfl⟩
  obtain ⟨z, hz, hze⟩ := hmem
  have hV : p (G u j (s, 0)) ∈ V := by
    rw [← hze]
    exact (hεsub hz).1
  rw [hper] at hV'
  exact Set.disjoint_left.1 hdisj hV' hV

end Skein.Fibred
