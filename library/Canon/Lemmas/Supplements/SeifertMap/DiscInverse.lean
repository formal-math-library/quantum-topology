/-
Inverses, disc by disc, of functions of a solid torus to the plane.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Inverses along the discs of a solid torus

A smooth function of the solid torus to the plane that embeds each disc has a smooth inverse on each
disc, on discs of the same size for all of them.  Two functions of this kind are those that vanish
on the core, with invertible derivative in the directions of the discs, near the core, and those
that are the disc coordinate on the unit discs, near these discs.

## Main results

* `Supplements.exists_discInverse`: the inverse near the core.
* `Supplements.exists_unitDiscInverse`: the inverse near the unit discs.
-/

open Set Function Filter Metric
open scoped ContDiff Topology Real

noncomputable section

namespace Supplements

variable {G : ℝ × ℂ → ℂ}

/-- The derivative of a function with its first coordinate is invertible exactly if that of the
function is so along the discs. -/
theorem fderiv_mem_range_equiv_iff (hG : ContDiff ℝ ∞ G) {p : ℝ × ℂ} :
    fderiv ℝ (fun p => (p.1, G p)) p ∈
      range ((↑) : ((ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ)) → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) ↔
        ∀ w, fderiv ℝ G p (0, w) = 0 → w = 0 := by
  have hΦd : ∀ v, fderiv ℝ (fun p => (p.1, G p)) p v = (v.1, fderiv ℝ G p v) := fun v => by
    rw [(hasFDerivAt_fst.prodMk ((hG.differentiable (by simp)) p).hasFDerivAt).fderiv]
    rfl
  refine ⟨fun ⟨A, hA⟩ w hw => ?_, fun hd => ?_⟩
  · have h : A (0, w) = 0 := by
      rw [← A.coe_coe, hA, hΦd, hw]
      rfl
    exact congrArg Prod.snd ((map_eq_zero_iff A A.injective).1 h)
  · have hinj : Injective (fderiv ℝ (fun p => (p.1, G p)) p) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hΦd, Prod.mk_eq_zero] at hv
      obtain ⟨s, w⟩ := v
      obtain ⟨rfl : s = 0, hw⟩ := hv
      rw [hd w hw]
      rfl
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (fun p => (p.1, G p)) p).toLinearMap hinj
      ).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩

/-- If the derivative of a function along the disc is invertible at a point, then the function is
injective on the discs near this point. -/
theorem eventually_eq_of_apply_eq (hG : ContDiff ℝ ∞ G) {t₀ : ℝ} {w₀ : ℂ}
    (hd : ∀ w, fderiv ℝ G (t₀, w₀) (0, w) = 0 → w = 0) :
    ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 (t₀, w₀, w₀), G (q.1, q.2.1) = G (q.1, q.2.2) → q.2.1 = q.2.2 := by
  have hΦ : ContDiff ℝ ∞ fun p => (p.1, G p) := contDiff_fst.prodMk hG
  obtain ⟨A, hA⟩ := (fderiv_mem_range_equiv_iff hG).2 hd
  have hA' : HasFDerivAt (fun p => (p.1, G p)) (A : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (t₀, w₀) := by
    rw [hA]
    exact ((hΦ.differentiable (by simp)) _).hasFDerivAt
  set Γ := hΦ.contDiffAt.toOpenPartialHomeomorph _ hA' (by simp)
  have hΓ := Γ.open_source.mem_nhds (hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hA' (by simp))
  have h1 : Tendsto (fun q : ℝ × ℂ × ℂ => (q.1, q.2.1)) (𝓝 (t₀, w₀, w₀)) (𝓝 (t₀, w₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have h2 : Tendsto (fun q : ℝ × ℂ × ℂ => (q.1, q.2.2)) (𝓝 (t₀, w₀, w₀)) (𝓝 (t₀, w₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [h1 hΓ, h2 hΓ] with q hq1 hq2 h
  exact congrArg Prod.snd (Γ.injOn hq1 hq2 (Prod.ext rfl h))

/-- An open set contains balls of one radius greater than `ρ` about all points of a compact set if
it contains the closed balls of radius `ρ` about these points. -/
theorem exists_ball_subset_of_closedBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {C : Set ℝ} (hC : IsCompact C) {ρ : ℝ} (hρ : 0 ≤ ρ) {O : Set (ℝ × V)}
    (hO : IsOpen O) (h : C ×ˢ closedBall 0 ρ ⊆ O) : ∃ δ, ρ < δ ∧ C ×ˢ ball 0 δ ⊆ O := by
  obtain ⟨ε, hε, hεO⟩ := (hC.prod (isCompact_closedBall (0 : V) ρ)).exists_thickening_subset_open
    hO h
  refine ⟨ε + ρ, by linarith, fun ⟨t, w⟩ ⟨ht, hw⟩ => hεO ?_⟩
  rw [← thickening_closedBall hε hρ, mem_thickening_iff] at hw
  obtain ⟨w', hw', hww'⟩ := hw
  refine mem_thickening_iff.2 ⟨(t, w'), ⟨ht, hw'⟩, ?_⟩
  rw [Prod.dist_eq, dist_self]
  exact max_lt hε hww'

/-- A smooth function `G` on `ℝ × ℂ` with period `2π` that embeds the discs of radius `r`, onto sets
that contain the closed disc of radius `ρ`, has a smooth right inverse on larger discs, of the same
radius for all points of the core. -/
theorem exists_discInverse_of_injOn (hG : ContDiff ℝ ∞ G)
    (hper : ∀ t w, G (t + 2 * π, w) = G (t, w)) {r ρ : ℝ} (hρ : 0 ≤ ρ)
    (hinj : ∀ t, InjOn (fun w => G (t, w)) (ball 0 r))
    (hd : ∀ t, ∀ w ∈ ball (0 : ℂ) r, ∀ v, fderiv ℝ G (t, w) (0, v) = 0 → v = 0)
    (himg : ∀ t, closedBall 0 ρ ⊆ (fun w => G (t, w)) '' ball 0 r) :
    ∃ (δ : ℝ) (H : ℝ × ℂ → ℂ), ρ < δ ∧ ContDiffOn ℝ ∞ H (univ ×ˢ ball 0 δ) ∧
      ∀ t, ∀ z ∈ ball (0 : ℂ) δ, H (t, z) ∈ ball 0 r ∧ G (t, H (t, z)) = z := by
  set Φ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, G p) with hΦ
  set N : Set (ℝ × ℂ) := univ ×ˢ ball 0 r
  have hNi : InjOn Φ N := by
    rintro ⟨t, w⟩ ⟨-, hw⟩ ⟨t', w'⟩ ⟨-, hw'⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    exact Prod.ext rfl (hinj t hw hw' (congrArg Prod.snd h))
  obtain ⟨hO, hI⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv (isOpen_univ.prod isOpen_ball)
    (contDiff_fst.prodMk hG).contDiffOn hNi fun p hp => by
      obtain ⟨A, hA⟩ := (fderiv_mem_range_equiv_iff hG).2 (hd p.1 p.2 hp.2)
      rw [← hA]
      exact A.bijective
  obtain ⟨δ, hδ, h3⟩ := exists_ball_subset_of_closedBall (isCompact_Icc (a := 0) (b := 2 * π)) hρ hO
    fun ⟨t, z⟩ ⟨_, hz⟩ => by
      obtain ⟨w, hw, h⟩ := himg t hz
      exact ⟨(t, w), ⟨mem_univ _, hw⟩, Prod.ext rfl h⟩
  have hmem : ∀ t, ∀ z ∈ ball (0 : ℂ) δ, (t, z) ∈ Φ '' N := by
    intro t z hz
    obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    obtain ⟨⟨s, w⟩, hw, h⟩ := @h3 (t', z) ⟨Ico_subset_Icc_self ht', hz⟩
    obtain rfl : s = t' := congrArg Prod.fst h
    exact ⟨(s + m * (2 * π), w), ⟨mem_univ _, hw.2⟩,
      Prod.ext rfl ((ThinTube.apply_add_int_mul hper s m w).trans (congrArg Prod.snd h))⟩
  refine ⟨δ, fun p => (invFunOn Φ N p).2, hδ,
    contDiff_snd.comp_contDiffOn (hI.mono fun p hp => hmem p.1 p.2 hp.2), fun t z hz => ?_⟩
  have h4 := invFunOn_mem (hmem t z hz)
  have h5 := invFunOn_eq (hmem t z hz)
  have h6 : (invFunOn Φ N (t, z)).1 = t := congrArg Prod.fst h5
  have h7 : G ((invFunOn Φ N (t, z)).1, (invFunOn Φ N (t, z)).2) = z := congrArg Prod.snd h5
  exact ⟨h4.2, by rwa [h6] at h7⟩

/-- A smooth function on `ℝ × ℂ` with period `2π` that is injective on the closed discs of radius
`ρ`, with invertible derivatives, is so on larger discs, of one radius for all points of the core.
-/
theorem exists_injOn_ball (hG : ContDiff ℝ ∞ G) (hper : ∀ t w, G (t + 2 * π, w) = G (t, w)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hinj : ∀ t, InjOn (fun w => G (t, w)) (closedBall 0 ρ))
    (hd : ∀ t, ∀ w ∈ closedBall (0 : ℂ) ρ, ∀ v, fderiv ℝ G (t, w) (0, v) = 0 → v = 0) :
    ∃ r, ρ < r ∧ (∀ t, InjOn (fun w => G (t, w)) (ball 0 r)) ∧
      ∀ t, ∀ w ∈ ball (0 : ℂ) r, ∀ v, fderiv ℝ G (t, w) (0, v) = 0 → v = 0 := by
  have hC : IsCompact (Icc 0 (2 * π)) := isCompact_Icc
  obtain ⟨r₁, hr₁, h1⟩ := exists_ball_subset_of_closedBall (V := ℂ × ℂ) hC hρ isOpen_interior
    (O := interior {q | G (q.1, q.2.1) = G (q.1, q.2.2) → q.2.1 = q.2.2})
    (fun ⟨t, w, w'⟩ ⟨_, hw⟩ => mem_interior_iff_mem_nhds.2 <| by
      rw [← Prod.mk_zero_zero, ← closedBall_prod_same] at hw
      by_cases h : w = w'
      · subst h
        exact eventually_eq_of_apply_eq hG (hd t w hw.1)
      · have hc : Continuous fun q : ℝ × ℂ × ℂ => (G (q.1, q.2.1), G (q.1, q.2.2)) :=
          (hG.continuous.comp (by fun_prop)).prodMk (hG.continuous.comp (by fun_prop))
        filter_upwards [(isClosed_diagonal.isOpen_compl.preimage hc).mem_nhds
          fun h' => h (hinj t hw.1 hw.2 h')] with q hq hq'
        exact absurd hq' hq)
  obtain ⟨r₂, hr₂, h2⟩ := exists_ball_subset_of_closedBall (V := ℂ) hC hρ
    (ContinuousLinearEquiv.isOpen.preimage ((contDiff_fst.prodMk hG).continuous_fderiv (by simp)))
    (O := fderiv ℝ (fun p => (p.1, G p)) ⁻¹'
      range ((↑) : ((ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ)) → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)))
    fun ⟨t, w⟩ ⟨_, hw⟩ => (fderiv_mem_range_equiv_iff hG).2 (hd t w hw)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t w hw w' hw' h => ?_, fun t w hw => ?_⟩
  · obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    simp only [ThinTube.apply_add_int_mul hper] at h
    refine interior_subset (@h1 (t', w, w') ⟨Ico_subset_Icc_self ht', ?_⟩) h
    rw [← Prod.mk_zero_zero, ← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left _ _) hw, ball_subset_ball (min_le_left _ _) hw'⟩
  · obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    rw [ThinTube.fderiv_add_int_mul hper]
    exact (fderiv_mem_range_equiv_iff hG).1
      (@h2 (t', w) ⟨Ico_subset_Icc_self ht', ball_subset_ball (min_le_right _ _) hw⟩)

/-- A smooth function `G` on `ℝ × ℂ` with period `2π`, zero on the core and with invertible
derivatives along the discs there, is injective on a small disc over each point of the core, and has
there a smooth right inverse, with the same radius for all points. -/
theorem exists_discInverse (hG : ContDiff ℝ ∞ G) (hper : ∀ t w, G (t + 2 * π, w) = G (t, w))
    (h0 : ∀ t, G (t, 0) = 0) (hd : ∀ t w, fderiv ℝ G (t, 0) (0, w) = 0 → w = 0) :
    ∃ (r δ : ℝ) (H : ℝ × ℂ → ℂ), 0 < r ∧ 0 < δ ∧ (∀ t, InjOn (fun w => G (t, w)) (ball 0 r)) ∧
      ContDiffOn ℝ ∞ H (univ ×ˢ ball 0 δ) ∧
      ∀ t, ∀ z ∈ ball (0 : ℂ) δ, H (t, z) ∈ ball 0 r ∧ G (t, H (t, z)) = z := by
  obtain ⟨r, hr, hinj, hd'⟩ := exists_injOn_ball hG hper le_rfl
    (fun t => by simp) fun t w hw => by
      obtain rfl : w = 0 := by simpa using hw
      exact hd t
  obtain ⟨δ, H, hδ, h⟩ := exists_discInverse_of_injOn hG hper le_rfl hinj hd' fun t => by
    rw [closedBall_zero, singleton_subset_iff]
    exact ⟨0, mem_ball_self hr, h0 t⟩
  exact ⟨r, δ, H, hr, hδ, hinj, h⟩

/-- A smooth function `G` on `ℝ × ℂ` with period `2π` that is the disc coordinate on the unit discs
is injective on some larger discs, and has there a smooth right inverse on discs of radius greater
than `1`. -/
theorem exists_unitDiscInverse (hG : ContDiff ℝ ∞ G) (hper : ∀ t w, G (t + 2 * π, w) = G (t, w))
    (h1 : ∀ t w, ‖w‖ ≤ 1 → G (t, w) = w) {R : ℝ} (hR : 1 < R) :
    ∃ (r δ : ℝ) (H : ℝ × ℂ → ℂ), r ≤ R ∧ 1 < r ∧ 1 < δ ∧
      (∀ t, InjOn (fun w => G (t, w)) (ball 0 r)) ∧ ContDiffOn ℝ ∞ H (univ ×ˢ ball 0 δ) ∧
      ∀ t, ∀ z ∈ ball (0 : ℂ) δ, H (t, z) ∈ ball 0 r ∧ G (t, H (t, z)) = z := by
  have hd : ∀ t, ∀ w ∈ closedBall (0 : ℂ) 1, fderiv ℝ G (t, w) = ContinuousLinearMap.snd ℝ ℝ ℂ := by
    intro t w hw
    have hc : IsClosed {p | fderiv ℝ G p = ContinuousLinearMap.snd ℝ ℝ ℂ} :=
      isClosed_eq (hG.continuous_fderiv (by simp)) continuous_const
    refine closure_minimal (s := univ ×ˢ ball 0 1) (fun p hp => ?_) hc ?_
    · have h : G =ᶠ[𝓝 p] Prod.snd := by
        filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds hp] with q hq
        exact h1 q.1 q.2 (mem_ball_zero_iff.1 hq.2).le
      exact h.fderiv_eq.trans fderiv_snd
    · rw [closure_prod_eq, closure_univ, closure_ball _ one_ne_zero]
      exact ⟨mem_univ _, hw⟩
  obtain ⟨r, hr, hinj, hd'⟩ := exists_injOn_ball hG hper zero_le_one
    (fun t w hw w' hw' h => by
      rw [← h1 t w (mem_closedBall_zero_iff.1 hw), ← h1 t w' (mem_closedBall_zero_iff.1 hw')]
      exact h) fun t w hw v hv => by rwa [hd t w hw] at hv
  have hsub : ball (0 : ℂ) (min r R) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hinj' := fun t => (hinj t).mono hsub
  obtain ⟨δ, H, hδ, h⟩ := exists_discInverse_of_injOn hG hper zero_le_one hinj'
    (fun t w hw => hd' t w (hsub hw)) fun t w hw => by
      rw [mem_closedBall_zero_iff] at hw
      exact ⟨w, mem_ball_zero_iff.2 (hw.trans_lt (lt_min hr hR)), h1 t w hw⟩
  exact ⟨_, δ, H, min_le_right _ _, lt_min hr hR, hδ, hinj', h⟩

end Supplements
