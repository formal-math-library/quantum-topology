import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Crossing
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Overtake
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.RemoveLeaf
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Zigzag

/-!
# The slide of a puncture

Where the knot rises into the clean near side of an outer leaf, the puncture is carried over the
maximum beyond it, the free leaf this cuts off is removed, and fingers make the leaf outer again.
Nothing changes at or below the saddle, so afterwards the knot descends inside.

## Main statements

* `Canon.BridgeSphere.IsLeaf.exists_summit_of_low_eq`: a leaf under a change above its saddle.
* `Canon.BridgeSphere.exists_slide`: the slide.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {A B M : Knot} {φ φ' : AmbientIsotopy} {σ m : E} {D : Set E}

/-- A change of the function above a level over the saddle keeps the leaf, with a summit of its
own, if it leaves at most one critical point on it. -/
theorem IsLeaf.exists_summit_of_low_eq {g g' : E → ℝ} (hl : IsLeaf g σ m D) (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') {c : ℝ} (hc : g σ < c) (hlow : ∀ x, g x ≤ c → g' x = g x)
    (hup : ∀ x, c < g x → c < g' x) (hsub : (sphereCritical g' ∩ D).Subsingleton) :
    ∃ m', IsLeaf g' σ m' D := by
  have hσ : g' σ = g σ := hlow σ hc.le
  have hset : ∀ x, g' σ < g' x ↔ g σ < g x := fun x => by
    rw [hσ]
    rcases le_or_gt (g x) c with h | h
    · rw [hlow x h]
    · exact iff_of_true (hc.trans (hup x h)) (hc.trans h)
  obtain ⟨z, hz, hzm⟩ := hl.isCompact_closure.exists_isMaxOn ⟨m, subset_closure hl.summit_mem⟩
    hg'.continuous.continuousOn
  have hzD : z ∈ D := by
    refine (hl.mem_closure_imp hg.continuous hz).2.resolve_right fun he => ?_
    have h1 : g' m ≤ g' z := hzm (subset_closure hl.summit_mem)
    have h2 : g' z = g' σ := by rw [hσ, hlow z (he.trans_le hc.le), he]
    linarith [(hset m).2 hl.lt_summit]
  have hzc : z ∈ sphereCritical g' := by
    obtain ⟨s, y, rfl⟩ : ∃ s y, sphereChart s y = z :=
      let ⟨s, hs⟩ := exists_sphereChart_den_pos z
      ⟨s, _, sphereChart_sphereChartInv s (hl.of_mem hzD).1 hs.ne'⟩
    refine (fderiv_comp_sphereChart_eq_zero_iff_mem (hg'.differentiable (by simp)) s y).1
      (IsLocalMax.fderiv_eq_zero ?_)
    filter_upwards [(contDiff_sphereChart s).continuous.continuousAt.eventually
      (hl.eventually_mem hg.continuous hzD)] with w hw
    exact hzm (subset_closure (hw (norm_sphereChart s w)))
  refine ⟨z, ?_, ?_, ?_, hl.mem_closure, by simpa only [hset] using hl.twin⟩
  · have he : g' =ᶠ[𝓝 σ] g := by
      filter_upwards [hg.continuous.continuousAt.eventually (gt_mem_nhds hc)] with x hx
      exact hlow x hx.le
    refine (mem_sphereCritical_iff (hg'.differentiable (by simp))).2 ?_
    rw [he.fderiv_eq]
    exact (mem_sphereCritical_iff (hg.differentiable (by simp))).1 hl.saddle
  · simp only [hset]
    refine hl.component.trans (connectedComponentIn_eq ?_)
    rw [← hl.component]; exact hzD
  · exact subset_antisymm (fun x hx => hsub hx ⟨hzc, hzD⟩)
      (singleton_subset_iff.2 ⟨hzc, hzD⟩)

/-- Two functions that agree where the first is at least its value at a regular point have one
derivative there. -/
lemma deriv_eq_of_eq_above {F G : ℝ → ℝ} {a b : ℝ} (hF : HasDerivAt F a 0) (hG : HasDerivAt G b 0)
    (ha : a ≠ 0) (h : ∀ s, F 0 ≤ F s → G s = F s) : b = a := by
  have hF' := hasDerivAt_iff_tendsto_slope.1 hF
  have hG' := hasDerivAt_iff_tendsto_slope.1 hG
  have key : ∀ S : Set ℝ, S ⊆ {0}ᶜ → (𝓝[S] (0 : ℝ)).NeBot → (∀ᶠ s in 𝓝[S] 0, F 0 ≤ F s) →
      b = a := fun S hS hne hev => by
    have hle : 𝓝[S] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ hS
    refine tendsto_nhds_unique_of_eventuallyEq (hG'.mono_left hle) (hF'.mono_left hle) ?_
    filter_upwards [hev] with s hs
    simp [slope_def_field, h s hs, h 0 le_rfl]
  rcases ha.lt_or_gt with ha' | ha'
  · refine key (Iio 0) (fun s hs => ne_of_lt (show s < 0 from hs)) inferInstance ?_
    filter_upwards [(hF'.mono_left (nhdsWithin_mono _ fun s hs => ne_of_lt (show s < 0 from hs))).eventually
      (gt_mem_nhds ha'), self_mem_nhdsWithin] with s hs hs0
    have : 0 < F s - F 0 := by
      rw [slope_def_field, sub_zero, div_lt_iff_of_neg hs0, zero_mul] at hs
      exact hs
    linarith
  · refine key (Ioi 0) (fun s hs => ne_of_gt (show 0 < s from hs)) inferInstance ?_
    filter_upwards [(hF'.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt (show 0 < s from hs))).eventually
      (lt_mem_nhds ha'), self_mem_nhdsWithin] with s hs hs0
    have : 0 < F s - F 0 := by
      rw [slope_def_field, sub_zero, lt_div_iff₀ hs0, zero_mul] at hs
      exact hs
    linarith

/-- At a critical point of the sphere, kept where the height is at least its own, the height keeps
the colour into which it rises. -/
lemma risesOutward_congr_of_eq_above (hne : φ.toFun 1 σ ≠ 0)
    (hσ : σ ∈ sphereCritical (radialHeight φ))
    (h : ∀ x, radialHeight φ σ ≤ radialHeight φ x → radialHeight φ' x = radialHeight φ x) :
    RisesOutward φ' σ ↔ RisesOutward φ σ := by
  have hline : ∀ ψ : AmbientIsotopy, HasDerivAt (fun s : ℝ => radialHeight ψ (σ + s • σ))
      (fderiv ℝ (radialHeight ψ) σ σ) 0 := fun ψ => by
    have h1 : HasDerivAt (fun s : ℝ => σ + s • σ) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const σ).const_add σ
    have h2 := ((contDiff_radialHeight ψ).differentiable (by simp) (σ + (0 : ℝ) • σ)).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) h1
    simpa [Function.comp_def] using h2
  have ha : fderiv ℝ (radialHeight φ) σ σ ≠ 0 := fun h0 => by
    refine fderiv_directedHeight_self_ne_zero (down := true) hne
      (by rwa [sphereCritical_directedHeight]) ?_
    rw [show fderiv ℝ (directedHeight true φ) σ = sign true • fderiv ℝ (radialHeight φ) σ from
      fderiv_const_mul ((contDiff_radialHeight φ).differentiable (by simp) σ) _]
    simp [h0]
  rw [RisesOutward, RisesOutward, deriv_eq_of_eq_above (hline φ) (hline φ') ha fun s hs =>
    h _ (by simpa using hs)]

/-- An outer leaf below with a clean inside and one puncture is given a descending puncture, with no
more critical points and maxima. -/
theorem exists_slide (hM : IsSphereSum A B M) (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight true φ) σ m D) (ho : IsOuter true φ σ D)
    (hcl : IsCleanInside true φ σ D) (hne : (range M.curve ∩ closure D).Nonempty)
    (hp : (range M.curve ∩ closure D).Subsingleton) :
    ∃ φ' σ' m' D', IsPosition M φ' ∧
      (sphereCritical (radialHeight φ')).ncard ≤ (sphereCritical (radialHeight φ)).ncard ∧
      maxima φ' M ≤ maxima φ M ∧ IsLeaf (directedHeight true φ') σ' m' D' ∧
      IsOuter true φ' σ' D' ∧ DescendsInside true M φ' σ' D' ∧
      (range M.curve ∩ closure D').Subsingleton := by
  obtain ⟨_, ⟨t, rfl⟩, htD⟩ := hne
  have ht : ∀ u, ‖M.curve u‖ = 1 → ⟪M.curve u, deriv M.curve u⟫ ≠ 0 := fun u hu =>
    hM.inner_deriv_ne_zero hu
  by_cases hbad : CrossesAlike M φ σ t
  · exact ⟨φ, σ, m, D, h, le_rfl, le_rfl, hl, ho,
      (descendsInside_iff_crossesAlike h hl ho ht hp htD).2 hbad, hp⟩
  obtain ⟨φ₁, σ₁, m₁, D₁, c, h₁, hcount₁, hmax₁, hcσ, hcσ₁, hlow₁, hup₁, hl₁, hfree, hsub₁, halike₁⟩ :=
    exists_overtake h ht hl ho hcl hp htD hbad
  obtain ⟨φ₂, h₂, hcount₂, hcrit₂, hmax₂, hlow₂, hup₂, hder₂⟩ :=
    exists_removeLeaf hM h₁ hl₁ hfree hcσ₁
  -- at or below the saddle nothing has changed
  have hlow : ∀ x, directedHeight true φ x ≤ c →
      directedHeight true φ₂ x = directedHeight true φ x := fun x hx => by
    rw [hlow₂ x (by rw [hlow₁ x hx]; exact hx), hlow₁ x hx]
  obtain ⟨m₂, hl₂⟩ := hl.exists_summit_of_low_eq (contDiff_directedHeight true φ)
    (contDiff_directedHeight true φ₂) hcσ hlow (fun x hx => hup₂ x (hup₁ x hx)) <|
    hsub₁.anti fun x hx => by
      rw [sphereCritical_directedHeight] at hx
      exact ⟨⟨(hcrit₂ hx.1).1, hx.2⟩, (hcrit₂ hx.1).2⟩
  have halike₂ : CrossesAlike M φ₂ σ t := by
    obtain ⟨r, hr, hrt⟩ := hder₂ t
    have he : radialHeight φ₂ =ᶠ[𝓝 σ] radialHeight φ₁ := by
      filter_upwards [(contDiff_directedHeight true φ).continuous.continuousAt.eventually
        (gt_mem_nhds hcσ)] with x hx
      have := (hlow x hx.le).trans (hlow₁ x hx.le).symm
      simpa [directedHeight, sign] using this
    rw [CrossesAlike, RisesOutward, he.fderiv_eq, hrt, mul_left_comm, mul_pos_iff_of_pos_left hr]
    exact halike₁
  obtain ⟨φ₃, h₃, hcrit₃, hmax₃, hl₃, ho₃, hk₃, hfix₃, -⟩ := exists_isOuter_down h₂ hl₂
  have hrh : ∀ x, radialHeight φ₂ σ ≤ radialHeight φ₂ x → radialHeight φ₃ x = radialHeight φ₂ x :=
    fun x hx => by rw [radialHeight, hfix₃ x hx]; rfl
  have hcσ₂ : σ ∈ sphereCritical (radialHeight φ₂) := by
    rw [← sphereCritical_directedHeight true]; exact hl₂.saddle
  have halike₃ : CrossesAlike M φ₃ σ t := by
    rw [CrossesAlike, risesOutward_congr_of_eq_above (h₂.ne_zero σ hl₂.norm_saddle) hcσ₂ hrh,
      show (fun u => radialHeight φ₃ (M.curve u)) = fun u => radialHeight φ₂ (M.curve u) from
        funext fun u => by rw [radialHeight, hk₃]; rfl]
    exact halike₂
  refine ⟨φ₃, σ, m₂, D, h₃, ?_, ?_, hl₃, ho₃,
    (descendsInside_iff_crossesAlike h₃ hl₃ ho₃ ht hp htD).2 halike₃, hp⟩
  · rw [hcrit₃]; omega
  · omega

end Canon.BridgeSphere
