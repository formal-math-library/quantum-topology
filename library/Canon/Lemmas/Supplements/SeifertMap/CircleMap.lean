/-
Circle-valued maps of the complement of a knot with a given Seifert surface as regular fibre.
-/
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Collapse
import Canon.Lemmas.Supplements.SeifertMap.NormalFunction
import Canon.Lemmas.Knot.TubeCoordinates
import Canon.Manifold.Period

/-!
# Seifert maps of a given surface

A Seifert surface of a knot in a closed oriented 3-manifold is the fibre over `1` of a smooth map of
the complement of the knot to the unit circle, regular there and a collapse of the angle in a tube
of radius `2`.  Near the surface the map is the collapsed direction of a normal function, and it is
constant elsewhere.

## Main results

* `Supplements.SeifertMap.exists_circleMap`: the map for a tube that straightens a normal
  function.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Supplements.SeifertMap

open GaugeAnalysis (collapse)

/-- The direction of a nonzero complex number is smooth. -/
theorem contDiffAt_direction {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => z / ‖z‖) z := by
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  have h0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  simp only [div_eq_mul_inv]
  exact contDiffAt_id.mul (h.inv h0)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A closed solid torus in a tube is compact. -/
theorem isCompact_image_tube {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {S : Set ℂ}
    (hS : IsCompact S) : IsCompact (T 0 '' (univ ×ˢ S)) := by
  have h : T 0 '' (univ ×ˢ S) = T 0 '' (Icc 0 (2 * Real.pi) ×ˢ S) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨s, hs, h⟩ := (show Periodic (fun t => T 0 (t, w)) (2 * Real.pi) from
      fun t => T.periodic 0 t w).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(s, w), ⟨Ico_subset_Icc_self hs, hw⟩, h.symm⟩
  rw [h]
  exact (isCompact_Icc.prod hS).image (T.contMDiff 0).continuous

/-- **Seifert maps of a given surface**, for a tube that straightens a normal function. -/
theorem exists_circleMap [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1} {F : Set M}
    (hFc : IsCompact F) {u v : M → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (hF : ∀ x ∈ F, u x = 0 ∧ 0 ≤ v x ∧ (v x = 0 ↔ x ∈ K.carrier) ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) {N : Set M} (hN : IsOpen N) (hFN : F ⊆ N)
    (hNF : ∀ x ∈ N, u x = 0 → 0 ≤ v x → x ∈ F) (T : Knot.Tube K) (hTN : ∀ p, T 0 p ∈ N)
    (hT : ∀ t w, ∃ c : ℝ, 0 < c ∧ v (T 0 (t, w)) = c * w.re ∧ u (T 0 (t, w)) = c * w.im) :
    ∃ (δ : ℝ) (θ : M → ℂ), 0 < δ ∧ δ ≤ 1 ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ ∧
      (∀ y ∉ K.carrier, ‖θ y‖ = 1) ∧ (∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F) ∧
      (∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) ∧
      ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖) := by
  classical
  -- the normal function and its direction
  let L := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  set A : M → ℂ := fun x => L (v x, u x)
  have hAre : ∀ x, (A x).re = v x := fun x => rfl
  have hAim : ∀ x, (A x).im = u x := fun x => rfl
  have hAs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ A := L.contMDiff.comp (hv.prodMk_space hu)
  have hA0 : ∀ x ∈ N, A x = 0 → x ∈ F ∧ x ∈ K.carrier := fun x hx h => by
    have h1 : v x = 0 := by rw [← hAre, h, Complex.zero_re]
    have h2 := hNF x hx (by rw [← hAim, h, Complex.zero_im]) h1.ge
    exact ⟨h2, (hF x h2).2.2.1.1 h1⟩
  set a : M → ℂ := fun x => A x / ‖A x‖
  have han : ∀ x, A x ≠ 0 → ‖a x‖ = 1 := fun x hx => by
    simp [a, hx]
  have has : ∀ x, A x ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ a x := fun x hx =>
    (contDiffAt_direction hx).contMDiffAt.comp x hAs.contMDiffAt
  have ha1 : ∀ x ∈ N, A x ≠ 0 → (a x = 1 ↔ x ∈ F) := fun x hx h0 => by
    have hn : (‖A x‖ : ℂ) ≠ 0 := by simpa using h0
    rw [div_eq_one_iff_eq hn]
    refine ⟨fun h => hNF x hx ?_ ?_, fun h => ?_⟩
    · rw [← hAim, h, Complex.ofReal_im]
    · rw [← hAre, h, Complex.ofReal_re]
      exact norm_nonneg _
    · have h1 : A x = (v x : ℂ) := Complex.ext rfl (hF x h).1
      rw [h1, Complex.norm_of_nonneg (hF x h).2.1]
  -- an open set between the surface with the solid torus and the set where all this holds
  obtain ⟨N', hN', hQN', hN'N⟩ := normal_exists_closure_subset
    (hFc.union (isCompact_image_tube T (isCompact_closedBall 0 2))).isClosed hN
    (union_subset hFN (by rintro _ ⟨p, -, rfl⟩; exact hTN p))
  -- how far from `1` the direction stays on the boundary of this set
  have hFN' : F ⊆ N' := subset_union_left.trans hQN'
  have hB0 : ∀ x ∈ closure N' \ N', A x ≠ 0 := fun x hx h =>
    hx.2 (hFN' (hA0 x (hN'N hx.1) h).1)
  set B : Set ℝ := insert 0 ((fun x => (a x).re) '' (closure N' \ N'))
  have hBc : IsCompact B := (((isClosed_closure.isCompact).diff hN').image_of_continuousOn
    fun x hx => (Complex.continuous_re.continuousAt.comp
      (has x (hB0 x hx)).continuousAt).continuousWithinAt).insert 0
  have hB1 : ∀ r ∈ B, r < 1 := by
    rintro r (rfl | ⟨x, hx, rfl⟩)
    · exact zero_lt_one
    · have hn := han x (hB0 x hx)
      refine lt_of_le_of_ne ((Complex.re_le_norm _).trans hn.le) fun h => hx.2 (hFN' ?_)
      rw [← ha1 x (hN'N hx.1) (hB0 x hx)]
      refine Complex.ext h ?_
      have h2 := Complex.normSq_apply (a x)
      rw [Complex.normSq_eq_norm_sq, hn, show (a x).re = 1 from h] at h2
      rw [Complex.one_im]
      nlinarith [sq_nonneg (a x).im]
  obtain ⟨m, hmB, hmax⟩ := hBc.exists_isGreatest (insert_nonempty _ _)
  set δ : ℝ := (1 - m) / 2 with hδdef
  have hδ : 0 < δ := by linarith [hB1 m hmB]
  have hδ1 : δ ≤ 1 := by linarith [hmax (mem_insert (0 : ℝ) _)]
  have hout : ∀ x ∈ closure N' \ N', (a x).re < 1 - δ := fun x hx => by
    linarith [hmax (Or.inr ⟨x, hx, rfl⟩), hB1 m hmB]
  -- the map
  set θ : M → ℂ := fun x => if x ∈ N' then collapse δ (a x) else -1
  have hθN : ∀ x ∈ N', θ x = collapse δ (a x) := fun x hx => if_pos hx
  have hθloc : ∀ x ∉ N', θ =ᶠ[𝓝 x] fun _ => -1 := fun x hx => by
    by_cases hxc : x ∈ closure N'
    · filter_upwards [(Complex.continuous_re.continuousAt.comp
        (has x (hB0 x ⟨hxc, hx⟩)).continuousAt).eventually_lt continuousAt_const
          (hout x ⟨hxc, hx⟩)] with y hy
      by_cases hyN : y ∈ N'
      · rw [hθN y hyN, GaugeAnalysis.collapse_of_re_le hδ hy.le]
      · exact if_neg hyN
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      exact if_neg fun h => hy (subset_closure h)
  have hne : ∀ x ∈ N', x ∉ K.carrier → A x ≠ 0 := fun x hx hxK h =>
    hxK (hA0 x (hN'N (subset_closure hx)) h).2
  have hθ1 : ∀ x ∉ K.carrier, θ x = 1 ↔ x ∈ F := fun x hxK => by
    by_cases hx : x ∈ N'
    · rw [hθN x hx, GaugeAnalysis.collapse_eq_one_iff hδ hδ1 (han x (hne x hx hxK)),
        ha1 x (hN'N (subset_closure hx)) (hne x hx hxK)]
    · rw [show θ x = -1 from if_neg hx]
      exact ⟨fun h => absurd h (by norm_num), fun h => absurd (hFN' h) hx⟩
  have hθs : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x := fun x hxK => by
    by_cases hx : x ∈ N'
    · have h0 := hne x hx hxK
      refine ((GaugeAnalysis.contDiffAt_collapse hδ hδ1 (han x h0)).contMDiffAt.comp x
        (has x h0)).congr_of_eventuallyEq ?_
      filter_upwards [hN'.mem_nhds hx] with y hy
      exact hθN y hy
    · exact contMDiffAt_const.congr_of_eventuallyEq (hθloc x hx)
  refine ⟨δ, θ, hδ, hδ1, fun x hxK => (hθs x hxK).contMDiffWithinAt, fun x hxK => ?_, hθ1,
    fun x hxK hx1 h0 => ?_, fun t w hw hw2 => ?_⟩
  · by_cases hx : x ∈ N'
    · rw [hθN x hx, GaugeAnalysis.norm_collapse hδ hδ1 (han x (hne x hx hxK))]
    · rw [show θ x = -1 from if_neg hx, norm_neg, norm_one]
  · have hxF := (hθ1 x hxK).1 hx1
    obtain ⟨hux, -, -, hdu⟩ := hF x hxF
    have hA := hne x (hFN' hxF) hxK
    have hax : a x = 1 := (ha1 x (hFN hxF) hA).2 hxF
    refine hdu (ContinuousLinearMap.ext fun w => ?_)
    have h1 := ((has x hA).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (Complex.imCLM.hasMFDerivAt (x := θ x)).comp x
      ((hθs x hxK).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (HasFDerivAt.hasMFDerivAt
      (hax.symm ▸ GaugeAnalysis.hasFDerivAt_im_collapse hδ)).comp x h1
    have h4 := (Complex.imCLM.hasMFDerivAt (x := a x)).comp x h1
    have h5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ‖A y‖⁻¹) x :=
      (((contDiffAt_norm ℝ hA).inv (norm_ne_zero_iff.2 hA)).contMDiffAt.comp x
        hAs.contMDiffAt).mdifferentiableAt (by simp)
    have h6 := ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt.mul h5.hasMFDerivAt
    have e1 := hasMFDerivAt_unique h2 (h3.congr_of_eventuallyEq (by
      filter_upwards [hN'.mem_nhds (hFN' hxF)] with y hy
      exact congrArg Complex.im (hθN y hy)))
    have e2 := hasMFDerivAt_unique h4 (h6.congr_of_eventuallyEq (.of_forall fun y =>
      (Complex.div_ofReal_im _ _).trans (div_eq_mul_inv _ _)))
    have e3 : ∀ (z : ℂ) (r s : ℝ), z.im = u x * r + ‖A x‖⁻¹ * s →
        (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ x) * z).im = 0 → s = 0 := fun z r s hz h => by
      have hA' : ‖A x‖ ≠ 0 := norm_ne_zero_iff.2 hA
      rw [hx1, map_one, one_mul, hz, hux, zero_mul, zero_add] at h
      simpa [Real.pi_ne_zero, hA'] using h
    exact e3 _ _ _ (DFunLike.congr_fun (e1.trans e2) w) (DFunLike.congr_fun h0 fun _ => w)
  · have hmem : T 0 (t, w) ∈ N' :=
      hQN' (Or.inr ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw2⟩, rfl⟩)
    obtain ⟨c, hc, h1, h2⟩ := hT t w
    have h3 : A (T 0 (t, w)) = (c : ℂ) * w := Complex.ext (by simp [hAre, h1]) (by simp [hAim, h2])
    rw [hθN _ hmem]
    congr 1
    simp only [a, h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast hc.ne')

end Supplements.SeifertMap
