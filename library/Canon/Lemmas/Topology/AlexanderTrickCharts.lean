/-
The Alexander trick in finitely many charts.
-/
import Canon.Lemmas.Topology.AlexanderTrick
import Mathlib.Analysis.Complex.Basic

/-!
# The Alexander trick in finitely many charts

Homeomorphisms of the unit disc which fix the centre and a neighbourhood of the circle, carried
into a Hausdorff space by finitely many disjoint charts, make up a homeomorphism which is isotopic
to the identity by an isotopy fixing the centres and the points outside of the charts.

## Main statement

* `Homeomorph.exists_isotopy_of_charts`
-/

open Set Metric Filter Topology

noncomputable section

namespace Homeomorph

/-- The shrinking family of a homeomorphism of the plane which fixes the origin and the outside
of the disc of radius `r`. -/
private theorem exists_shrinking {r : ℝ} (h : ℂ ≃ₜ ℂ)
    (hh : ∀ z, r ≤ ‖z‖ → h z = z) (h0 : h 0 = 0) :
    ∃ H : C(unitInterval × ℂ, ℂ), (∀ z, H (0, z) = z) ∧ (∀ z, H (1, z) = h z) ∧
      (∀ t, H (t, 0) = 0) ∧ (∀ t z, r ≤ ‖z‖ → H (t, z) = z) ∧
      ∀ (t : unitInterval) z,
        H (t, z) = if (t : ℝ) = 0 then z else (t : ℝ) • h ((t : ℝ)⁻¹ • z) := by
  set d : ℂ → ℂ := fun z => h z - z
  have hd : Continuous d := h.continuous.sub continuous_id
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hd.continuousOn
  have hb : ∀ z, ‖d z‖ ≤ max M 0 := fun z => by
    rcases le_or_gt ‖z‖ r with hz | hz
    · exact (hM z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
    · simp [d, hh z hz.le]
  have hc : Continuous fun p : ℝ × ℂ => p.2 + p.1 • d (p.1⁻¹ • p.2) := by
    refine continuous_snd.add (continuous_iff_continuousAt.2 fun p => ?_)
    rcases eq_or_ne p.1 0 with hp | hp
    · have e : p.1 • d (p.1⁻¹ • p.2) = 0 := by rw [hp, zero_smul]
      show Tendsto _ _ (𝓝 (p.1 • d (p.1⁻¹ • p.2)))
      rw [e]
      exact Tendsto.zero_smul_isBoundedUnder_le (continuous_fst.tendsto' _ _ hp)
        (isBoundedUnder_of ⟨max M 0, fun q => hb _⟩)
    · exact continuousAt_fst.smul
        (hd.continuousAt.comp ((continuousAt_fst.inv₀ hp).smul continuousAt_snd))
  refine ⟨⟨fun p => p.2 + (p.1 : ℝ) • d ((p.1 : ℝ)⁻¹ • p.2),
    hc.comp (f := fun p : unitInterval × ℂ => ((p.1 : ℝ), p.2)) (by fun_prop)⟩,
    fun z => by simp, fun z => by simp [d], fun t => by simp [d, h0], fun t z hz => ?_,
    fun t z => ?_⟩
  · change z + (t : ℝ) • d ((t : ℝ)⁻¹ • z) = z
    rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · rw [ht, zero_smul, add_zero]
    · have h1 : r ≤ ‖(t : ℝ)⁻¹ • z‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg t.2.1]
        exact hz.trans (le_mul_of_one_le_left (norm_nonneg _)
          ((one_le_inv₀ (t.2.1.lt_of_ne' ht)).2 t.2.2))
      rw [show d ((t : ℝ)⁻¹ • z) = 0 from sub_eq_zero.2 (hh _ h1), smul_zero, add_zero]
  · change z + (t : ℝ) • d ((t : ℝ)⁻¹ • z) = _
    split_ifs with ht
    · rw [ht, zero_smul, add_zero]
    · simp [d, smul_sub, ht]

/-- **The Alexander trick in finitely many charts.**  Plane homeomorphisms which fix the origin
and the outside of discs of radius less than one, carried into a Hausdorff space by disjoint
charts onto the unit disc, make up a homeomorphism isotopic to the identity rel the centres and
the outside of the charts. -/
theorem exists_isotopy_of_charts {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*}
    [Finite ι] (χ : ι → OpenPartialHomeomorph X ℂ)
    (hdisj : Pairwise fun i j => Disjoint (χ i).source (χ j).source)
    (htgt : ∀ i, (χ i).target = ball 0 1) (h : ι → ℂ ≃ₜ ℂ) {r : ι → ℝ} (hr : ∀ i, r i < 1)
    (hh : ∀ i z, r i ≤ ‖z‖ → h i z = z) (h0 : ∀ i, h i 0 = 0) :
    ∃ F : C(unitInterval × X, X), (∀ x, F (0, x) = x) ∧
      (∀ i, ∀ x ∈ (χ i).source, F (1, x) = (χ i).symm (h i (χ i x))) ∧
      (∀ i x, x ∈ (χ i).source → r i ≤ ‖χ i x‖ → ∀ t, F (t, x) = x) ∧
      (∀ x, (∀ i, x ∉ (χ i).source) → ∀ t, F (t, x) = x) ∧
      (∀ i t, F (t, (χ i).symm 0) = (χ i).symm 0) ∧
      ∀ t, IsHomeomorph fun x => F (t, x) := by
  classical
  have hsym : ∀ i z, r i ≤ ‖z‖ → (h i).symm z = z := fun i z hz =>
    (h i).symm_apply_eq.2 (hh i z hz).symm
  have h0' : ∀ i, (h i).symm 0 = 0 := fun i => (h i).symm_apply_eq.2 (h0 i).symm
  choose A hA0 hA1 hAc hAf hAe using fun i => exists_shrinking (h i) (hh i) (h0 i)
  choose B _ _ _ hBf hBe using fun i => exists_shrinking (h i).symm (hsym i) (h0' i)
  -- the family spread out by the charts
  let G : (ι → C(unitInterval × ℂ, ℂ)) → unitInterval × X → X := fun H p =>
    if hp : ∃ i, p.2 ∈ (χ i).source then (χ hp.choose).symm (H hp.choose (p.1, χ hp.choose p.2))
    else p.2
  have hG : ∀ H i t x, x ∈ (χ i).source → G H (t, x) = (χ i).symm (H i (t, χ i x)) := by
    intro H i t x hx
    have hp : ∃ j, (t, x).2 ∈ (χ j).source := ⟨i, hx⟩
    have e : hp.choose = i := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) hp.choose_spec hx
    simp only [G, dif_pos hp]
    rw [e]
  have hG' : ∀ H t x, (∀ i, x ∉ (χ i).source) → G H (t, x) = x := fun H t x hx =>
    dif_neg fun ⟨i, hi⟩ => hx i hi
  have hball : ∀ {H : unitInterval × ℂ → ℂ} {ρ : ℝ}, ρ < 1 → (∀ t z, ρ ≤ ‖z‖ → H (t, z) = z) →
      ∀ t, Function.Injective (fun z => H (t, z)) → ∀ z ∈ ball (0 : ℂ) 1,
        H (t, z) ∈ ball (0 : ℂ) 1 := by
    intro H ρ hρ hf t hinj z hz
    by_contra hcon
    rw [mem_ball_zero_iff, not_lt] at hcon
    have := hinj (hf t (H (t, z)) (hρ.le.trans hcon))
    rw [this, ← not_lt] at hcon
    exact hcon (mem_ball_zero_iff.1 hz)
  have hAB : ∀ i t z, A i (t, B i (t, z)) = z ∧ B i (t, A i (t, z)) = z := by
    intro i t z
    rw [hAe, hBe, hBe, hAe]
    split_ifs with ht
    · exact ⟨rfl, rfl⟩
    · simp [ht]
  have hAm : ∀ i t, ∀ z ∈ ball (0 : ℂ) 1, A i (t, z) ∈ ball (0 : ℂ) 1 := fun i t =>
    hball (hr i) (hAf i) t (Function.LeftInverse.injective (g := fun z => B i (t, z))
      fun z => (hAB i t z).2)
  have hBm : ∀ i t, ∀ z ∈ ball (0 : ℂ) 1, B i (t, z) ∈ ball (0 : ℂ) 1 := fun i t =>
    hball (hr i) (hBf i) t (Function.LeftInverse.injective (g := fun z => A i (t, z))
      fun z => (hAB i t z).1)
  have hcont : ∀ H : ι → C(unitInterval × ℂ, ℂ),
      (∀ i t z, r i ≤ ‖z‖ → H i (t, z) = z) →
      (∀ i t, ∀ z ∈ ball (0 : ℂ) 1, H i (t, z) ∈ ball (0 : ℂ) 1) → Continuous (G H) := by
    intro H hf hm
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    by_cases hx : ∃ i, x ∈ (χ i).source
    · obtain ⟨i, hx⟩ := hx
      have h1 : ContinuousAt (fun p : unitInterval × X => (χ i).symm (H i (p.1, χ i p.2)))
          (t, x) := by
        refine ((χ i).continuousAt_symm ?_).comp ((H i).continuous.continuousAt.comp
          (f := fun p : unitInterval × X => (p.1, χ i p.2))
          (continuousAt_fst.prodMk (((χ i).continuousAt hx).comp continuousAt_snd)))
        rw [htgt]
        exact hm i t _ (htgt i ▸ (χ i).map_source hx)
      refine h1.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds ((χ i).open_source.mem_nhds hx)] with p hp
      exact (hG H i p.1 p.2 hp).symm
    · push Not at hx
      set K := ⋃ i, (χ i).symm '' closedBall 0 (r i) with hK
      have hKc : IsCompact K := isCompact_iUnion fun i =>
        (isCompact_closedBall _ _).image_of_continuousOn ((χ i).continuousOn_symm.mono
          fun z hz => by
            rw [htgt]
            exact closedBall_subset_ball (hr i) hz)
      have hxK : x ∉ K := fun hxK => by
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hxK
        exact hx i ((χ i).map_target (htgt i ▸ closedBall_subset_ball (hr i) hz))
      refine ContinuousAt.congr continuousAt_snd ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        (hKc.isClosed.isOpen_compl.mem_nhds hxK)] with p hp
      by_cases h' : ∃ i, p.2 ∈ (χ i).source
      · obtain ⟨i, hi⟩ := h'
        rw [hG H i p.1 p.2 hi, hf i p.1 _ (le_of_not_gt fun hlt => hp (mem_iUnion.2
          ⟨i, _, mem_closedBall_zero_iff.2 hlt.le, (χ i).left_inv hi⟩)), (χ i).left_inv hi]
      · exact (hG' H p.1 p.2 fun i hi => h' ⟨i, hi⟩).symm
  have hinv : ∀ H H' : ι → C(unitInterval × ℂ, ℂ),
      (∀ i t, ∀ z ∈ ball (0 : ℂ) 1, H i (t, z) ∈ ball (0 : ℂ) 1) →
      (∀ i t z, H' i (t, H i (t, z)) = z) → ∀ t x, G H' (t, G H (t, x)) = x := by
    intro H H' hm hi t x
    by_cases hx : ∃ i, x ∈ (χ i).source
    · obtain ⟨i, hx⟩ := hx
      have ht : H i (t, χ i x) ∈ (χ i).target := htgt i ▸ hm i t _ (htgt i ▸ (χ i).map_source hx)
      rw [hG H i t x hx, hG H' i t _ ((χ i).map_target ht), (χ i).right_inv ht, hi,
        (χ i).left_inv hx]
    · push Not at hx
      rw [hG' H t x hx, hG' H' t x hx]
  refine ⟨⟨G A, hcont A hAf hAm⟩, fun x => ?_, fun i x hx => ?_, fun i x hx hn t => ?_,
    fun x hx t => hG' A t x hx, fun i t => ?_, fun t => ?_⟩
  · change G A (0, x) = x
    by_cases hx : ∃ i, x ∈ (χ i).source
    · obtain ⟨i, hx⟩ := hx
      rw [hG A i 0 x hx, hA0, (χ i).left_inv hx]
    · exact hG' A 0 x fun i hi => hx ⟨i, hi⟩
  · change G A (1, x) = _
    rw [hG A i 1 x hx, hA1]
  · change G A (t, x) = x
    rw [hG A i t x hx, hAf i t _ hn, (χ i).left_inv hx]
  · have h1 : (0 : ℂ) ∈ (χ i).target := by rw [htgt]; exact mem_ball_self one_pos
    change G A (t, _) = _
    rw [hG A i t _ ((χ i).map_target h1), (χ i).right_inv h1, hAc]
  · let e : X ≃ₜ X :=
      { toFun := fun x => G A (t, x)
        invFun := fun x => G B (t, x)
        left_inv := fun x => hinv A B hAm (fun i s z => (hAB i s z).2) t x
        right_inv := fun x => hinv B A hBm (fun i s z => (hAB i s z).1) t x
        continuous_toFun := (hcont A hAf hAm).comp (continuous_const.prodMk continuous_id)
        continuous_invFun := (hcont B hBf hBm).comp (continuous_const.prodMk continuous_id) }
    exact e.isHomeomorph

end Homeomorph

end
