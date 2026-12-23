import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Twist
import Canon.Published5.StringNet.Collars
import Mathlib.Analysis.Complex.Convex

/-!
# The side of a boundary circle on which a surface lies

## Main results

* `Published5.StringNet.exists_height_neg`: an embedding of the cylinder that fixes a circle does
  not exchange its sides.
-/

open Set Topology Filter
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

namespace Published5.StringNet

/-- An embedding of the cylinder that fixes the circle at the height zero does not exchange its
sides. -/
theorem exists_height_neg {φ : Cylinder → Cylinder}
    (hφ : IsSurfaceEmbedding orientation orientation φ) (h0 : ∀ x, φ (x, 0) = (x, 0)) :
    ∃ y : Cylinder, y.2 < 0 ∧ (φ y).2 < 0 := by
  obtain ⟨e, he, hx⟩ := orientation.exists_chart (0, 0)
  have he' : ∀ p ∈ e.source, proj (e p) = p := he
  have hs' : ∀ w ∈ e.target, e.symm w = proj w := fun w hw => by
    rw [← he' _ (e.map_target hw), e.right_inv hw]
  obtain ⟨u, hu, A, hA, hs⟩ := hφ.positive e he e he (0, 0) hx (by rwa [h0])
  set z := e (0, 0) with hz
  have hz0 : z.im = 0 := congrArg Prod.snd (he' _ hx)
  -- near `z` the embedding is read in the chart as one of the affine maps in `A`
  have hN : ∀ᶠ w in 𝓝 z, (w ∈ e.target ∧ proj w ∈ u) ∧ φ (proj w) ∈ e.source := by
    refine ((e.open_target.eventually_mem (e.map_source hx)).and ?_).and ?_
    · exact continuous_proj.continuousAt.eventually_mem (by rwa [he' _ hx])
    · exact (hφ.continuous.comp continuous_proj).continuousAt.eventually_mem
        (e.open_source.mem_nhds (by rwa [Function.comp_apply, he' _ hx, h0]))
  obtain ⟨δ, hδ, hN⟩ := Metric.eventually_nhds_iff_ball.1 hN
  -- a point of the circle where only affine maps apply that fix the circle
  have hfin : (⋃ a ∈ (A.filter fun a => a.linear 1 ≠ 1 : Finset _),
      {t : ℝ | a (z + t) = z + t}).Finite := by
    refine (A.filter _).finite_toSet.biUnion fun a ha =>
      Set.Subsingleton.finite fun t ht t' ht' => ?_
    by_contra hne
    refine (Finset.mem_filter.1 ha).2 ?_
    have h1 : a.linear ((t - t' : ℝ) • (1 : ℂ)) = (t - t' : ℝ) • (1 : ℂ) := by
      have h2 := a.linearMap_vsub (z + t) (z + t')
      rw [ht, ht'] at h2
      simpa using h2
    rw [map_smul] at h1
    exact smul_right_injective ℂ (sub_ne_zero.2 hne) h1
  obtain ⟨t, ⟨ht0, htδ⟩, ht⟩ := (Ioo_infinite hδ).exists_notMem_finite hfin
  set w₀ : ℂ := z + t with hw₀
  have hball : w₀ ∈ Metric.ball z δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact htδ
  have hfix : φ (proj w₀) = proj w₀ := by
    have h : proj w₀ = ((w₀.re : AddCircle (1 : ℝ)), (0 : ℝ)) :=
      Prod.ext rfl (show (z + t).im = 0 by simp [hz0])
    rw [h, h0]
  have hF : e (φ (proj w₀)) = w₀ := by
    rw [hfix, ← hs' _ (hN _ hball).1.1, e.right_inv (hN _ hball).1.1]
  have hev : ∀ᶠ w in 𝓝 w₀, w ∈ Metric.ball z δ ∧ ∀ a ∈ A, e (φ (proj w)) = a w → a w₀ = w₀ := by
    refine (Metric.isOpen_ball.eventually_mem hball).and ((Filter.eventually_all_finset A).2
      fun a _ => ?_)
    by_cases h : a w₀ = w₀
    · exact .of_forall fun _ _ => h
    · have hc : ContinuousAt (fun w => e (φ (proj w)) - a w) w₀ :=
        (ContinuousAt.comp (f := fun w => φ (proj w)) (e.continuousAt (hN _ hball).2)
          (hφ.continuous.comp continuous_proj).continuousAt).sub
            a.continuous_of_finiteDimensional.continuousAt
      exact (hc.eventually_ne (by rw [hF]; exact sub_ne_zero.2 (Ne.symm h))).mono fun w hw h =>
        (hw (sub_eq_zero.2 h)).elim
  have hlim : Tendsto (fun s : ℝ => w₀ - s * Complex.I) (𝓝[>] 0) (𝓝 w₀) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun s : ℝ => w₀ - s * Complex.I := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨s, ⟨hb, hs₁⟩, hs₀⟩ := ((hlim.eventually hev).and self_mem_nhdsWithin).exists
  obtain ⟨a, ha, haw⟩ := hs _ (hN _ hb).1.2
  rw [← hs' _ (hN _ hb).1.1, e.right_inv (hN _ hb).1.1, hs' _ (hN _ hb).1.1] at haw
  have ha₀ := hs₁ a ha haw
  have ha₁ : a.linear 1 = 1 := by
    by_contra h
    exact ht (mem_biUnion (Finset.mem_filter.2 ⟨ha, h⟩) ha₀)
  have hdet : 0 < (a.linear Complex.I).im := by
    have := hA a ha
    rw [det_eq_cross, ha₁] at this
    simpa [cross] using this
  have hw : (w₀ - s * Complex.I).im = -s := by simp [hw₀, hz0]
  refine ⟨proj (w₀ - s * Complex.I), hw.trans_lt (neg_neg_of_pos hs₀), ?_⟩
  rw [← he' _ (hN _ hb).2]
  change (e (φ (proj (w₀ - s * Complex.I)))).im < 0
  have h2 : a (w₀ - s * Complex.I) = w₀ - s • a.linear Complex.I := by
    have h2 := a.linearMap_vsub w₀ (w₀ - s * Complex.I)
    rw [ha₀] at h2
    have h3 : w₀ -ᵥ (w₀ - s * Complex.I) = s • Complex.I := by simp
    rw [h3, map_smul] at h2
    rw [h2]
    simp
  change e (φ (proj (w₀ - s * Complex.I))) = _ at haw
  rw [haw, h2]
  have : (w₀ - s • a.linear Complex.I).im = -(s * (a.linear Complex.I).im) := by simp [hw₀, hz0]
  rw [this]
  exact neg_neg_of_pos (mul_pos hs₀ hdet)

/-- The lower half of the cylinder is connected. -/
theorem isPreconnected_lower : IsPreconnected {x : Cylinder | x.2 < 0} := by
  have h := ((convex_halfSpace_im_lt 0).isPreconnected).image proj continuous_proj.continuousOn
  convert h
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective x.1
    exact ⟨⟨r, x.2⟩, hx, Prod.ext hr rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz

end Published5.StringNet
