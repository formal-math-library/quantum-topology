/-
An embedded closed disc in the strip of a band is conformally the unit disc.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.FloerAnalysis.HS.Proofs.OrientedTriangle
import Canon.Lemmas.FloerAnalysis.SURG.BandLift
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity

/-!
# Closed discs in the strip of a band

The strip of a positive band, with the complex structure pulled back along the band, is a connected
surface.  So a closed disc embedded in it is the image of the unit disc under a map that is
holomorphic in the band, and its two halves keep their places.

## Main results

* `RefinedNotions.OpenBookClass.exists_fillingDisc`: the disc and its inverse.
-/

open Set Metric Complex Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.NICE (arc circlePoint norm_circlePoint exists_circlePoint_eq)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

/-- The points of the right half of the circle. -/
theorem re_nonneg_of_mem_arc {z : ℂ} (hz : z ∈ arc (-(π / 2)) (π / 2)) : ‖z‖ = 1 ∧ 0 ≤ z.re := by
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨norm_circlePoint t, ?_⟩
  rw [circlePoint, exp_ofReal_mul_I_re]
  exact Real.cos_nonneg_of_mem_Icc ht

/-- The points of the left half of the circle. -/
theorem re_nonpos_of_mem_arc {z : ℂ} (hz : z ∈ arc (π / 2) (3 * π / 2)) : ‖z‖ = 1 ∧ z.re ≤ 0 := by
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨norm_circlePoint t, ?_⟩
  rw [circlePoint, exp_ofReal_mul_I_re]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])

/-- **A closed disc in the strip of a band is filled by one disc** `w` that is holomorphic in the
band, with an inverse `T` that makes discs in the interior holomorphic functions. -/
theorem exists_fillingDisc (hG : IsBand G)
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1)))
    {e : ℂ → ℝ × ℝ} (he : ContinuousOn e (closedBall 0 1)) (hinj : InjOn e (closedBall 0 1))
    (hs : MapsTo e (closedBall 0 1) bandStrip) {L : ℂ →L[ℝ] ℝ × ℝ} (hL : HasFDerivAt e L 0)
    (hdet : 0 < (L 1).1 * (L I).2 - (L 1).2 * (L I).1) :
    ∃ (w : ℂ → ℝ × ℝ) (T : ℝ × ℝ → ℂ), ContinuousOn w (closedBall 0 1) ∧
      BijOn w (closedBall 0 1) (e '' closedBall 0 1) ∧ BijOn w (ball 0 1) (e '' ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => G (w z)) z) ∧
      w (-I) = e (-I) ∧ w I = e I ∧
      (∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → ∃ z' ∈ sphere (0 : ℂ) 1, 0 ≤ z'.re ∧ e z' = w z) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → ∃ z' ∈ sphere (0 : ℂ) 1, z'.re ≤ 0 ∧ e z' = w z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, T (w z) = z) ∧ ContinuousOn T (e '' closedBall 0 1) ∧
      ∀ (f : ℂ → ℝ × ℝ) (z : ℂ), ContinuousAt f z → f z ∈ e '' ball 0 1 →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => G (f z)) z →
          DifferentiableAt ℂ (fun z => T (f z)) z := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  -- the strip with the structure pulled back along the band
  set P : bandStrip → S := fun q => G q with hP
  have hloc : IsLocalHomeomorph P := hG.isLocalHomeomorph_strip
  let _ : ChartedSpace ℂ bandStrip := hloc.pullbackChartedSpace
  have : IsManifold 𝓘(ℂ) ω bandStrip := hloc.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have : RiemannSurface bandStrip := {}
  have : PreconnectedSpace bandStrip :=
    Subtype.preconnectedSpace convex_bandStrip.isPreconnected
  have hdiff : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω P :=
    hloc.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℂ) ω
  set emb : ℝ × ℝ → bandStrip := fun q =>
    if hq : q ∈ bandStrip then ⟨q, hq⟩ else ⟨(0, 0), by simp [mem_bandStrip]⟩ with hemb
  have hval : ∀ q ∈ bandStrip, (emb q : ℝ × ℝ) = q := fun q hq => by simp [hemb, hq]
  have hembv : ∀ q : bandStrip, emb q = q := fun q => Subtype.ext (hval q q.2)
  have hembc : ContinuousOn emb bandStrip :=
    IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.congr hval)
  -- the disc in the strip
  have he' : ContinuousOn (emb ∘ e) (closedBall 0 1) := hembc.comp he hs
  have hinj' : InjOn (emb ∘ e) (closedBall 0 1) := fun z hz z' hz' h => hinj hz hz' (by
    rw [← hval _ (hs hz), ← hval _ (hs hz')]
    exact congrArg Subtype.val h)
  obtain ⟨ho, hne⟩ := isOpen_image_ball_and_ne_univ he' hinj'
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hPe : ∀ z ∈ closedBall (0 : ℂ) 1, P (emb (e z)) = G (e z) := fun z hz =>
    congrArg G (hval _ (hs hz))
  have hchart : ∀ y q : bandStrip, chartAt ℂ y q = chartAt ℂ (P y) (P q) := fun y q => by
    show chartAt ℂ (P y) (Classical.choose (hloc y) q) = _
    rw [← congrFun (Classical.choose_spec (hloc y)).2 q]
  have hd : HasFDerivAt (chartAt ℂ ((emb ∘ e) 0) ∘ emb ∘ e) ((bandDeriv G (e 0)).comp L) 0 := by
    refine ((hG.hasFDerivAt_bandDeriv (e 0)).comp 0 hL).congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
    simp only [Function.comp_apply]
    rw [hchart, hPe z hz, hPe 0 h0]
  have harea : 0 < signedArea ((bandDeriv G (e 0)).comp L 1) ((bandDeriv G (e 0)).comp L I) := by
    have hD (x : ℝ × ℝ) : bandDeriv G (e 0) x =
        x.1 * bandDeriv G (e 0) (1, 0) + x.2 * bandDeriv G (e 0) (0, 1) := by
      conv_lhs => rw [show x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, map_smul, real_smul, real_smul]
    refine (mul_pos hdet (hpos _ (mem_bandStrip.1 (hs h0)))).trans_eq ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hD (L 1), hD (L I)]
    simp only [signedArea, add_re, add_im, re_ofReal_mul, im_ofReal_mul]
    ring
  have hπ := Real.pi_pos
  obtain ⟨Φ, Ψ, hR, v0, v1, -, s0, s1, s2⟩ := exists_isTriangleRegion_of_positive he' hinj' ho hne
    (a := 0) (by simp) hd harea (θ₁ := π / 2) (θ₂ := π) (by linarith) (by linarith) (by linarith)
    (A := (emb ∘ e) '' arc (-(π / 2)) (π / 2)) (B := (emb ∘ e) '' arc (π / 2) (3 * π / 2))
    inter_subset_right inter_subset_right
  have hsub : ∀ {s t : ℝ}, arc s t ⊆ closedBall (0 : ℂ) 1 := fun {s t} z hz => by
    obtain ⟨u, -, rfl⟩ := hz
    exact mem_closedBall_zero_iff.2 (norm_circlePoint u).le
  have hv : ∀ {z z' : ℂ}, z' ∈ closedBall (0 : ℂ) 1 → (emb ∘ e) z' = Ψ z → e z' = Ψ z :=
    fun hz' h => by rw [← h, Function.comp_apply, hval _ (hs hz')]
  have hr : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → ∃ z' ∈ sphere (0 : ℂ) 1, 0 ≤ z'.re ∧ e z' = Ψ z :=
    fun z hz h => by
      obtain ⟨z', hz', h'⟩ := s0 z (mem_sphere_zero_iff_norm.1 hz) h
      have := re_nonneg_of_mem_arc hz'
      exact ⟨z', mem_sphere_zero_iff_norm.2 this.1, this.2, hv (hsub hz') h'⟩
  have hl : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → ∃ z' ∈ sphere (0 : ℂ) 1, z'.re ≤ 0 ∧ e z' = Ψ z :=
    fun z hz h => by
      obtain ⟨z', hz', h'⟩ : Ψ z ∈ (emb ∘ e) '' arc (π / 2) (3 * π / 2) := by
        rcases le_total 0 z.im with h0 | h0
        · exact image_mono (image_mono (Icc_subset_Icc_right (by linarith)))
            (s1 z (mem_sphere_zero_iff_norm.1 hz) h h0)
        · exact image_mono (image_mono (Icc_subset_Icc_left (by linarith)))
            (s2 z (mem_sphere_zero_iff_norm.1 hz) h h0)
      have := re_nonpos_of_mem_arc hz'
      exact ⟨z', mem_sphere_zero_iff_norm.2 this.1, this.2, hv (hsub hz') h'⟩
  have hK : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ z' ∈ closedBall (0 : ℂ) 1, (emb ∘ e) z' = Ψ z :=
    fun z hz => hR.inv_mapsTo hz
  have hi : InjOn (fun z => (Ψ z : ℝ × ℝ)) (closedBall 0 1) := fun z hz z' hz' h => by
    rw [← hR.right_inv z hz, ← hR.right_inv z' hz', Subtype.ext h]
  have hΨ : ∀ z ∈ closedBall (0 : ℂ) 1, (Ψ (Φ (emb (e z))) : ℝ × ℝ) = e z := fun z hz =>
    (congrArg Subtype.val (hR.left_inv (emb (e z)) ⟨z, hz, rfl⟩)).trans (hval _ (hs hz))
  refine ⟨fun z => Ψ z, fun q => Φ (emb q), continuous_subtype_val.comp_continuousOn
    hR.inv_continuousOn, ⟨fun z hz => ?_, hi, ?_⟩, ⟨fun z hz => ?_, hi.mono ball_subset_closedBall,
      ?_⟩, fun z hz => ?_, ?_, ?_, hr, hl, fun z hz => ?_, ?_, fun f z hf hz hd => ?_⟩
  · obtain ⟨z', hz', h⟩ := hK z hz
    exact ⟨z', hz', hv hz' h⟩
  · rintro _ ⟨z', hz', rfl⟩
    exact ⟨Φ (emb (e z')), hR.mapsTo ⟨z', hz', rfl⟩, hΨ z' hz'⟩
  · obtain ⟨z', hz', h⟩ := hK z (ball_subset_closedBall hz)
    refine ⟨z', mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz').lt_of_ne fun h1 => ?_),
      hv hz' h⟩
    obtain ⟨s, hs, rfl⟩ := exists_circlePoint_eq (-(π / 2)) h1
    have hm := hR.inv_mapsTo (ball_subset_closedBall hz)
    refine (mem_ball_zero_iff.1 hz).ne ?_
    rw [← hR.right_inv z (ball_subset_closedBall hz)]
    rcases le_total s (π / 2) with hs' | hs'
    · exact (hR.side_right _ hm ⟨_, ⟨s, ⟨hs.1, hs'⟩, rfl⟩, h⟩).1
    · exact (hR.side_left _ hm ⟨_, ⟨s, ⟨hs', by linarith [hs.2]⟩, rfl⟩, h⟩).1
  · rintro _ ⟨z', hz', rfl⟩
    have hz'' := ball_subset_closedBall hz'
    have hm : Φ (emb (e z')) ∈ closedBall (0 : ℂ) 1 := hR.mapsTo ⟨z', hz'', rfl⟩
    refine ⟨_, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hm).lt_of_ne fun h1 => ?_),
      hΨ z' hz''⟩
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ sphere (0 : ℂ) 1, e x = e z' := by
      rcases le_total 0 (Φ (emb (e z'))).re with h | h
      · obtain ⟨x, hx, -, hxe⟩ := hr _ (mem_sphere_zero_iff_norm.2 h1) h
        exact ⟨x, hx, hxe.trans (hΨ z' hz'')⟩
      · obtain ⟨x, hx, -, hxe⟩ := hl _ (mem_sphere_zero_iff_norm.2 h1) h
        exact ⟨x, hx, hxe.trans (hΨ z' hz'')⟩
    rw [hinj (sphere_subset_closedBall hx) hz'' hxe] at hx
    exact (mem_ball.1 hz').ne hx
  · exact ((hdiff (Ψ z)).mdifferentiableAt (by simp)).comp z (hR.inv_mdifferentiable z hz)
  · exact (hv (by simp) v0.symm).symm
  · refine (hv (by simp) (v1.trans (congrArg (emb ∘ e) ?_)).symm).symm
    rw [circlePoint]
    push_cast
    exact exp_pi_div_two_mul_I
  · show Φ (emb (Ψ z)) = z
    rw [hembv, hR.right_inv z hz]
  · exact hR.continuousOn.comp (hembc.mono (image_subset_iff.2 hs))
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩)
  · obtain ⟨z', hz', hfz⟩ := hz
    have hfs : f z ∈ bandStrip := hfz ▸ hs (ball_subset_closedBall hz')
    have hc : ContinuousAt (fun z => emb (f z)) z :=
      (hembc.continuousAt (isOpen_bandStrip.mem_nhds hfs)).comp hf
    obtain ⟨χ, hχ, hχe⟩ := hdiff (emb (f z))
    have hPf : (fun x => emb (f x)) =ᶠ[𝓝 z] fun x => χ.symm (G (f x)) := by
      filter_upwards [hc.preimage_mem_nhds (χ.open_source.mem_nhds hχ),
        hf.preimage_mem_nhds (isOpen_bandStrip.mem_nhds hfs)] with x hx hx'
      rw [show G (f x) = χ (emb (f x)) from
        (congrArg G (hval _ hx')).symm.trans (hχe hx)]
      exact (χ.left_inv hx).symm
    have hm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => emb (f x)) z := by
      have ht : G (f z) ∈ χ.target := by
        rw [show G (f z) = χ (emb (f z)) from (congrArg G (hval _ hfs)).symm.trans (hχe hχ)]
        exact χ.map_source hχ
      exact (((χ.contMDiffOn_invFun.contMDiffAt (χ.open_target.mem_nhds ht)).mdifferentiableAt
        (by simp)).comp z hd).congr_of_eventuallyEq hPf
    exact mdifferentiableAt_iff_differentiableAt.1 ((hR.mdifferentiable (emb (f z))
      (interior_maximal (image_mono ball_subset_closedBall) ho
        ⟨z', hz', congrArg emb hfz⟩)).comp z hm)

end RefinedNotions.OpenBookClass
