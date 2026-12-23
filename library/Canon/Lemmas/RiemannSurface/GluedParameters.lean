/-
Branched local parameters of spaces over the disc glued from pieces.
-/
import Canon.Lemmas.RiemannSurface.BranchedAtlas

/-!
# Branched parameters of glued spaces

Branched local parameters over the disc pass to a space that is locally an open piece of spaces
having them, and a piece of the closed half-plane on which an analytic function takes exactly the
real points to the circle, without critical points there, has them.  So surfaces over the disc may
be glued from given ones and pieces of the half-plane as topological spaces.

## Main results

* `DiscBranchedCover.hasBranchedParameters_of_pieces`: gluing.
* `DiscBranchedCover.hasBranchedParameters_of_analytic`: pieces of the half-plane.
-/

open Complex Set Metric Filter Topology

noncomputable section

namespace DiscBranchedCover

/-- **Gluing.**  A space over the disc has branched parameters if about every point it is the
injective open image of an open set of a Hausdorff space over the disc that has them. -/
theorem hasBranchedParameters_of_pieces {X' : Type*} [TopologicalSpace X'] {f' : X' → ℂ}
    (hc : Continuous f') (hn : ∀ x, ‖f' x‖ ≤ 1)
    (hp : ∀ x, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (fZ : Z → ℂ) (g : Z → X')
      (W : Set Z), HasBranchedParameters fZ ∧ IsOpen W ∧ x ∈ g '' W ∧ ContinuousOn g W ∧
        InjOn g W ∧ (∀ V ⊆ W, IsOpen V → IsOpen (g '' V)) ∧ EqOn (f' ∘ g) fZ W) :
    HasBranchedParameters f' := by
  refine ⟨hc, hn, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨Z, _, _, fZ, g, W, hZ, hWo, ⟨y, hy, rfl⟩, hgc, hgi, hgo, heq⟩ := hp x
    have hfy : f' (g y) = fZ y := heq hy
    obtain ⟨m, r, ψ, hm, hr, hψc, hψi, hψ0, hψo, hψ⟩ := hZ.inside y (hfy ▸ hx)
    have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), ψ z ∈ W :=
      (hψc.continuousAt (closedBall_mem_nhds 0 hr)).eventually (hWo.mem_nhds (hψ0.symm ▸ hy))
    obtain ⟨s, hs, hsW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
    set t := min s r
    have ht : 0 < t := lt_min hs hr
    have htr : closedBall (0 : ℂ) t ⊆ closedBall 0 r := closedBall_subset_closedBall (min_le_right _ _)
    have htW : MapsTo ψ (closedBall 0 t) W := fun z hz =>
      hsW (closedBall_subset_closedBall (min_le_left _ _) hz)
    have htop : IsOpen (ψ '' ball 0 t) := by
      have hd : ψ '' ball 0 t = ψ '' ball 0 r \ ψ '' (closedBall 0 r \ ball 0 t) := by
        ext p
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨⟨z, ball_subset_ball (min_le_right _ _) hz, rfl⟩, ?_⟩
          rintro ⟨z', hz', he⟩
          exact hz'.2 (hψi hz'.1 (htr (ball_subset_closedBall hz)) he ▸ hz)
        · rintro ⟨⟨z, hz, rfl⟩, hno⟩
          by_contra h
          exact hno ⟨z, ⟨ball_subset_closedBall hz, fun hzt => h ⟨z, hzt, rfl⟩⟩, rfl⟩
      rw [hd]
      exact hψo.sdiff (((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
        (hψc.mono sdiff_subset)).isClosed
    refine ⟨m, t, g ∘ ψ, hm, ht, hgc.comp (hψc.mono htr) htW,
      hgi.comp (hψi.mono htr) htW, by simp [hψ0], ?_, fun z hz => ?_⟩
    · rw [image_comp]
      exact hgo _ (by rintro _ ⟨z, hz, rfl⟩; exact htW (ball_subset_closedBall hz)) htop
    · obtain ⟨h1, h2⟩ := hψ z (ball_subset_ball (min_le_right _ _) hz)
      rw [hfy]
      exact ⟨(heq (htW (ball_subset_closedBall hz))).trans h1, h2⟩
  · obtain ⟨Z, _, _, fZ, g, W, hZ, hWo, ⟨y, hy, rfl⟩, hgc, hgi, hgo, heq⟩ := hp x
    have hfy : f' (g y) = fZ y := heq hy
    obtain ⟨r, σ, hr, hσc, hσ0, hσo, hσ⟩ := hZ.circle y (hfy ▸ hx)
    have hmem : fZ y ∈ ball (fZ y) r ∩ closedBall (0 : ℂ) 1 :=
      ⟨mem_ball_self hr, mem_closedBall_zero_iff.2 (hfy ▸ hn (g y))⟩
    obtain ⟨s, hs, hsW⟩ := Metric.mem_nhdsWithin_iff.1
      ((hσc _ hmem).preimage_mem_nhdsWithin (hWo.mem_nhds (hσ0.symm ▸ hy)))
    set S := ball (fZ y) (min s r) ∩ closedBall (0 : ℂ) 1
    have hS : S ⊆ ball (fZ y) r ∩ closedBall (0 : ℂ) 1 :=
      inter_subset_inter_left _ (ball_subset_ball (min_le_right _ _))
    have hSW : MapsTo σ S W := fun w hw =>
      hsW ⟨ball_subset_ball (min_le_left _ _) hw.1, hS hw⟩
    have himg : σ '' S =
        σ '' (ball (fZ y) r ∩ closedBall 0 1) ∩ fZ ⁻¹' ball (fZ y) (min s r) := by
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hS hw, rfl⟩, by rw [mem_preimage, hσ w (hS hw)]; exact hw.1⟩
      · rintro ⟨⟨w, hw, rfl⟩, hw'⟩
        rw [mem_preimage, hσ w hw] at hw'
        exact ⟨w, ⟨hw', hw.2⟩, rfl⟩
    refine ⟨min s r, g ∘ σ, lt_min hs hr, ?_⟩
    rw [hfy]
    refine ⟨hgc.comp (hσc.mono hS) hSW, by simp [hσ0], ?_,
      fun w hw => (heq (hSW hw)).trans (hσ w (hS hw))⟩
    rw [image_comp]
    refine hgo _ (by rintro _ ⟨w, hw, rfl⟩; exact hSW hw) ?_
    rw [himg]
    exact hσo.inter (isOpen_ball.preimage hZ.continuous)

/-- **Pieces of the half-plane.**  An analytic function that takes the closed upper half-plane to
the closed disc and the lower outside, the real points exactly to the circle and without critical
points there, gives its part over the half-plane branched parameters. -/
theorem hasBranchedParameters_of_analytic {O : Set ℂ} (hO : IsOpen O) {k : ℂ → ℂ}
    (hk : AnalyticOnNhd ℂ k O) (hle : ∀ z ∈ O, ‖k z‖ ≤ 1 ↔ 0 ≤ z.im)
    (heq : ∀ z ∈ O, ‖k z‖ = 1 ↔ z.im = 0) (hd : ∀ z ∈ O, z.im = 0 → deriv k z ≠ 0)
    (hnc : ∀ z ∈ O, ¬ ∀ᶠ w in 𝓝 z, k w = k z) :
    HasBranchedParameters fun z : {z : ℂ // z ∈ O ∧ 0 ≤ z.im} => k z := by
  set Z := {z : ℂ // z ∈ O ∧ 0 ≤ z.im}
  refine ⟨hk.continuousOn.comp_continuous continuous_subtype_val fun z => z.2.1,
    fun z => (hle z z.2.1).2 z.2.2, fun q hq => ?_, fun q hq => ?_⟩
  · classical
    have hpos : 0 < (q : ℂ).im := q.2.2.lt_of_ne fun h => hq.ne ((heq q q.2.1).2 h.symm)
    obtain ⟨n, φ, hn, hφ, hφ0, hφd, hpow⟩ :=
      HolomorphicLocalFibres.exists_coordinate_pow (hk q q.2.1) (hnc q q.2.1)
    have hs := hφ.hasStrictDerivAt.hasStrictFDerivAt_equiv hφd
    set T := hs.toOpenPartialHomeomorph φ
    have hT : (T : ℂ → ℂ) = φ := hs.toOpenPartialHomeomorph_coe
    have hqT : (q : ℂ) ∈ T.source := hs.mem_toOpenPartialHomeomorph_source
    have h0 : (0 : ℂ) ∈ T.target := by rw [← hφ0, ← hT]; exact T.map_source hqT
    have hsymm0 : T.symm 0 = q := by rw [← hφ0, ← hT, T.left_inv hqT]
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ T.target ∧ (T.symm w ∈ O ∧ 0 < (T.symm w).im) ∧
        k (T.symm w) = k q + φ (T.symm w) ^ n ∧ ‖k q + w ^ n‖ < 1 := by
      have hc : Tendsto T.symm (𝓝 0) (𝓝 (q : ℂ)) := hsymm0 ▸ T.continuousAt_symm h0
      have hlt : ∀ᶠ w in 𝓝 (0 : ℂ), ‖k q + w ^ n‖ < 1 :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [zero_pow hn.ne'] using hq)
      filter_upwards [T.open_target.mem_nhds h0,
        hc.eventually ((hO.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨q.2.1, hpos⟩),
        hc.eventually hpow, hlt] with w h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
    set ψ : ℂ → Z := fun w => if hw : w ∈ closedBall (0 : ℂ) r then
      ⟨T.symm w, (hsub hw).2.1.1, (hsub hw).2.1.2.le⟩ else q
    have hψv : ∀ w ∈ closedBall (0 : ℂ) r, (ψ w : ℂ) = T.symm w := fun w hw => by
      simp only [ψ]; rw [dif_pos hw]
    refine ⟨n, r, ψ, hn, hr, ?_, fun a ha b hb hab => ?_, ?_, ?_, fun w hw => ?_⟩
    · exact IsInducing.subtypeVal.continuousOn_iff.2
        ((T.continuousOn_symm.mono fun w hw => (hsub hw).1).congr hψv)
    · have h1 := congrArg Subtype.val hab
      rw [hψv a ha, hψv b hb] at h1
      exact T.symm.injOn (hsub ha).1 (hsub hb).1 h1
    · exact Subtype.ext ((hψv 0 (mem_closedBall_self hr.le)).trans hsymm0)
    · have heq' : ψ '' ball 0 r = Subtype.val ⁻¹' (T.source ∩ T ⁻¹' ball 0 r) := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw' := ball_subset_closedBall hw
          rw [mem_preimage, hψv w hw']
          exact ⟨T.map_target (hsub hw').1, by rw [mem_preimage, T.right_inv (hsub hw').1]; exact hw⟩
        · rintro ⟨hzT, hzw⟩
          exact ⟨T z, hzw, Subtype.ext ((hψv _ (ball_subset_closedBall hzw)).trans (T.left_inv hzT))⟩
      rw [heq']
      exact (T.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val
    · have hw' := ball_subset_closedBall hw
      obtain ⟨h1, -, h3, h4⟩ := hsub hw'
      refine ⟨?_, h4⟩
      simp only [hψv w hw', h3]
      rw [← hT, T.right_inv h1]
  · classical
    have h0 : (q : ℂ).im = 0 := (heq q q.2.1).1 hq
    have hs := (hk q q.2.1).hasStrictDerivAt.hasStrictFDerivAt_equiv (hd q q.2.1 h0)
    set T := hs.toOpenPartialHomeomorph k
    have hT : (T : ℂ → ℂ) = k := hs.toOpenPartialHomeomorph_coe
    have hqT : (q : ℂ) ∈ T.source := hs.mem_toOpenPartialHomeomorph_source
    have hq' : k q ∈ T.target := hT ▸ T.map_source hqT
    have hsymm0 : T.symm (k q) = q := hT ▸ T.left_inv hqT
    have hev : ∀ᶠ w in 𝓝 (k q), w ∈ T.target ∧ T.symm w ∈ O := by
      have hc : Tendsto T.symm (𝓝 (k q)) (𝓝 (q : ℂ)) := by
        simpa only [ContinuousAt, hsymm0] using T.continuousAt_symm hq'
      filter_upwards [T.open_target.mem_nhds hq', hc.eventually (hO.mem_nhds q.2.1)] with w h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hev
    set S := ball (k q) r ∩ closedBall (0 : ℂ) 1
    have hS : ∀ w ∈ S, k (T.symm w) = w ∧ T.symm w ∈ O ∧ 0 ≤ (T.symm w).im := fun w hw => by
      have h1 : k (T.symm w) = w := hT ▸ T.right_inv (hsub hw.1).1
      exact ⟨h1, (hsub hw.1).2, (hle _ (hsub hw.1).2).1 (by
        rw [h1]; exact mem_closedBall_zero_iff.1 hw.2)⟩
    set σ : ℂ → Z := fun w => if hw : w ∈ S then ⟨T.symm w, (hS w hw).2⟩ else q
    have hσv : ∀ w ∈ S, (σ w : ℂ) = T.symm w := fun w hw => by
      simp only [σ]; rw [dif_pos hw]
    have hqS : k q ∈ S := ⟨mem_ball_self hr, mem_closedBall_zero_iff.2 hq.le⟩
    refine ⟨r, σ, hr, ?_, Subtype.ext ((hσv _ hqS).trans hsymm0), ?_, fun w hw => ?_⟩
    · exact IsInducing.subtypeVal.continuousOn_iff.2
        ((T.continuousOn_symm.mono fun w hw => (hsub hw.1).1).congr hσv)
    · have himg : σ '' S = Subtype.val ⁻¹' (T.source ∩ T ⁻¹' ball (k q) r) := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [mem_preimage, hσv w hw]
          exact ⟨T.map_target (hsub hw.1).1, by
            rw [mem_preimage, T.right_inv (hsub hw.1).1]; exact hw.1⟩
        · rintro ⟨hzT, hzw⟩
          have hzS : T z ∈ S := ⟨hzw, mem_closedBall_zero_iff.2 (by
            rw [hT]; exact (hle z z.2.1).2 z.2.2)⟩
          exact ⟨T z, hzS, Subtype.ext ((hσv _ hzS).trans (T.left_inv hzT))⟩
      rw [himg]
      exact (T.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val
    · show k (σ w : ℂ) = w
      rw [hσv w hw]
      exact (hS w hw).1

end DiscBranchedCover
