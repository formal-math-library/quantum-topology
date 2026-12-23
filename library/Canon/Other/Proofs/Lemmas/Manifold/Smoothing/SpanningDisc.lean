import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.DiscExtension
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.DiscParam
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.FlatRim

/-!
# A regular slab across a vertical cylinder

An open embedding of `ℂ × ℝ` in space that is a local diffeomorphism outside a thin vertical
cylinder is replaced on a horizontal slab by a smooth embedding, the same outside a wider cylinder
and carrying the inside of it into the image of a box.

## Main results

* `Canon.Smoothing.exists_slabEmbedding`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {h : ℂ × ℝ → E3} {Θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

private lemma isLocalDiffeomorphAt_twisted
    (hreg : ∀ x : ℂ × ℝ, 1 / 2 ≤ ‖x.1‖ → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ h x)
    (hΘ : ∀ x, ‖(Θ x).1‖ = ‖x.1‖) {x : ℂ × ℝ} (hx : 1 / 2 ≤ ‖x.1‖) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (h ∘ Θ) x :=
  (Θ.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := E3) (hreg _ (by rw [hΘ]; exact hx))

private lemma bijective_fderiv_of_isLocalDiffeomorphAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) : Bijective (fderiv ℝ f x) := by
  have h := (hf.mfderivToContinuousLinearEquiv (by simp)).bijective
  rw [← mfderiv_eq_fderiv]
  exact h

/-- The data of a spanning disc: a smooth map of the disc of radius `r` in the open disc inside
the wall, equal to the twisted embedding on the circle, thickened, and a diffeomorphism of space
keeping the plane which matches the two along the circle. -/
private theorem exists_disc_and_extension (hh : IsOpenEmbedding h)
    (hreg : ∀ x : ℂ × ℝ, 1 / 2 ≤ ‖x.1‖ → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ h x) :
    ∃ (Θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (r : ℝ) (Ψ : ℂ × ℝ → E3) (U : Set (ℂ × ℝ))
      (H : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)),
      1 / 2 < r ∧ r < 1 ∧ (∀ x, ‖(Θ x).1‖ = ‖x.1‖) ∧
      (∀ x : ℂ × ℝ, 6 / 5 ≤ ‖x.1‖ → Θ x = x) ∧ (∀ z : ℂ, |(Θ (z, 0)).2| < 1) ∧
      IsOpen U ∧ InjOn Ψ U ∧ (∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Ψ x) ∧
      (∀ z : ℂ, ‖z‖ ≤ r → H (z, 0) ∈ U ∧ (H (z, 0)).2 = 0 ∧
        Ψ (H (z, 0)) ∈ h '' {x | ‖x.1‖ < 1 ∧ |x.2| < 1}) ∧
      (∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) r ×ˢ {(0 : ℝ)}), H x ∈ U ∧ Ψ (H x) = h (Θ x)) ∧
      ∀ z w : ℂ, ‖z‖ ≤ r → r < ‖w‖ → Ψ (H (z, 0)) ≠ h (Θ (w, 0)) := by
  obtain ⟨Θ, O, G, φ, δ, hδ, hΘ1, hΘfar, hΘ0, hO, hG, hφc, hφi, hφr, hφin, hdG, hflat⟩ :=
    exists_flatDisc hh hreg
  set U₀ : Set E3 := h '' {x | ‖x.1‖ < 1 ∧ |x.2| < 1}
  have hU₀ : IsOpen U₀ := hh.isOpenMap _
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const))
  have hball : ∀ p, φ p ∈ U₀ ↔ ‖(p : ℂ)‖ < 1 := fun p => by
    refine ⟨fun ⟨x, hx, hxp⟩ => (hφin p).1 ⟨x, hx.1, hxp⟩, fun hp => ?_⟩
    obtain ⟨x, hx, hxp⟩ := (hφin p).2 hp
    obtain ⟨-, -, x', hx', hx''⟩ := hφr.subset ⟨p, rfl⟩
    obtain rfl := hh.injective (hx''.trans hxp.symm)
    exact ⟨x', ⟨hx, hx'.2⟩, hx''⟩
  have hzero : ∀ y ∈ U₀, y ∈ range φ ↔ y ∈ O ∧ G y = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hφr]
    exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, x, ⟨hx.1.le, hx.2⟩, rfl⟩⟩
  obtain ⟨q, hq, hqi, hqimg, hR⟩ :=
    exists_smooth_parametrisation hO hG hφc hφi hU₀ hball hzero hdG
  set k : ℂ × ℝ → E3 := h ∘ Θ
  have hkreg : ∀ x : ℂ × ℝ, 1 / 2 ≤ ‖x.1‖ → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ k x :=
    fun x hx => isLocalDiffeomorphAt_twisted hreg hΘ1 hx
  set δ₁ := min δ (1 / 2)
  have hδ₁ : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁' : δ₁ ≤ 1 / 2 := min_le_right _ _
  set B : Set ℂ := {z | 1 - δ₁ < ‖z‖ ∧ ‖z‖ < 1}
  have hB : IsOpen B :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hB2 : ∀ z ∈ B, |‖z‖ - 1| < δ := fun z hz => by
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hz.2)]
    linarith [hz.1, min_le_left δ (1 / 2)]
  set f : ℂ → E3 := fun z => k (z, 0)
  have hfq : ∀ z ∈ B, f z ∈ q '' ball 0 1 := fun z hz => by
    obtain ⟨hzO, hzG, -⟩ := hflat z (hB2 z hz)
    rw [hqimg]
    have hU : f z ∈ U₀ := ⟨Θ (z, 0), ⟨by rw [hΘ1]; exact hz.2, hΘ0 z⟩, rfl⟩
    exact ⟨(hzero _ hU).2 ⟨hzO, hzG⟩, hU⟩
  have hkd : ∀ z ∈ B, ContDiffAt ℝ ∞ k (z, 0) ∧ Bijective (fderiv ℝ k (z, 0)) := fun z hz => by
    have hz' := hkreg (z, 0) (by show 1 / 2 ≤ ‖z‖; linarith [hz.1])
    exact ⟨hz'.contMDiffAt.contDiffAt, bijective_fderiv_of_isLocalDiffeomorphAt hz'⟩
  have hfd : ∀ z ∈ B, Injective (fderiv ℝ f z) := fun z hz => by
    have h1 : HasFDerivAt f ((fderiv ℝ k (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) z :=
      HasFDerivAt.comp (g := k) (f := fun w : ℂ => ((w, 0) : ℂ × ℝ)) z
        ((hkd z hz).1.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left z (0 : ℝ))
    rw [h1.fderiv, ContinuousLinearMap.coe_comp]
    exact (hkd z hz).2.1.comp fun a b hab => congrArg Prod.fst hab
  set r := 1 - δ₁ / 2 with hr_def
  have hr : 1 / 2 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hrB : sphere (0 : ℂ) r ⊆ B := fun z hz => by
    have hz' := mem_sphere_zero_iff_norm.1 hz
    exact ⟨by rw [hz']; linarith, by rw [hz']; exact hr1⟩
  obtain ⟨p, Ω, n, hΩ, hrΩ, hp, hpi, hpc, hn⟩ := exists_circle_parametrisation hq hqi hR hB (f := f)
    (fun z hz => ContDiffAt.comp (g := k) (f := fun w : ℂ => ((w, 0) : ℂ × ℝ)) z (hkd z hz).1
      (contDiffAt_id.prodMk contDiffAt_const)) hfd
    (fun a _ b _ hab => congrArg Prod.fst (Θ.injective (hh.injective hab))) hfq
    (by linarith) hrB
  have hpin : ∀ z ∈ Ω, p z ∈ U₀ ∧ p z ∈ O ∧ G (p z) = 0 ∧ fderiv ℝ G (p z) ≠ 0 := fun z hz => by
    obtain ⟨hφz, hU⟩ := hqimg.subset (hp z hz).2.1
    exact ⟨hU, ((hzero _ hU).1 hφz).1, ((hzero _ hU).1 hφz).2, hdG _ hφz⟩
  -- inside and outside of the circle
  have hn0 : ∀ z ∈ B, ‖n z‖ = r → ‖z‖ = r := fun z hz hnz => by
    have h1 : f (n z) = f z := (hpc _ hnz).symm.trans (hn z hz).2.2
    have h2 : n z = z := congrArg Prod.fst (Θ.injective (hh.injective h1))
    rwa [h2] at hnz
  have hnr : ∀ z : ℂ, ‖z‖ = r → n z = z := fun z hz => by
    have hzB := hrB (mem_sphere_zero_iff_norm.2 hz)
    exact hpi (hn z hzB).2.1 (hrΩ (mem_closedBall_zero_iff.2 hz.le))
      ((hn z hzB).2.2.trans (hpc z hz).symm)
  set A : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < 1}
  have hAB : A ⊆ B := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hout : ∀ z ∈ A, r < ‖n z‖ := by
    have hAconn : IsPreconnected A := by
      have h := ((isConnected_sphere (show 1 < Module.rank ℝ ℂ by simp [Complex.rank_real_complex])
        (0 : ℂ) zero_le_one).isPreconnected.prod (isPreconnected_Ioo (a := r) (b := 1))).image
        (fun p : ℂ × ℝ => p.2 • p.1) (continuous_snd.smul continuous_fst).continuousOn
      refine (congrArg IsPreconnected (Set.ext fun z => ?_)).mp h
      constructor
      · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
        have hn' : ‖s • u‖ = s := by
          rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
            Real.norm_of_nonneg (by linarith [hs.1])]
        show r < ‖s • u‖ ∧ ‖s • u‖ < 1
        rw [hn']
        exact hs
      · rintro ⟨h1, h2⟩
        exact ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm
          (norm_ne_zero_iff.1 (by linarith : ‖z‖ ≠ 0))), h1, h2⟩,
          smul_inv_smul₀ (by linarith : ‖z‖ ≠ 0) z⟩
    have hnc : ContinuousOn (fun z => ‖n z‖) A := fun z hz =>
      (hn z (hAB hz)).1.norm.continuousWithinAt
    intro z hz
    by_contra hle
    have hall : ∀ w ∈ A, ‖n w‖ < r := fun w hw => by
      by_contra hw'
      obtain ⟨u, hu, hu'⟩ := hAconn.intermediate_value hz hw hnc
        ⟨not_lt.1 hle, not_lt.1 hw'⟩
      exact hu.1.ne' (hn0 u (hAB hu) hu')
    have hKc : IsClosed (p '' closedBall 0 r) :=
      ((isCompact_closedBall 0 r).image_of_continuousOn fun w hw =>
        ((hp w (hrΩ hw)).1.continuousAt).continuousWithinAt).isClosed
    have hsub : A ⊆ f ⁻¹' (p '' closedBall 0 r) := fun w hw =>
      ⟨n w, mem_closedBall_zero_iff.2 (hall w hw).le, (hn w (hAB hw)).2.2⟩
    have h1 : (1 : ℂ) ∈ closure A := by
      have hm : (Complex.ofReal '' Ioo r 1) ⊆ A := by
        rintro _ ⟨s, hs, rfl⟩
        show r < ‖(s : ℂ)‖ ∧ ‖(s : ℂ)‖ < 1
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
        exact hs
      refine closure_mono hm (image_closure_subset_closure_image Complex.continuous_ofReal ?_)
      exact ⟨1, by rw [closure_Ioo hr1.ne]; exact ⟨hr1.le, le_rfl⟩, Complex.ofReal_one⟩
    obtain ⟨w, hw, hw'⟩ := (hKc.preimage (hh.continuous.comp (Θ.continuous.comp
      (continuous_id.prodMk continuous_const)))).closure_subset_iff.2 hsub h1
    obtain ⟨x, hx, hx'⟩ := (hpin w (hrΩ hw)).1
    have h2 : x = Θ (1, 0) := hh.injective (hx'.trans hw')
    have h3 : ‖x.1‖ < 1 := hx.1
    rw [h2, hΘ1] at h3
    simp at h3
  -- thicken, and match the coordinates along the circle
  obtain ⟨Ψ, U, hU, hCU, hUΩ, hΨi, hΨo, hΨreg, hΨ0, hinv, hΨd⟩ :=
    exists_thickening hO hG hΩ (fun z hz => (hp z hz).1) (fun z hz => (hp z hz).2.2) hpi
      (fun z hz => (hpin z hz).2.1) (fun z hz => (hpin z hz).2.2.1) (fun z hz => (hpin z hz).2.2.2)
      (isCompact_closedBall 0 r) hrΩ
  set V : Set (ℂ × ℝ) := {x | 1 / 2 < ‖x.1‖} ∩ k ⁻¹' (Ψ '' U)
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_fst.norm).inter
    (hΨo.preimage (hh.continuous.comp Θ.continuous))
  set γ : ℂ × ℝ → ℂ × ℝ := fun x => invFunOn Ψ U (k x)
  have hγ : ∀ x ∈ V, ContDiffAt ℝ ∞ γ x ∧ γ x ∈ U ∧ Ψ (γ x) = k x := fun x hx =>
    ⟨(hinv _ hx.2).comp x (hkreg x (le_of_lt hx.1)).contMDiffAt.contDiffAt,
      invFunOn_mem hx.2, invFunOn_eq hx.2⟩
  have hcirc : ∀ z : ℂ, ‖z‖ = r → ((z, 0) : ℂ × ℝ) ∈ V ∧ γ (z, 0) = (z, 0) := fun z hz => by
    have hzU : ((z, 0) : ℂ × ℝ) ∈ U := hCU ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
    have he : Ψ (z, 0) = k (z, 0) := (hΨ0 z).trans (hpc z hz)
    refine ⟨⟨show 1 / 2 < ‖z‖ by rw [hz]; exact hr, (z, 0), hzU, he⟩, ?_⟩
    show invFunOn Ψ U (k (z, 0)) = _
    rw [← he]
    exact hΨi.leftInvOn_invFunOn hzU
  have hplane : ∀ z : ℂ, ‖z‖ = r →
      ∀ᶠ w in 𝓝 z, (γ (w, 0)).2 = 0 ∧ (r < ‖w‖ → r ≤ ‖(γ (w, 0)).1‖) := fun z hz => by
    have hzB := hrB (mem_sphere_zero_iff_norm.2 hz)
    have h1 : ∀ᶠ w in 𝓝 z, ((n w, 0) : ℂ × ℝ) ∈ U := by
      refine ((hn z hzB).1.prodMk continuousAt_const).eventually_mem (hU.mem_nhds ?_)
      rw [hnr z hz]
      exact hCU ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
    filter_upwards [h1, hB.mem_nhds hzB] with w hw hwB
    have he : γ (w, 0) = (n w, 0) := by
      show invFunOn Ψ U (f w) = _
      rw [← (hn w hwB).2.2, ← hΨ0]
      exact hΨi.leftInvOn_invFunOn hw
    rw [he]
    exact ⟨rfl, fun hwr => (hout w ⟨hwr, hwB.2⟩).le⟩
  have hchain : ∀ z : ℂ, ‖z‖ = r → ∀ v,
      fderiv ℝ k (z, 0) v = fderiv ℝ Ψ (z, 0) (fderiv ℝ γ (z, 0) v) := fun z hz v => by
    obtain ⟨hzV, hγz⟩ := hcirc z hz
    have hΨd' : DifferentiableAt ℝ Ψ (γ (z, 0)) :=
      (hΨreg _ (hγ _ hzV).2.1).contMDiffAt.contDiffAt.differentiableAt (by simp)
    have hev : k =ᶠ[𝓝 (z, 0)] Ψ ∘ γ :=
      eventually_of_mem (hV.mem_nhds hzV) fun x hx => (hγ x hx).2.2.symm
    rw [hev.fderiv_eq, fderiv_comp _ hΨd' ((hγ _ hzV).1.differentiableAt (by simp)), hγz]
    rfl
  obtain ⟨H, hH, hH0⟩ := exists_plane_germ_extension hV (fun x hx => (hγ x hx).1)
    (show 0 < r by linarith) hcirc hplane (fun z hz a b hab => by
      refine (bijective_fderiv_of_isLocalDiffeomorphAt (hkreg (z, 0) (by
        show 1 / 2 ≤ ‖z‖; rw [hz]; exact hr.le))).1 ?_
      rw [hchain z hz a, hchain z hz b, hab])
    (fun z hz => by
      have hzB := hrB (mem_sphere_zero_iff_norm.2 hz)
      have hzΩ : z ∈ Ω := hrΩ (mem_closedBall_zero_iff.2 hz.le)
      obtain ⟨hzO, -, hpos⟩ := hflat z (hB2 z hzB)
      have h0 : fderiv ℝ (G ∘ h ∘ Θ) (z, 0) (0, 1) =
          fderiv ℝ G (p z) (fderiv ℝ Ψ (z, 0) (fderiv ℝ γ (z, 0) (0, 1))) := by
        have hGd : DifferentiableAt ℝ G (k (z, 0)) :=
          (hG.contDiffAt (hO.mem_nhds hzO)).differentiableAt (by simp)
        have hc : fderiv ℝ (G ∘ k) (z, 0) = (fderiv ℝ G (k (z, 0))).comp (fderiv ℝ k (z, 0)) :=
          fderiv_comp _ hGd ((hkd z hzB).1.differentiableAt (by simp))
        show fderiv ℝ (G ∘ k) (z, 0) (0, 1) = _
        rw [hc, ContinuousLinearMap.comp_apply, hchain z hz, hpc z hz]
      rw [h0, hΨd z hzΩ] at hpos
      exact (pos_iff_pos_of_mul_pos hpos).2
        (pow_pos (norm_pos_iff.2 (hpin z hzΩ).2.2.2) 2))
  -- the plane part keeps the disc
  have hHplane : ∀ z : ℂ, H (z, 0) = ((H (z, 0)).1, 0) := fun z => Prod.ext rfl ((hH0 _).2 rfl)
  have hHcirc : ∀ z : ℂ, ‖z‖ = r → H (z, 0) = (z, 0) := fun z hz => by
    rw [(eventually_nhdsSet_iff_forall.1 hH (z, 0)
      ⟨mem_sphere_zero_iff_norm.2 hz, rfl⟩).self_of_nhds]
    exact (hcirc z hz).2
  let P : ℂ ≃ₜ ℂ :=
    ⟨⟨fun z => (H (z, 0)).1, fun w => (H.symm (w, 0)).1, fun z => by
      show (H.symm ((H (z, 0)).1, 0)).1 = z
      rw [← hHplane z, H.symm_apply_apply], fun w => by
      have hw : H.symm (w, 0) = ((H.symm (w, 0)).1, 0) := Prod.ext rfl
        ((hH0 _).1 (by rw [H.apply_symm_apply]))
      show (H ((H.symm (w, 0)).1, 0)).1 = w
      rw [← hw, H.apply_symm_apply]⟩,
      continuous_fst.comp (H.continuous.comp (continuous_id.prodMk continuous_const)),
      continuous_fst.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hPr : ∀ z : ℂ, ‖z‖ ≤ r → ‖P z‖ ≤ r := fun z hz => by
    refine not_lt.1 (apply_notMem_of_norm_le (A := P) (isPreconnected_setOf_lt_norm
      (show 1 < Module.rank ℝ ℂ by simp [Complex.rank_real_complex]) (show (0 : ℝ) ≤ r by linarith))
      (fun hb => ?_) (fun w hw => ?_) hz)
    · obtain ⟨M, hM⟩ := hb.subset_closedBall 0
      have h3 := hM (show r < ‖((|M| + r + 1 : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [abs_nonneg M])]
        linarith [abs_nonneg M])
      rw [mem_closedBall_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [abs_nonneg M])] at h3
      linarith [le_abs_self M]
    · show ¬ r < ‖(H (w, 0)).1‖
      rw [hHcirc w hw]
      exact not_lt.2 hw.le
  have hHU : ∀ z : ℂ, ‖z‖ ≤ r → H (z, 0) ∈ U ∧ Ψ (H (z, 0)) = p (P z) := fun z hz => by
    rw [hHplane z, hΨ0]
    exact ⟨hCU ⟨mem_closedBall_zero_iff.2 (hPr z hz), rfl⟩, rfl⟩
  have hsph : sphere (0 : ℂ) r ×ˢ {(0 : ℝ)} ⊆ V := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    exact (hcirc z (mem_sphere_zero_iff_norm.1 hz)).1
  refine ⟨Θ, r, Ψ, U, H, hr, hr1, hΘ1, hΘfar, hΘ0, hU, hΨi, hΨreg, fun z hz => ?_, ?_,
    fun z w hz hw he => ?_⟩
  · refine ⟨(hHU z hz).1, (hH0 _).2 rfl, ?_⟩
    rw [(hHU z hz).2]
    exact (hpin _ (hrΩ (mem_closedBall_zero_iff.2 (hPr z hz)))).1
  · filter_upwards [hH, hV.mem_nhdsSet.2 hsph] with x hx hxV
    rw [hx]
    exact (hγ x hxV).2
  · rw [(hHU z hz).2] at he
    have hPΩ := hrΩ (mem_closedBall_zero_iff.2 (hPr z hz))
    rcases lt_or_ge ‖w‖ 1 with hw1 | hw1
    · have hwA : w ∈ A := ⟨hw, hw1⟩
      have h1 : n w = P z :=
        hpi (hn w (hAB hwA)).2.1 hPΩ ((hn w (hAB hwA)).2.2.trans he.symm)
      have := hout w hwA
      rw [h1] at this
      exact this.not_ge (hPr z hz)
    · obtain ⟨x, hx, hx'⟩ := (hpin _ hPΩ).1
      have h2 : x = Θ (w, 0) := hh.injective (hx'.trans he)
      have h3 : ‖x.1‖ < 1 := hx.1
      rw [h2, hΘ1] at h3
      exact h3.not_ge hw1

/-- An open embedding of `ℂ × ℝ` in space, regular outside the cylinder of radius one half, has
on a horizontal slab a regular embedding equal to it beyond radius `5 / 4`, which carries the
inside of that cylinder into the image of the box of half height one. -/
theorem exists_slabEmbedding (hh : IsOpenEmbedding h)
    (hreg : ∀ x : ℂ × ℝ, 1 / 2 ≤ ‖x.1‖ → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ h x) :
    ∃ (η : ℝ) (E : ℂ × ℝ → E3), 0 < η ∧ η ≤ 1 ∧
      (∀ x : ℂ × ℝ, |x.2| < η → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ E x) ∧
      InjOn E {x | |x.2| < η} ∧ (∀ x : ℂ × ℝ, 5 / 4 ≤ ‖x.1‖ → E x = h x) ∧
      MapsTo E {x | |x.2| < η ∧ ‖x.1‖ < 5 / 4} (h '' {x | ‖x.1‖ < 5 / 4 ∧ |x.2| < 1}) := by
  classical
  obtain ⟨Θ, r, Ψ, U, H, hr, hr1, hΘ1, hΘfar, hΘ0, hU, hΨi, hΨreg, hdisc, hagree, hsep⟩ :=
    exists_disc_and_extension hh hreg
  obtain ⟨U₂, hU₂, hCU₂, hagr⟩ := eventually_nhdsSet_iff_exists.1 hagree
  let E : ℂ × ℝ → E3 := fun x => if ‖x.1‖ < r then Ψ (H x) else h (Θ x)
  set Ra : Set (ℂ × ℝ) := H ⁻¹' U ∩ ({x | ‖x.1‖ < r} ∪ U₂)
  set Rb : Set (ℂ × ℝ) := {x | 1 / 2 < ‖x.1‖} ∩ ({x | r < ‖x.1‖} ∪ U₂)
  have hRa : IsOpen Ra := (hU.preimage H.continuous).inter
    ((isOpen_lt continuous_fst.norm continuous_const).union hU₂)
  have hRb : IsOpen Rb := (isOpen_lt continuous_const continuous_fst.norm).inter
    ((isOpen_lt continuous_const continuous_fst.norm).union hU₂)
  have hEa : EqOn E (Ψ ∘ H) Ra := fun x hx => by
    by_cases hxr : ‖x.1‖ < r
    · exact if_pos hxr
    · exact (if_neg hxr).trans (hagr x (hx.2.resolve_left hxr)).2.symm
  have hEb : EqOn E (h ∘ Θ) Rb := fun x hx => by
    by_cases hxr : ‖x.1‖ < r
    · exact (if_pos hxr).trans (hagr x (hx.2.resolve_left (fun h' : r < ‖x.1‖ => by linarith))).2
    · exact if_neg hxr
  have hreg' : ∀ x ∈ Ra ∪ Rb, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ E x := by
    rintro x (hx | hx)
    · exact ((H.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := E3)
        (hΨreg _ hx.1)).congr_of_eventuallyEq (eventually_of_mem (hRa.mem_nhds hx) hEa)
    · exact (isLocalDiffeomorphAt_twisted hreg hΘ1 (le_of_lt hx.1)).congr_of_eventuallyEq
        (eventually_of_mem (hRb.mem_nhds hx) hEb)
  have hplane : ∀ z : ℂ, ((z, 0) : ℂ × ℝ) ∈ Ra ∪ Rb := fun z => by
    rcases lt_trichotomy ‖z‖ r with hz | hz | hz
    · exact .inl ⟨(hdisc z hz.le).1, .inl hz⟩
    · exact .inl ⟨(hdisc z hz.le).1, .inr (hCU₂ ⟨mem_sphere_zero_iff_norm.2 hz, rfl⟩)⟩
    · exact .inr ⟨hr.trans hz, .inl hz⟩
  have hEfar : ∀ x : ℂ × ℝ, 6 / 5 ≤ ‖x.1‖ → E x = h x := fun x hx => by
    show ite _ _ _ = _
    rw [if_neg (by linarith), hΘfar x hx]
  -- injectivity on the plane
  have hinj : ∀ z w : ℂ, E (z, 0) = E (w, 0) → z = w := by
    have key : ∀ z w : ℂ, ‖z‖ < r → r ≤ ‖w‖ → E (z, 0) ≠ E (w, 0) := fun z w hz hw he => by
      have e1 : E (z, 0) = Ψ (H (z, 0)) := if_pos hz
      rw [e1, show E (w, 0) = h (Θ (w, 0)) from if_neg (not_lt.2 hw)] at he
      rcases hw.eq_or_lt with hw' | hw'
      · rw [← (hagr (w, 0) (hCU₂ ⟨mem_sphere_zero_iff_norm.2 hw'.symm, mem_singleton (0 : ℝ)⟩)).2]
          at he
        have h1 := congrArg Prod.fst
          (H.injective (hΨi (hdisc z hz.le).1 (hdisc w hw'.ge).1 he))
        rw [show z = w from h1] at hz
        exact hz.ne hw'.symm
      · exact hsep z w hz.le hw' he
    intro z w he
    by_cases hz : ‖z‖ < r <;> by_cases hw : ‖w‖ < r
    · rw [show E (z, 0) = Ψ (H (z, 0)) from if_pos hz,
        show E (w, 0) = Ψ (H (w, 0)) from if_pos hw] at he
      exact congrArg Prod.fst (H.injective (hΨi (hdisc z hz.le).1 (hdisc w hw.le).1 he))
    · exact absurd he (key z w hz (not_lt.1 hw))
    · exact absurd he.symm (key w z hw (not_lt.1 hz))
    · rw [show E (z, 0) = h (Θ (z, 0)) from if_neg hz,
        show E (w, 0) = h (Θ (w, 0)) from if_neg hw] at he
      exact congrArg Prod.fst (Θ.injective (hh.injective he))
  have hEc : ContinuousOn E (Ra ∪ Rb) := fun x hx =>
    (hreg' x hx).contMDiffAt.continuousAt.continuousWithinAt
  set M : Set E3 := h '' {x | ‖x.1‖ < 5 / 4 ∧ |x.2| < 1}
  have hM : IsOpen M := hh.isOpenMap _ ((isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const))
  have hK : closedBall (0 : ℂ) (5 / 4) ×ˢ {(0 : ℝ)} ⊆ Ra ∪ Rb := by
    rintro ⟨z, t⟩ ⟨-, rfl : t = 0⟩
    exact hplane z
  obtain ⟨O₁, hO₁, hKO₁, hO₁i⟩ := InjOn.exists_isOpen_superset (f := E)
    (s := closedBall (0 : ℂ) (5 / 4) ×ˢ {(0 : ℝ)}) (by
      rintro ⟨z, t⟩ ⟨-, rfl : t = 0⟩ ⟨w, t'⟩ ⟨-, rfl : t' = 0⟩ he
      rw [hinj z w he])
    ((isCompact_closedBall _ _).prod isCompact_singleton)
    (fun x hx => (hreg' x (hK hx)).contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, he⟩ := hreg' x (hK hx)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, Φ.injOn.congr he.symm⟩
  have hKM : closedBall (0 : ℂ) (6 / 5) ×ˢ {(0 : ℝ)} ⊆ (Ra ∪ Rb) ∩ E ⁻¹' M := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    refine ⟨hplane z, ?_⟩
    rw [mem_closedBall_zero_iff] at hz
    show E (z, 0) ∈ M
    by_cases hzr : ‖z‖ < r
    · rw [show E (z, 0) = Ψ (H (z, 0)) from if_pos hzr]
      obtain ⟨x, hx, hxe⟩ := (hdisc z hzr.le).2.2
      exact ⟨x, ⟨lt_trans hx.1 (by norm_num), hx.2⟩, hxe⟩
    · rw [show E (z, 0) = h (Θ (z, 0)) from if_neg hzr]
      exact ⟨_, ⟨lt_of_le_of_lt ((hΘ1 _).trans_le hz) (by norm_num), hΘ0 z⟩, rfl⟩
  obtain ⟨η₁, hη₁, hth₁⟩ := ((isCompact_closedBall (0 : ℂ) (5 / 4)).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open
    (hO₁.inter (hRa.union hRb)) (subset_inter hKO₁ hK)
  obtain ⟨η₂, hη₂, hth₂⟩ := ((isCompact_closedBall (0 : ℂ) (6 / 5)).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open
    (hEc.isOpen_inter_preimage (hRa.union hRb) hM) hKM
  set η := min (min η₁ η₂) 1
  have hmem : ∀ (a : ℝ) (x : ℂ × ℝ) (ε : ℝ), |x.2| < ε → ‖x.1‖ ≤ a →
      x ∈ thickening ε (closedBall (0 : ℂ) a ×ˢ {(0 : ℝ)}) := fun a x ε hx ha =>
    mem_thickening_iff.2 ⟨(x.1, 0), ⟨mem_closedBall_zero_iff.2 ha, rfl⟩, by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg _)]
      exact hx⟩
  have hin : ∀ x : ℂ × ℝ, |x.2| < η → ‖x.1‖ < 5 / 4 → x ∈ O₁ ∩ (Ra ∪ Rb) ∧ E x ∈ M :=
    fun x hx hx1 => by
      refine ⟨hth₁ (hmem _ x _ (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hx1.le),
        ?_⟩
      rcases le_or_gt ‖x.1‖ (6 / 5) with h6 | h6
      · exact (hth₂ (hmem _ x _
          (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))) h6)).2
      · exact ⟨x, ⟨hx1, hx.trans_le (min_le_right _ _)⟩, (hEfar x h6.le).symm⟩
  refine ⟨η, E, lt_min (lt_min hη₁ hη₂) one_pos, min_le_right _ _, fun x hx => ?_,
    fun x hx y hy he => ?_, fun x hx => hEfar x (by linarith), fun x hx => (hin x hx.1 hx.2).2⟩
  · rcases lt_or_ge ‖x.1‖ (5 / 4) with hx1 | hx1
    · exact hreg' x (hin x hx hx1).1.2
    · exact hreg' x (.inr ⟨show (1 / 2 : ℝ) < ‖x.1‖ by linarith,
        .inl (show r < ‖x.1‖ by linarith)⟩)
  · have key : ∀ x y : ℂ × ℝ, |x.2| < η → ‖x.1‖ < 5 / 4 → 5 / 4 ≤ ‖y.1‖ → E x ≠ E y := by
      intro x y hx hx1 hy1 he
      obtain ⟨x', hx', he'⟩ := (hin x hx hx1).2
      rw [hEfar y (by linarith), ← he'] at he
      rw [hh.injective he] at hx'
      exact hx'.1.not_ge hy1
    rcases lt_or_ge ‖x.1‖ (5 / 4) with hx1 | hx1 <;> rcases lt_or_ge ‖y.1‖ (5 / 4) with hy1 | hy1
    · exact hO₁i (hin x hx hx1).1.1 (hin y hy hy1).1.1 he
    · exact absurd he (key x y hx hx1 hy1)
    · exact absurd he.symm (key y x hy hy1 hx1)
    · exact hh.injective (by rwa [hEfar x (by linarith), hEfar y (by linarith)] at he)

end Canon.Smoothing

end
