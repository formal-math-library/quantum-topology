import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern

/-!
# Isotopy extension for tubes

A smooth family of embedded tubes is realised by an ambient isotopy: in the coordinates of one
member the small displacement to a nearby member, cut off towards the boundary, is a vector field
on all of space.

## Main results

* `Canon.exists_ambientIsotopy_of_tubeFamily`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology NNReal

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A displacement of the tube `G u₀` onto nearby members of a family, as a smooth field on all
of space which vanishes at the time `u₀`. -/
private theorem exists_tubeField {G : ℝ → ℝ → ℂ → E}
    (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2)
    (hper : ∀ u x w, G u (x + 1) w = G u x w) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {u₀ : ℝ}
    (hemb : IsEmbeddedNear (G u₀) {p | ‖p.2‖ < R}) :
    ∃ X : ℝ × E → E, ∃ K : Set E, IsCompact K ∧ ContDiff ℝ ∞ X ∧ (∀ y, X (u₀, y) = 0) ∧
      (∀ v, ∀ y ∉ K, X (v, y) = 0) ∧
      ∀ v x w, ‖w‖ ≤ r → X (v, G u₀ x w) = G v x w - G u₀ x w := by
  classical
  let χ : ContDiffBump (0 : ℂ) := ⟨r, (r + R) / 2, hr, by linarith⟩
  set g : ℝ × ℂ → E := uncurry (G u₀) with hg
  set V : Set (ℝ × ℂ) := {p | ‖p.2‖ < R}
  have hVo : IsOpen V := isOpen_lt continuous_snd.norm continuous_const
  have hgs : ContDiff ℝ ∞ g := hG.comp (contDiff_const.prodMk contDiff_id)
  have hGs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => χ q.2.2 • (G q.1 q.2.1 q.2.2 - g q.2) :=
    (χ.contDiff.comp contDiff_snd.snd).smul (hG.sub (hgs.comp contDiff_snd))
  let Φ : ℝ → ℝ × ℂ → E := fun v p => χ p.2 • (G v p.1 p.2 - g p)
  have hperk : ∀ v x w, ∀ k : ℤ, G v (x + k) w = G v x w := fun v x w k => by
    simpa using (Function.Periodic.int_mul (f := fun z => G v z w) (fun z => hper v z w) k) x
  have hΦk : ∀ v (p : ℝ × ℂ) (k : ℤ), Φ v (p + ((k : ℝ), 0)) = Φ v p := fun v p k => by
    simp [Φ, g, uncurry, hperk]
  let X : ℝ × E → E := fun q => if h : q.2 ∈ g '' V then Φ q.1 h.choose else 0
  have hXg : ∀ v, ∀ p ∈ V, X (v, g p) = Φ v p := fun v p hp => by
    have h : g p ∈ g '' V := mem_image_of_mem g hp
    simp only [X, dif_pos h]
    obtain ⟨k, hk⟩ := hemb.1 p hp h.choose h.choose_spec.1 h.choose_spec.2.symm
    rw [hk, hΦk]
  set K : Set E := g '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 ((r + R) / 2))
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).image hgs.continuous
  have hout : ∀ v, ∀ y ∉ K, X (v, y) = 0 := fun v y hy => by
    by_cases h : y ∈ g '' V
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hXg v p hp]
      suffices (r + R) / 2 ≤ ‖p.2‖ by
        simp [Φ, χ.zero_of_le_dist (x := p.2) (by simpa [dist_eq_norm] using this)]
      by_contra hlt
      refine hy ⟨(Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        mem_closedBall_zero_iff.2 (not_le.1 hlt).le⟩, ?_⟩
      have := hperk u₀ (Int.fract p.1) p.2 ⌊p.1⌋
      simpa [g, uncurry, Int.fract_add_floor] using this.symm
    · exact dif_neg h
  refine ⟨X, K, hK, contDiff_iff_contDiffAt.2 fun ⟨v, y⟩ => ?_, fun y => ?_, hout,
    fun v x w hw => ?_⟩
  · by_cases h : y ∈ g '' V
    · obtain ⟨p, hp, rfl⟩ := h
      let A : (ℝ × ℂ) ≃L[ℝ] E := ((fderiv ℝ g p).toLinearMap.linearEquivOfInjective (hemb.2 p hp)
        (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
      have hA : HasFDerivAt g (A : (ℝ × ℂ) →L[ℝ] E) p :=
        (hgs.differentiable (by simp) p).hasFDerivAt.congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
      set e := hgs.contDiffAt.toOpenPartialHomeomorph g hA (by simp)
      have hsrc : p ∈ e.source := hgs.contDiffAt.mem_toOpenPartialHomeomorph_source hA (by simp)
      have htgt : g p ∈ e.target :=
        hgs.contDiffAt.image_mem_toOpenPartialHomeomorph_target hA (by simp)
      have hleft : e.symm (g p) = p := e.left_inv hsrc
      have hinv : ContDiffAt ℝ ∞ e.symm (g p) :=
        e.contDiffAt_symm htgt (f₀' := A) (by rw [hleft]; exact hA)
          (by rw [hleft]; exact hgs.contDiffAt)
      have hin : ∀ᶠ z in 𝓝 (g p), z ∈ e.target ∧ e.symm z ∈ V :=
        Filter.Eventually.and (e.open_target.mem_nhds htgt)
          (hinv.continuousAt.eventually (hVo.mem_nhds (by rw [hleft]; exact hp)))
      refine (hGs.contDiffAt.comp (v, g p)
        (contDiffAt_fst.prodMk (hinv.comp (v, g p) contDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually hin] with q hq
      have hz : g (e.symm q.2) = q.2 := e.right_inv hq.1
      have := hXg q.1 _ hq.2
      rw [hz] at this
      simpa [Φ] using this
    · have hy : y ∉ K := fun hy => h <| by
        obtain ⟨p, hp, rfl⟩ := hy
        exact mem_image_of_mem g
          (show ‖p.2‖ < R by linarith [mem_closedBall_zero_iff.1 hp.2])
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds hy)]
        with q hq using hout q.1 q.2 hq
  · by_cases h : y ∈ g '' V
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hXg u₀ p hp]
      exact smul_eq_zero_of_right _ (sub_self _)
    · exact dif_neg h
  · have := hXg v (x, w) (show ‖w‖ < R by linarith)
    simpa [g, Φ, χ.one_of_mem_closedBall (x := w) (mem_closedBall_zero_iff.2 hw)] using this

/-- An ambient isotopy carries one end of a smooth family of embedded tubes onto the other,
point by point, on every thinner tube. -/
theorem exists_ambientIsotopy_of_tubeFamily {G : ℝ → ℝ → ℂ → E}
    (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2)
    (hper : ∀ u x w, G u (x + 1) w = G u x w) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hemb : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbeddedNear (G u) {p | ‖p.2‖ < R}) :
    ∃ ψ : AmbientIsotopy, ∀ x w, ‖w‖ ≤ r → ψ.toFun 1 (G 0 x w) = G 1 x w := by
  let P : Icc (0 : ℝ) 1 → Prop := fun u =>
    ∃ ψ : AmbientIsotopy, ∀ x w, ‖w‖ ≤ r → ψ.toFun 1 (G 0 x w) = G u x w
  have hP : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun u => ?_
    obtain ⟨X, K, hK, hX, hX0, hout, hXg⟩ := exists_tubeField hG hper hr hrR (hemb u u.2)
    have hfd : ∀ v y, fderiv ℝ (fun z => X (v, z)) y =
        (fderiv ℝ X (v, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun v y =>
      ((hX.differentiable (by simp) (v, y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right v y)).fderiv
    have hev : ∀ᶠ v in 𝓝 (u : ℝ), ∀ y ∈ K, ‖fderiv ℝ (fun z => X (v, z)) y‖₊ < 1 / 2 := by
      refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun p : ℝ × E => ‖fderiv ℝ (fun z => X (p.1, z)) p.2‖₊ := by
        simp_rw [hfd]
        exact ((hX.continuous_fderiv (by simp)).clm_comp continuous_const).nnnorm
      have h0 : fderiv ℝ (fun z => X ((u : ℝ), z)) y = 0 := by simp [hX0]
      exact hc.continuousAt.eventually (gt_mem_nhds (by simp [h0]))
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with v hv
    have hsmall : ∀ y, ‖fderiv ℝ (fun z => X ((v : ℝ), z)) y‖₊ ≤ 1 / 2 := fun y => by
      by_cases hy : y ∈ K
      · exact (hv y hy).le
      · have he : (fun z => X ((v : ℝ), z)) =ᶠ[𝓝 y] fun _ => (0 : E) := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz using hout v z hz
        simp [he.fderiv_eq]
    obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_small
      (hX.comp (contDiff_const.prodMk contDiff_id)) hsmall
    have hψ' : ∀ x w, ‖w‖ ≤ r → ψ.toFun 1 (G u x w) = G v x w := fun x w hw => by
      rw [hψ]
      simp [hXg v x w hw]
    refine propext ⟨fun ⟨φ, hφ⟩ => ⟨φ.trans ψ.symm, fun x w hw => ?_⟩,
      fun ⟨φ, hφ⟩ => ⟨φ.trans ψ, fun x w hw => ?_⟩⟩
    · show ψ.invFun 1 (φ.toFun 1 _) = _
      rw [hφ x w hw, ← hψ' x w hw, ψ.left_inv]
    · show ψ.toFun 1 (φ.toFun 1 _) = _
      rw [hφ x w hw, hψ' x w hw]
  have hpre : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  exact (hP.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩).mp ⟨.refl, fun _ _ _ => rfl⟩

end Canon
