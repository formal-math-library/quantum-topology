/-
The number of points of a limit in a disc.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.NearFibres
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyForm

/-!
# The number of points in a disc

The zeros of a sequence of spinors tend to a holomorphic curve. If this has no points on the
boundary of a disc in a surface, the integrals of the two-forms of the spinors over the disc, and
over nearby discs, are in the end the number of its points in the disc.

## Main result

* `SeibergWitten.HeegaardPlug.PathSequence.exists_eventually_discDensity_eq`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o} {D : ℝ}
  [TopologicalSpace S] [ChartedSpace ℂ S] {Φ : ℂ × S → ℝ × M} {N : ℂ → S → ℕ∞}
  {κ : OpenPartialHomeomorph S ℂ} {ζ w₀ : ℂ} {r : ℝ}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Holomorphic coordinates are smooth. -/
theorem IsBoxAt.exists_contMDiffOn {w : ℂ} (h : P.IsBoxAt Φ (ζ, κ.symm w))
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hw : w ∈ κ.target) : ∃ V, IsOpen V ∧ (ζ, w) ∈ V ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x => Φ (x.1, κ.symm x.2)) V := by
  obtain ⟨V, hV, hwV, -, hB⟩ := h.exists_isBox hκ (κ.map_target hw)
  obtain ⟨n, hn⟩ := hB.exists
  exact ⟨V, hV, κ.right_inv hw ▸ hwV, hn.contMDiffOn⟩

/-- **The number of points of a limit in a disc** is in the end the integral of the two-forms over
the disc, and over nearby discs, for all smooth coordinates. -/
theorem exists_eventually_discDensity_eq_of_contMDiffOn
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hr : 0 < r) (hw : closedBall w₀ r ⊆ κ.target)
    (hP : ∀ w ∈ closedBall w₀ r, P.IsSteadyAt D (Φ (ζ, κ.symm w)).2)
    (hΦ : ∀ w ∈ closedBall w₀ r, ∃ V, IsOpen V ∧ (ζ, w) ∈ V ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x => Φ (x.1, κ.symm x.2)) V)
    (hN : ∀ w ∈ closedBall w₀ r, P.TendstoAt Φ N (ζ, κ.symm w))
    (h0 : ∀ w ∈ sphere w₀ r, N ζ (κ.symm w) = 0) :
    (∀ w ∈ closedBall w₀ r, N ζ (κ.symm w) ≠ ⊤) ∧ ∃ Q : Finset ℂ,
      (∀ w, w ∈ Q ↔ w ∈ ball w₀ r ∧ N ζ (κ.symm w) ≠ 0) ∧ ∀ᶠ z in atTop ×ˢ 𝓝 ζ, ∫ w in ball 0 1,
        discDensity (P.form z.1) (fun w => Φ (z.2, κ.symm (w₀ + r * w))) w =
          ∑ w ∈ Q, ((N ζ (κ.symm w)).toNat : ℝ) := by
  let Ψ (x : ℂ × ℂ) : ℝ × M := Φ (x.1, κ.symm x.2)
  -- coordinates near the disc
  choose! V hV hwV hΨ using hΦ
  have h2 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Ψ (⋃ w ∈ closedBall w₀ r, V w) := by
    intro x hx
    obtain ⟨w, h, hx⟩ := mem_iUnion₂.1 hx
    exact ((hΨ w h).contMDiffAt ((hV w h).mem_nhds hx)).contMDiffWithinAt
  have hVo : IsOpen (⋃ w ∈ closedBall w₀ r, V w) := isOpen_biUnion hV
  obtain ⟨D', n₀, O, hO, hAO⟩ := exists_isSteadyOn (P := P) (D := D)
    (A := (fun w => (Ψ (ζ, w)).2) '' closedBall w₀ r)
    ((isCompact_closedBall w₀ r).image_of_continuousOn ((h2.continuousOn.snd).comp
      (f := fun w => (ζ, w)) (by fun_prop) fun w h => mem_iUnion₂.2 ⟨w, h, hwV w h⟩))
    (forall_mem_image.2 hP)
  set W := (⋃ w ∈ closedBall w₀ r, V w) ∩ (fun x => (Ψ x).2) ⁻¹' O
  have hW : IsOpen W := h2.continuousOn.snd.isOpen_inter_preimage hVo hO.isOpen
  have hwW (w : ℂ) (h : w ∈ closedBall w₀ r) : (ζ, w) ∈ W :=
    ⟨mem_iUnion₂.2 ⟨w, h, hwV w h⟩, hAO ⟨w, h, rfl⟩⟩
  obtain ⟨hN', Q, hQ, h3⟩ := exists_eventually_prod_setIntegral_eq_sum (x := ζ) (w := w₀) (r := r)
    (Z := fun n => Ψ ⁻¹' P.smallSet n) (τ := fun n => boxForm Ψ (P.form n))
    (N := fun w => N ζ (κ.symm w)) hW (by
      filter_upwards [hO.eventually_form_eq_zero] with n hn
      refine ⟨(hn.2 Ψ W hW (h2.mono inter_subset_left) fun x hx => hx.2).1,
        (hn.2 Ψ W hW (h2.mono inter_subset_left) fun x hx => hx.2).2, fun x hx => ?_⟩
      rw [boxForm, hn.1 _ hx.1.2 hx.2]
      rfl) (fun w h => by
      obtain ⟨V, f, hV, hwV, -, hf, hfN⟩ := (hN w h).exists_tendstoZeros hκ (κ.map_target (hw h))
      exact ⟨V ∩ W, inter_subset_right, f, hV.inter hW, ⟨κ.right_inv (hw h) ▸ hwV, hwW w h⟩,
        hf.mono inter_subset_left, fun v hv => hfN _ hv.1⟩) h0
  refine ⟨hN', Q, hQ, ?_⟩
  have h4 : ∀ᶠ x in 𝓝 ζ, ∀ w ∈ closedBall w₀ r, (x, w) ∈ W :=
    (isCompact_closedBall w₀ r).eventually_forall_of_forall_eventually fun w h =>
      hW.mem_nhds (hwW w h)
  filter_upwards [h3, tendsto_snd.eventually h4] with z h3 h4
  rw [← h3]
  let G (v : ℂ) : ℝ := boxForm Ψ (P.form z.1) (z.2, v) ![(0, 1), (0, I)]
  have h5 (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : discDensity (P.form z.1)
      (fun w => Φ (z.2, κ.symm (w₀ + r * w))) w = r ^ 2 * G (w₀ + r • w) := by
    have h8 : HasFDerivAt (fun w : ℂ => (z.2, w₀ + r * w))
        (r • ContinuousLinearMap.inr ℝ ℂ ℂ) w := by
      refine ((hasFDerivAt_const z.2 w).prodMk (((hasFDerivAt_id (𝕜 := ℝ) w).const_mul
        (r : ℂ)).const_add w₀)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    have h9 : w₀ + r * w ∈ closedBall w₀ r := by
      rw [mem_closedBall, dist_self_add_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_ball_zero_iff.1 hw).le
    refine (discDensity_comp (Φ := Ψ) (Ψ := fun w => (z.2, w₀ + r * w))
      ((h2.contMDiffAt (hVo.mem_nhds (h4 _ h9).1)).of_le (by simp)) h8.differentiableAt).trans ?_
    rw [h8.fderiv, smul_apply, smul_apply, apply_smul_pair, real_smul]
    rfl
  have h6 := Measure.setIntegral_comp_smul_of_pos volume (fun w => G (w₀ + w)) (ball (0 : ℂ) 1) hr
  have h7 := (measurePreserving_add_left volume w₀).setIntegral_preimage_emb
    (measurableEmbedding_addLeft w₀) G (ball w₀ r)
  rw [preimage_add_ball, sub_self] at h7
  rw [smul_unitBall_of_pos hr, Complex.finrank_real_complex, h7, smul_eq_mul] at h6
  rw [setIntegral_congr_fun measurableSet_ball h5, integral_const_mul, h6,
    mul_inv_cancel_left₀ (by positivity)]

/-- **The number of points of a limit in a disc** is in the end the integral of the two-forms over
the disc, and over nearby discs. -/
theorem exists_eventually_discDensity_eq (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hr : 0 < r)
    (hw : closedBall w₀ r ⊆ κ.target)
    (hP : ∀ w ∈ closedBall w₀ r, P.IsSteadyAt D (Φ (ζ, κ.symm w)).2)
    (hΦ : ∀ w ∈ closedBall w₀ r, P.IsBoxAt Φ (ζ, κ.symm w))
    (hN : ∀ w ∈ closedBall w₀ r, P.TendstoAt Φ N (ζ, κ.symm w))
    (h0 : ∀ w ∈ sphere w₀ r, N ζ (κ.symm w) = 0) :
    (∀ w ∈ closedBall w₀ r, N ζ (κ.symm w) ≠ ⊤) ∧ ∃ Q : Finset ℂ,
      (∀ w, w ∈ Q ↔ w ∈ ball w₀ r ∧ N ζ (κ.symm w) ≠ 0) ∧ ∀ᶠ z in atTop ×ˢ 𝓝 ζ, ∫ w in ball 0 1,
        discDensity (P.form z.1) (fun w => Φ (z.2, κ.symm (w₀ + r * w))) w =
          ∑ w ∈ Q, ((N ζ (κ.symm w)).toNat : ℝ) :=
  exists_eventually_discDensity_eq_of_contMDiffOn hκ hr hw hP
    (fun w h => (hΦ w h).exists_contMDiffOn hκ (hw h)) hN h0

end SeibergWitten.HeegaardPlug.PathSequence
