/-
The lines near the side of a Heegaard plug.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PushedFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Zeros

/-!
# The lines near the side of the plug

Near its side the plug is a part of the ellipsoid, and its lines are those of the ellipsoid.

## Main results

* `SeibergWitten.HeegaardPlug.Plug.exists_of_strip_eq`: the points near the side.
* `SeibergWitten.HeegaardPlug.IsPlugPair.turnsTo_outer`: the quarter turn of the ellipsoid on the
  lines near the side is the one of the surface.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
  {β : OpenPartialHomeomorph (ℂ × ℝ) X}

/-- The shell of the box lies in the part of the ellipsoid that is not replaced. -/
theorem Plug.apply_mem_outer_source (P : Plug o ι a b c μ β) (hβs : cylinder 1 0 3 ⊆ β.source)
    {p : ℂ × ℝ} (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) :
    β p ∈ P.outer.source := by
  rw [P.outer_source]
  rintro ⟨q, hq, hqp⟩
  refine hp.2 (β.injOn (hβs ?_) (hβs hp.1) hqp ▸ hq)
  exact prod_mono (closedBall_subset_closedBall (by norm_num)) (Icc_subset_Icc (by norm_num)
    (by norm_num)) hq

theorem inv_mem_shell {z : ℂ} (hz : 1 < ‖z‖) (hz' : ‖z‖ < 2) {t : ℝ}
    (ht : t ∈ Ioo (5 / 8) (19 / 8)) :
    (z⁻¹, t) ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2) := by
  refine ⟨⟨mem_closedBall_zero_iff.2 ?_, by linarith [ht.1], by linarith [ht.2]⟩, fun h => ?_⟩
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz.le
  · have h1 := mem_closedBall_zero_iff.1 h.1
    rw [norm_inv, one_div] at h1
    exact h1.not_gt (inv_strictAnti₀ (one_pos.trans hz) hz')

section Side

variable [T2Space M] (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β) (hβs : cylinder 1 0 3 ⊆ β.source)
  (hct : closedBall 0 2 ⊆ c.target)

include hβ hβs hct

/-- The lines near the side of the plug run through the surface. -/
theorem Plug.mem_strip_source (P : Plug o ι a b c μ β) {z : ℂ} (hz : 1 < ‖z‖) (hz' : ‖z‖ < 2)
    {t : ℝ} (ht : t ∈ Ioo (5 / 8) (19 / 8)) : (c.symm z, t) ∈ P.strip.source := by
  have h1 : c.symm z ∉ c.symm '' closedBall 0 1 := by
    rintro ⟨w, hw, hw'⟩
    rw [c.symm.injOn (hct (closedBall_subset_closedBall one_le_two hw))
      (hct (mem_closedBall_zero_iff.2 hz'.le)) hw', mem_closedBall_zero_iff] at hw
    exact hw.not_gt hz
  have h2 {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (5 / 8) (19 / 8)) :
      Tendsto (fun t => P.strip (c.symm z, t)) (𝓝 t₀) (𝓝 (P.outer (β (z⁻¹, t₀)))) := by
    have h3 := inv_mem_shell hz hz' ht₀
    have h4 : Tendsto (fun t => P.outer (β (z⁻¹, t))) (𝓝 t₀) (𝓝 (P.outer (β (z⁻¹, t₀)))) :=
      ((P.outer.continuousAt (P.apply_mem_outer_source hβs h3)).comp
        (β.continuousAt (hβs h3.1))).tendsto.comp ((Continuous.prodMk_right _).tendsto t₀)
    refine h4.congr' ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht using (P.strip_outer z hz hz' t ht).symm
  have h3 {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (5 / 8) (19 / 8)) : P.outer (β (z⁻¹, t₀)) ∈ P.outer.target :=
    P.outer.map_source (P.apply_mem_outer_source hβs (inv_mem_shell hz hz' ht₀))
  rw [P.strip_source]
  refine ⟨h1, ht, fun _ i hi => ?_, fun _ i hi => ?_⟩
  · refine P.notMem_outer_target (z := P.lower i 0) (.inl ⟨i, rfl⟩) hβ hβs ?_
    rw [tendsto_nhds_unique ((P.tendsto_lower i _ h1).2 hi) ((h2 (t₀ := 1)
      ⟨by norm_num, by norm_num⟩).mono_left nhdsWithin_le_nhds)]
    exact h3 ⟨by norm_num, by norm_num⟩
  · refine P.notMem_outer_target (z := P.upper i 0) (.inr ⟨i, rfl⟩) hβ hβs ?_
    rw [tendsto_nhds_unique ((P.tendsto_upper i _ h1).2 hi) ((h2 (t₀ := 2)
      ⟨by norm_num, by norm_num⟩).mono_left nhdsWithin_le_nhds)]
    exact h3 ⟨by norm_num, by norm_num⟩

/-- The points near the side of the plug. -/
theorem Plug.exists_of_strip_eq (P : Plug o ι a b c μ β) {q : S × ℝ} (hq : q ∈ P.strip.source)
    {x : X} (hx : x ∈ P.outer.source) (hqx : P.strip q = P.outer x) :
    ∃ z : ℂ, 1 < ‖z‖ ∧ ‖z‖ < 2 ∧ c.symm z = q.1 ∧ β (z⁻¹, q.2) = x := by
  have hc := P.strip_target (P.strip.map_source hq)
  rw [hqx] at hc
  obtain ⟨p, hp, rfl⟩ := P.exists_of_mem_core hx (interior_subset hc)
  have ht : p.2 = q.2 := by rw [← P.time_outer p hp, ← hqx, P.time_strip q hq]
  have hqt : q.2 ∈ Ioo (5 / 8) (19 / 8) := by
    rw [P.strip_source] at hq
    exact hq.2.1
  have h1 : 1 / 2 < ‖p.1‖ := by
    by_contra! h
    refine hp.2 ⟨mem_closedBall_zero_iff.2 h, ?_, ?_⟩ <;> linarith [hqt.1, hqt.2]
  have h2 : ‖p.1‖ < 1 := by
    have hβp := β.continuousAt (hβs hp.1)
    have h2 : cylinder 1 0 3 ∈ 𝓝 p := by
      filter_upwards [β.open_source.mem_nhds (hβs hp.1), hβp (P.outer.open_source.mem_nhds hx),
        ((P.outer.continuousAt hx).comp hβp) (mem_interior_iff_mem_nhds.1 hc)] with r hr hr' hrc
      obtain ⟨r', h, hrr⟩ := P.exists_of_mem_core hr' hrc
      exact β.injOn (hβs h.1) hr hrr ▸ h.1
    have h3 := mem_interior_iff_mem_nhds.2 (prod_mem_nhds_iff.1 h2).1
    rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h3
  have h0 : 0 < ‖p.1‖ := one_half_pos.trans h1
  have h3 : 1 < ‖p.1⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ h0).2 h2
  have h4 : ‖p.1⁻¹‖ < 2 := by
    rw [norm_inv]
    exact (inv_strictAnti₀ one_half_pos h1).trans_eq (by norm_num)
  have h5 : P.strip (c.symm p.1⁻¹, q.2) = P.strip q := by
    rw [P.strip_outer _ h3 h4 _ hqt, inv_inv, hqx, ← ht]
  have h6 := P.strip.injOn (P.mem_strip_source hβ hβs hct h3 h4 hqt) hq h5
  exact ⟨p.1⁻¹, h3, h4, congrArg Prod.fst h6, by rw [inv_inv, ← ht]⟩

end Side

variable [IsManifold (𝓡 3) ∞ X] {o' : Manifold.Orientation (𝓡 3) X} {T s u : ℝ}
  {E : Ellipsoid o' T} {P : Plug o ι a b c μ β}
  {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- On the lines near the one of zero the quarter turn is the one of the plane. -/
theorem Ellipsoid.mfderiv_line_mul_I (E : Ellipsoid o' T) {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) (w : ℂ) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line q (I * w, (0 : ℝ)) =
      E.vector (E.field (E.line q) ⨯₃ E.coord (E.line q)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line q (w, (0 : ℝ)))) (E.line q) := by
  have h0 (w : ℂ) : (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) E.height q.1 w) = 0 := by
    have h1 : E.height =ᶠ[𝓝 q.1] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hq] with w hw using
        E.height_eq_zero w hw
    rw [h1.mfderiv_eq, mfderiv_const]
    rfl
  have h2 := congrArg Prod.snd ((E.isProductAt q).leftMul_apply w)
  rw [ExactField.leftMul_eq] at h2
  simp only [h0, neg_zero, zero_smul, zero_add] at h2
  exact h2.symm

/-- The embedding of the ellipsoid carries quarter turns to quarter turns. -/
theorem IsPlugPair.turnsTo_mfderiv (h : IsPlugPair E P u α η) {x : X} (hx : x ∈ P.outer.source)
    (a : Fin 3 → ℝ) : TurnsTo η (pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame) (P.outer x)
      (mfderiv (𝓡 3) (𝓡 3) P.outer x (E.vector a x))
      (mfderiv (𝓡 3) (𝓡 3) P.outer x (E.vector (E.field x ⨯₃ a) x)) := by
  have h1 (a : Fin 3 → ℝ) : mfderiv (𝓡 3) (𝓡 3) P.outer x (E.vector a x) =
      ∑ k, a k • pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame k (P.outer x) := by
    simp only [pushedFrame_apply hx, ExactField.vector, map_sum, map_smul]
  have h2 : (fun k => η (P.outer x) fun _ =>
      pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame k (P.outer x)) = E.field x := by
    funext k
    rw [pushedFrame_apply hx]
    refine Eq.trans ?_ ((congrArg (fun A => A ![E.frame k x]) (h.coform_outer x hx)).trans
      (ofFrame_apply_frame E.isFrame _ k x))
    rw [pullback_apply]
    refine congrArg (η (P.outer x)) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    rfl
  exact ⟨a, h1 a, by rw [h1, h2]⟩

/-- **On the lines near the side of the plug** the quarter turn of the ellipsoid is the one of the
surface. -/
theorem IsPlugPair.turnsTo_outer [T2Space M] (h : IsPlugPair E P u α η) (hs : 0 < s)
    (hs1 : s < 1 / 8) (hβ : E.IsBox s β) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hct : closedBall 0 2 ⊆ c.target) {q : S × ℝ} (hq : q ∈ P.strip.source) {x : X}
    (hx : x ∈ P.outer.source) (hqx : P.strip q = P.outer x) (w : ℂ) :
    TurnsTo η (pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame) (P.strip q)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (w, (0 : ℝ)))
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (I * w, (0 : ℝ))) := by
  have hβs := hβ.cylinder_subset hs hs1
  obtain ⟨z, hz, hz', hzq, rfl⟩ := P.exists_of_strip_eq hβ.isSmoothChart hβs hct hq hx hqx
  have hqt : q.2 ∈ Ioo (5 / 8) (19 / 8) := by
    rw [P.strip_source] at hq
    exact hq.2.1
  have hzt : z ∈ c.target := hct (mem_closedBall_zero_iff.2 hz'.le)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
  have hqc : q.1 ∈ c.source := hzq ▸ c.map_target hzt
  have hcq : c q.1 = z := by rw [← hzq, c.right_inv hzt]
  let φ (p : S) : ℂ := 1 / 2 + s * (c p)⁻¹
  have hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ q.1 := by
    refine MDifferentiableAt.comp (I' := 𝓘(ℂ)) (g := fun z : ℂ => 1 / 2 + s * z⁻¹) _ ?_
      (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
        (c.open_source.mem_nhds hqc)).mdifferentiableAt (by simp))
    rw [hcq]
    exact (((differentiableAt_inv hz0).const_mul _).const_add _).mdifferentiableAt
  obtain ⟨A, hA⟩ := exists_hasMFDerivAt hφ
  have hf : P.strip =ᶠ[𝓝 q] fun q => P.outer (E.line (φ q.1, q.2)) := by
    have h1 := (c.continuousAt hqc).norm
    rw [ContinuousAt, hcq] at h1
    filter_upwards [continuousAt_fst (c.open_source.mem_nhds hqc),
      continuousAt_fst (h1.eventually_const_lt hz), continuousAt_fst (h1.eventually_lt_const hz'),
      continuousAt_snd (isOpen_Ioo.mem_nhds hqt)] with r hr h2 h3 h4
    have h5 := P.strip_outer _ h2 h3 _ h4
    rw [c.left_inv hr, hβ.apply _ (hβs (inv_mem_shell h2 h3 h4).1)] at h5
    exact h5
  have hy : β (z⁻¹, q.2) = E.line (φ q.1, q.2) := by
    rw [hβ.apply _ (hβs (inv_mem_shell hz hz' hqt).1), ← hcq]
  rw [hy] at hx hqx
  have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (Prod.map φ id) q
      ((A.restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
    have h1 := hA.prodMap (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) q.2)
    rw [hA.mfderiv, mfderiv_id] at h1
    exact h1
  have h2 := (E.contMDiff_line.mdifferentiableAt (by simp) (x := (φ q.1, q.2))).hasMFDerivAt
  have h3 := (P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt hx).hasMFDerivAt
  have h4 := (h3.comp q (h2.comp q h1)).congr_of_eventuallyEq hf
  have h5 : ‖φ q.1‖ < 1 := by
    refine (norm_add_le _ _).trans_lt ?_
    have h5 := norm_scale_lt hs hs1 (inv_mem_shell hz hz' hqt).1
    have h6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hcq]
    linarith
  have h6 := h.turnsTo_mfderiv hx (E.coord _ (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line
    (φ q.1, q.2) (A w, (0 : ℝ))))
  rw [← E.mfderiv_line_mul_I (q := (φ q.1, q.2)) h5, E.vector_coord] at h6
  have h7 : A (I * w) = I * A w := A.map_smul I w
  rw [← h7] at h6
  have h8 {y y' : M} (hy : y = y') {v v' : EuclideanSpace ℝ (Fin 3)}
      (h : TurnsTo η (pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame) y' v v') :
      TurnsTo η (pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame) y v v' := by
    subst hy
    exact h
  rw [h4.mfderiv]
  exact h8 hqx h6

end SeibergWitten.HeegaardPlug
