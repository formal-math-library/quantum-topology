/-
Trajectories in the planes of the zeros of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisTrajectory
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OrbitCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledCurve

/-!
# Trajectories in the planes of handles

A handle has an invariant plane through its zero. The trajectories in this plane run away from the
zero, since a function increases along them. They do not meet the axis of the handle, which is a
trajectory, too.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsScaled.mfderiv_comp_symm`: functions of the coordinates.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_notMem_plane`: trajectories leave the planes.
* `SeibergWitten.HeegaardPlug.AlignedField.notMem_axis`: they do not meet the axis.
-/

open Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w d : ℝ}

/-- The derivative of a function of the coordinates along the field, in the scale `μ`. -/
theorem ExactField.IsScaled.mfderiv_comp_symm {N : ExactField o}
    {H : ExactField (Manifold.Orientation.euclidean 3)} {σ μ B : ℝ}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M} (h : N.IsScaled H σ μ B φ)
    (hμ : μ ≠ 0) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Differentiable ℝ f) :
    let g (x : M) : ℝ := f (φ.symm x)
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (φ p) ∧
      (∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p v) = fderiv ℝ f p v) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (φ p) (N.vector (N.field (φ p)) (φ p)) =
          σ / μ * fderiv ℝ f p (H.vector (H.field p) p) := by
  intro g
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (φ p) :=
    (hf _).mdifferentiableAt.comp _ ((h.isSmoothChart.contMDiffOn_symm.contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hp))).mdifferentiableAt (by simp))
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (g ∘ φ) p (fderiv ℝ f p) := by
    refine (hf p).hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hp] with p hp
    simp only [g, Function.comp_apply, φ.left_inv hp]
  have h2 := ((h.isSmoothChart.contMDiffOn.contMDiffAt
    (φ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 (v : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p v) = fderiv ℝ f p v :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
      (hasMFDerivAt_unique (hg.hasMFDerivAt.comp p h2) h1)
  refine ⟨hg, h3, ?_⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (φ p)
  let v : EuclideanSpace ℝ (Fin 3) := N.vector (H.field p) (φ p)
  have h4 : fderiv ℝ f p (H.vector (H.field p) p) = L (μ • v) :=
    (h3 _).symm.trans (congrArg L (h.mfderiv_vector (h.source_eq ▸ hp) (H.field p)))
  have h5 : N.vector (N.field (φ p)) (φ p) = σ • v := by
    rw [h.field_apply p (h.source_eq ▸ hp)]
    exact (Finset.sum_congr rfl fun k _ => smul_assoc σ (H.field p k) (N.frame k (φ p))).trans
      Finset.smul_sum.symm
  rw [h4, map_smul]
  refine (congrArg L h5).trans ((map_smul L σ v).trans ?_)
  simp only [smul_eq_mul]
  field_simp

/-- In the plane `p 2 = 0` a function that increases along the field of a linear zero is least at
this zero. -/
private theorem lt_of_fderiv_pos {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ p, p ≠ 0 → 0 < fderiv ℝ u p !₂[p 0, p 1, -2 * p 2]) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 = 0) (hp0 : p ≠ 0) : u 0 < u p := by
  have h1 (r : ℝ) : HasDerivAt (fun r : ℝ => u (r • p)) (fderiv ℝ u (r • p) p) r :=
    ((hu.differentiable (by simp) (r • p)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).smul_const p)).congr_deriv (by simp)
  have h2 := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (fun r _ => (h1 r).continuousAt.continuousWithinAt) fun r hr => by
      rw [interior_Icc] at hr
      rw [(h1 r).deriv]
      have h3 := h (r • p) (smul_ne_zero hr.1.ne' hp0)
      have h4 : !₂[(r • p) 0, (r • p) 1, -2 * (r • p) 2] = r • p := by
        ext k
        fin_cases k <;> simp [hp]
      rw [h4, map_smul, smul_eq_mul] at h3
      exact (mul_pos_iff_of_pos_left hr.1).1 h3
  simpa using h2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

/-- A trajectory through a point of the plane of a handle that is not the zero leaves all bounded
parts of this plane. -/
theorem exists_notMem_plane (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    (j : Fin g ⊕ Fin g) {R : ℝ} (hR : R < B) {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0)
    (hp0 : p ≠ 0) (hpR : ‖p‖ ≤ R) {γ : ℝ → M} (hγ : N.IsTrajectory γ) (h0 : γ 0 = N.handle j p) :
    ∃ t ≥ 0, γ (zeroSign j * t) ∉ N.handle j '' {p | p 2 = 0 ∧ ‖p‖ ≤ R} := by
  by_contra! h1
  obtain ⟨u, hu, hu0⟩ := H.exists_rise
  let φ := N.handle j
  let c (t : ℝ) : EuclideanSpace ℝ (Fin 3) := φ.symm (γ (zeroSign j * t))
  have hs {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ R) : p ∈ φ.source :=
    (N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 (hp.trans_lt hR)
  have hc {t : ℝ} (ht : 0 ≤ t) : γ (zeroSign j * t) ∈ φ.target ∧ c t 2 = 0 ∧ ‖c t‖ ≤ R := by
    obtain ⟨p, hp, hpt⟩ := h1 t ht
    have h2 : c t = p := (congrArg φ.symm hpt.symm).trans (φ.left_inv (hs hp.2))
    exact ⟨hpt ▸ φ.map_source (hs hp.2), h2 ▸ hp⟩
  have hc0 : c 0 = p := by
    simp only [c, mul_zero, h0]
    exact φ.left_inv (hs hpR)
  -- the function increases along the trajectory
  let D (p : EuclideanSpace ℝ (Fin 3)) : ℝ := fderiv ℝ u p (H.vector (H.field p) p)
  have hD : Continuous D := (H.continuous_mfderiv_vector hu.contMDiff).congr fun p => by
    rw [mfderiv_eq_fderiv]
    rfl
  have hD0 (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ D p := by
    by_cases hp : p = 0
    · have h2 : H.vector (H.field p) p = 0 := by simp [hp, H.field_zero, ExactField.vector]
      exact ((congrArg (fderiv ℝ u p) h2).trans (map_zero (fderiv ℝ u p))).ge
    · exact (hu0 p hp).1.le
  have hf {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => u (c t)) (μ⁻¹ * D (c t)) t := by
    obtain ⟨h2, -, h4⟩ := (N.isScaled j).mfderiv_comp_symm hμ.ne' (φ.map_target (hc ht).1)
      (hu.differentiable (by simp))
    rw [φ.right_inv (hc ht).1] at h2 h4
    have h3 : zeroSign j * zeroSign j = 1 := by obtain i | i := j <;> simp [zeroSign]
    refine (((hγ.hasDerivAt h2).congr_deriv h4).comp t
      ((hasDerivAt_id t).const_mul (zeroSign j))).congr_deriv ?_
    change zeroSign j / μ * D (c t) * (zeroSign j * 1) = _
    rw [div_eq_mul_inv]
    linear_combination μ⁻¹ * D (c t) * h3
  have hle {C : ℝ} (hC : ∀ t, 0 ≤ t → C ≤ μ⁻¹ * D (c t)) {t : ℝ} (ht : 0 ≤ t) :
      C * t ≤ u (c t) - u p := by
    have h2 := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
      (fun t ht => (hf ht).continuousAt.continuousWithinAt) (fun t ht =>
        (hf (interior_subset ht)).differentiableAt.differentiableWithinAt) (C := C) (fun t ht => by
          rw [(hf (interior_subset ht)).deriv]
          exact hC t (interior_subset ht)) 0 (mem_Ici.2 le_rfl) t ht ht
    rwa [sub_zero, hc0] at h2
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 = 0 ∧ ‖q‖ ≤ R ∧ u p ≤ u q}
  have hK : IsCompact K := by
    refine (isCompact_closedBall 0 R).of_isClosed_subset ?_ fun q hq =>
      mem_closedBall_zero_iff.2 hq.2.1
    exact (isClosed_eq (by fun_prop) continuous_const).inter ((isClosed_le continuous_norm
      continuous_const).inter (isClosed_le continuous_const hu.continuous))
  have hcK {t : ℝ} (ht : 0 ≤ t) : c t ∈ K := by
    have h2 := hle (C := 0) (fun t _ => mul_nonneg (inv_nonneg.2 hμ.le) (hD0 _)) ht
    exact ⟨(hc ht).2.1, (hc ht).2.2, by linarith⟩
  have hpK : K.Nonempty := ⟨p, hp, hpR, le_rfl⟩
  obtain ⟨q, hq, hqD⟩ := hK.exists_isMinOn hpK hD.continuousOn
  obtain ⟨q', hq', hqu⟩ := hK.exists_isMaxOn hpK hu.continuous.continuousOn
  have hk : 0 < D q := (hu0 q fun h2 => by
    rw [h2] at hq
    exact (lt_of_fderiv_pos hu (fun p hp => (hu0 p hp).2) hp hp0).not_ge hq.2.2).1
  have ht : 0 ≤ (u q' - u p + 1) * μ / D q :=
    div_nonneg (mul_nonneg (by linarith [hq'.2.2]) hμ.le) hk.le
  have h2 := hle (C := μ⁻¹ * D q) (fun t ht => mul_le_mul_of_nonneg_left (hqD (hcK ht))
    (inv_nonneg.2 hμ.le)) ht
  have h3 : μ⁻¹ * D q * ((u q' - u p + 1) * μ / D q) = u q' - u p + 1 := by
    field_simp
  have h4 : u (c ((u q' - u p + 1) * μ / D q)) ≤ u q' := hqu (hcK ht)
  linarith

/-- The plane of a handle up to a given radius is closed. -/
theorem isClosed_plane [T2Space M] (N : AlignedField F A H P ν ε δ μ B) {R : ℝ} (hR : R < B)
    (j : Fin g ⊕ Fin g) : IsClosed (N.handle j '' {p | p 2 = 0 ∧ ‖p‖ ≤ R}) := by
  refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_ ((N.handle j).continuousOn.mono
    fun p hp => (N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 (hp.2.trans_lt hR)))
  exact (isCompact_closedBall 0 R).of_isClosed_subset ((isClosed_eq (by fun_prop)
    continuous_const).inter (isClosed_le continuous_norm continuous_const))
      fun p hp => mem_closedBall_zero_iff.2 hp.2

/-- A trajectory that begins off the axis of a handle does not meet the axis, as long as it stays
near the zero. -/
theorem notMem_axis [T2Space M] [CompactSpace M] (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    (j : Fin g ⊕ Fin g) {R : ℝ} (hR : R < B) {γ : ℝ → M} (hγ : N.IsTrajectory γ) {σ t : ℝ}
    (h0 : γ 0 ∉ (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 R)
    (h : ∀ r ∈ Icc 0 t, γ (σ * r) ∈ N.handle j '' closedBall 0 R) {r : ℝ} (hr : r ∈ Icc 0 t) :
    γ (σ * r) ∉ (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 R := by
  set Z := (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 R
  have hs {r : ℝ} (hr : r ∈ Ico 0 B) : spacePoint ((r : ℂ), 0) ∈ (N.handle j).source :=
    N.axis_mem_source j (abs_lt.2 ⟨by linarith [hr.1, hr.2], hr.2⟩)
  have hZ : IsClosed Z := (isCompact_Icc.image_of_continuousOn fun r hr =>
    (N.continuousAt_axis j (by
      rw [abs_of_nonneg hr.1]
      exact hr.2.trans_lt hR)).continuousWithinAt).isClosed
  have hc : Continuous fun r => γ (σ * r) := hγ.continuous.comp (continuous_const_mul σ)
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {r | γ (σ * r) ∉ Z})
    (isClosed_of_closure_subset fun u hu => ⟨fun huZ => ?_, ?_⟩) (by simpa using h0)
    (fun u hu => mem_nhdsWithin_of_mem_nhds ((hZ.isOpen_compl.preimage hc).mem_nhds hu.1)) hr
  · obtain ⟨r', hr', hru⟩ := huZ
    have hru : N.handle j (spacePoint (r', 0)) = γ (σ * u) := hru
    obtain h1 | h1 := hr'.1.eq_or_lt
    · -- the zero
      have h2 : spacePoint ((r' : ℂ), 0) = 0 := by
        ext k
        fin_cases k <;> simp [spacePoint, ← h1]
      have h3 : N.IsTrajectory fun _ => γ (σ * u) := isMIntegralCurve_const (by
        rw [← hru, h2, (N.isScaled j).field_apply 0
          (mem_ball_self ((h1.trans_le hr'.2).trans_lt hR)), H.field_zero]
        simp [ExactField.vector])
      refine h0 ⟨r', hr', hru.trans ?_⟩
      simpa using (hγ.eq_of_eq h3 (s := σ * u) (s' := 0) rfl (-(σ * u))).symm
    · have h2 := N.eventually_mem_axis hμ j ⟨h1, hr'.2.trans_lt hR⟩ rfl hγ hru.symm
        (.of_forall fun _ => rfl) (isOpen_Ioo.mem_nhds ⟨h1, hr'.2.trans_lt hR⟩)
      obtain ⟨v, ⟨x, hx, hxv⟩, hvZ, hvt⟩ := (((continuous_const_mul σ).tendsto u).eventually
        h2).and_frequently (mem_closure_iff_frequently.1 hu) |>.exists
      obtain ⟨p, hp, hpv⟩ := h v hvt
      have h3 := (N.handle j).injOn (hs ⟨hx.1.le, hx.2⟩) ((N.isScaled j).source_eq ▸
        closedBall_subset_ball hR hp) (hxv.trans hpv.symm)
      refine hvZ ⟨x, ⟨hx.1.le, ?_⟩, hxv⟩
      have h4 : ‖spacePoint ((x : ℂ), 0)‖ ^ 2 = x ^ 2 := by simp [norm_spacePoint_sq]
      exact (le_of_sq_le_sq h4.ge (norm_nonneg _)).trans (mem_closedBall_zero_iff.1 (h3 ▸ hp))
  · exact closure_minimal inter_subset_right isClosed_Icc hu

end AlignedField

end SeibergWitten.HeegaardPlug
