/-
The surface of a holomorphic disc near the axes of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBarrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryCurve

/-!
# The surface of a disc near the axes of the handles

The surface of a holomorphic disc arrives at the axes of the handles, and near them it is the
cylinder over the axes. The axes are trajectories, so it is a holomorphic curve.

## Main results

* `SeibergWitten.HeegaardPlug.Handle.hasFDerivAt_dotProduct_self`: the length of the field.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_mfderiv_axis`: the axes are trajectories.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.isCurveAt_axis`: the surface is holomorphic.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The speed along the ray is at most one. -/
theorem IsRayProfile.length_le_one {l : ℝ} {k m : ℝ → ℝ} (h : IsRayProfile l k m) (t : ℝ) :
    k t ≤ 1 := by
  have h1 : Monotone k := monotone_of_deriv_nonneg (h.contDiff_length.differentiable (by simp))
    fun t => (h.deriv_mem_Icc t).1
  exact (h1 (le_max_left t (l - 1))).trans_eq (h.eq_of_le _ (le_max_right _ _)).1

/-- Where the speed along the ray is one, the field of a handle has length one, to second order. -/
theorem Handle.hasFDerivAt_dotProduct_self {w d : ℝ} (H : Handle w d) {r : ℝ} (hr : 0 < r)
    (hk : H.speed r = 1) :
    H.field (spacePoint (r, 0)) ⬝ᵥ H.field (spacePoint (r, 0)) = 1 ∧
      HasFDerivAt (𝕜 := ℝ) (fun p : EuclideanSpace ℝ (Fin 3) => H.field p ⬝ᵥ H.field p) 0
        (spacePoint (r, 0)) := by
  obtain h0 | h0 := lt_or_ge r H.tubeLength
  · have h1 : ∀ᶠ p in 𝓝 (spacePoint ((r : ℂ), 0)), H.field p ⬝ᵥ H.field p = H.speed (p 0) ^ 2 +
        ((H.rate (p 0) - deriv H.speed (p 0)) * p 1) ^ 2 + (H.rate (p 0) * p 2) ^ 2 := by
      have h2 : ∀ᶠ p in 𝓝 (spacePoint ((r : ℂ), 0)),
          p 0 ∈ Ioo 0 H.tubeLength ∧ |p 1| < H.tubeWidth ∧ |p 2| < H.tubeWidth := by
        have hc (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := by fun_prop
        have ha (i : Fin 3) (hi : i ≠ 0) :
            ∀ᶠ p : EuclideanSpace ℝ (Fin 3) in 𝓝 (spacePoint ((r : ℂ), 0)), |p i| < H.tubeWidth :=
          ((hc i).abs.tendsto' _ 0 (by fin_cases i <;> simp_all [spacePoint])).eventually
            (eventually_lt_nhds H.tubeWidth_pos)
        exact (((hc 0).tendsto' _ r (by simp [spacePoint])).eventually
          (isOpen_Ioo.mem_nhds ⟨hr, h0⟩)).and ((ha 1 (by simp)).and (ha 2 (by simp)))
      filter_upwards [h2] with p hp
      have h3 : spacePoint (⟨p 0, p 1⟩, p 2) = p := by
        ext i
        fin_cases i <;> simp [spacePoint]
      have h4 := H.isFlatRay.field_apply (⟨p 0, p 1⟩, p 2) (.inr hp)
      rw [h3] at h4
      rw [h4]
      simp
      ring
    have h2 : HasDerivAt H.speed 0 r := by
      have h2 : deriv H.speed r = 0 := IsLocalMax.deriv_eq_zero
        (.of_forall fun t => hk ▸ H.isRayProfile.length_le_one t)
      exact h2 ▸ (H.isRayProfile.contDiff_length.differentiable (by simp) r).hasDerivAt
    have hp (i : Fin 3) : HasFDerivAt (𝕜 := ℝ) (fun p : EuclideanSpace ℝ (Fin 3) => p i)
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (spacePoint (r, 0)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have hsq {f : EuclideanSpace ℝ (Fin 3) → ℝ} {f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
        (hf : HasFDerivAt f f' (spacePoint ((r : ℂ), 0)))
        (h0 : f (spacePoint ((r : ℂ), 0)) = 0 ∨ f' = 0) :
        HasFDerivAt (fun p => f p ^ 2) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (spacePoint ((r : ℂ), 0)) := by
      exact (hf.pow 2).congr_fderiv (by obtain h0 | h0 := h0 <;> simp [h0])
    have hr0 : (spacePoint ((r : ℂ), 0)) 0 = r := by simp [spacePoint]
    have h3 : HasFDerivAt (𝕜 := ℝ) (fun p : EuclideanSpace ℝ (Fin 3) => H.speed (p 0)) 0
        (spacePoint (r, 0)) := by
      exact (HasDerivAt.comp_hasFDerivAt (spacePoint ((r : ℂ), 0)) (hr0.symm ▸ h2)
        (hp 0)).congr_fderiv (by simp)
    have h4 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
        (H.rate (p 0) - deriv H.speed (p 0)) * p 1) (spacePoint (r, 0)) := by
      have h4 : Differentiable ℝ fun t => H.rate t - deriv H.speed t :=
        (H.isRayProfile.contDiff_rate.sub
          (contDiff_infty_iff_deriv.1 H.isRayProfile.contDiff_length).2).differentiable (by simp)
      exact ((h4 _).comp _ (hp 0).differentiableAt).mul (hp 1).differentiableAt
    have h5 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) => H.rate (p 0) * p 2)
        (spacePoint (r, 0)) :=
      ((H.isRayProfile.contDiff_rate.differentiable (by simp) _).comp _
        (hp 0).differentiableAt).mul (hp 2).differentiableAt
    refine ⟨?_, HasFDerivAt.congr_of_eventuallyEq ?_ h1⟩
    · rw [h1.self_of_nhds]
      simp [spacePoint, hk]
    · exact (((hsq h3 (.inr rfl)).add (hsq h4.hasFDerivAt (.inl (by simp [spacePoint])))).add
        (hsq h5.hasFDerivAt (.inl (by simp [spacePoint])))).congr_fderiv (by simp)
  · have h1 := H.eventually_dotProduct_self r (by linarith)
    exact ⟨h1.self_of_nhds, (hasFDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq h1⟩

namespace AlignedField

/-- On the axis of a handle, where the speed is one, the field has length one, to second order. -/
theorem hasMFDerivAt_dotProduct_self_axis (N : AlignedField F A H P ν ε δ μ B)
    (j : Fin g ⊕ Fin g) {r : ℝ} (hr : 0 < r) (hk : H.speed r = 1)
    (hrB : spacePoint ((r : ℂ), 0) ∈ (N.handle j).source) :
    let x := N.handle j (spacePoint (r, 0))
    N.field x ⬝ᵥ N.field x = 1 ∧
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => N.field x ⬝ᵥ N.field x) x 0 := by
  intro x
  obtain ⟨h1, h2⟩ := H.hasFDerivAt_dotProduct_self hr hk
  have hx : (N.handle j).symm x = spacePoint (r, 0) := (N.handle j).left_inv hrB
  have h3 : (fun x => N.field x ⬝ᵥ N.field x) =ᶠ[𝓝 x]
      fun x => H.field ((N.handle j).symm x) ⬝ᵥ H.field ((N.handle j).symm x) := by
    filter_upwards [(N.handle j).open_target.mem_nhds ((N.handle j).map_source hrB)] with x hx
    have h2 := (N.isScaled j).field_apply _ ((N.isScaled j).source_eq ▸ (N.handle j).map_target hx)
    rw [(N.handle j).right_inv hx] at h2
    rw [h2, smul_dotProduct, dotProduct_smul]
    obtain h3 | h3 := zeroSign_eq j <;> simp [h3]
  refine ⟨h3.self_of_nhds.trans (by simp only [hx, h1]), ?_⟩
  have h4 := (((N.isScaled j).isSmoothChart.contMDiffOn_symm.contMDiffAt
    ((N.handle j).open_target.mem_nhds ((N.handle j).map_source hrB))).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h5 := HasMFDerivAt.comp x (hx.symm ▸ h2.hasMFDerivAt) h4
  exact HasMFDerivAt.congr_of_eventuallyEq h5 h3

/-- The axis of a handle is a trajectory. -/
theorem exists_mfderiv_axis (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (j : Fin g ⊕ Fin g)
    {r : ℝ} (hr : 0 < r) (hrB : spacePoint ((r : ℂ), 0) ∈ (N.handle j).source) :
    let γ (r : ℝ) : M := N.handle j (spacePoint (r, 0))
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ r ∧ ∃ k : ℝ, k ≠ 0 ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ r (1 : ℝ) = k • N.vector (N.field (γ r)) (γ r) := by
  intro γ
  let p := spacePoint ((r : ℂ), 0)
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (N.handle j) p :=
    (N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt ((N.handle j).open_source.mem_nhds hrB)
  have h2 (r : ℝ) : spacePoint ((r : ℂ), 0) = r • EuclideanSpace.single 0 (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [spacePoint]
  have h3 : HasFDerivAt (fun r : ℝ => spacePoint ((r : ℂ), 0))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) r := by
    simp_rw [h2]
    exact (hasFDerivAt_id r).smul_const _
  have h4 : ContDiff ℝ ∞ fun r : ℝ => spacePoint ((r : ℂ), 0) := by
    simp_rw [h2]
    exact contDiff_id.smul contDiff_const
  refine ⟨h1.comp r h4.contMDiff.contMDiffAt, ?_⟩
  obtain ⟨k, hk, h5⟩ := H.axis r hr
  have h6 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp r h3.hasMFDerivAt
  let E : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
  have hp : p ∈ ball 0 B := (N.isScaled j).source_eq ▸ hrB
  have h7 (a : Fin 3 → ℝ) : E (H.vector a p) = μ • N.vector a (N.handle j p) := by
    have h8 : H.vector a p = ∑ k, a k • (show EuclideanSpace ℝ (Fin 3) from H.frame k p) := rfl
    rw [h8, map_sum, ExactField.vector, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_comm μ]
    exact congrArg (a k • ·) ((N.isScaled j).mfderiv_frame p hp k)
  have h8 : zeroSign j ≠ 0 ∧ zeroSign j * zeroSign j = 1 := by
    obtain h8 | h8 := zeroSign_eq j <;> simp [h8]
  refine ⟨zeroSign j * μ / k, div_ne_zero (mul_ne_zero h8.1 hμ.ne') hk.ne', ?_⟩
  have h9 : k • E (EuclideanSpace.single 0 1) = μ • N.vector (H.field p) (N.handle j p) := by
    rw [← map_smul, ← h7]
    exact congrArg E h5.symm
  have h10 : N.vector (N.field (γ r)) (γ r) =
      zeroSign j • N.vector (H.field p) (N.handle j p) := by
    rw [show γ r = N.handle j p from rfl, (N.isScaled j).field_apply p hp]
    simp [ExactField.vector, smul_smul, Finset.smul_sum]
  rw [h10, smul_smul, mul_comm, ← mul_div_assoc, ← mul_assoc, h8.2, one_mul, div_eq_inv_mul,
    mul_smul, ← h9]
  exact (congrArg (fun A => A (1 : ℝ)) h6.mfderiv).trans ((congrArg E (one_smul ℝ _)).trans
    (inv_smul_smul₀ hk.ne' (E (EuclideanSpace.single 0 1))).symm)

namespace IsGuided

variable {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V) [T2Space M]

include h

omit [T2Space M] in
/-- In the handles the surface of a disc consists of the axes. -/
theorem exists_eq_axis_of_mem_surface (hμ : 0 < μ) (hB : H.radius 0 < B) (hℓ : 0 < ℓ) (hd : 0 ≤ d)
    (hε : 0 < ε) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedBall 0 (H.radius 0)) {s : ℝ}
    (hs : (s, N.handle j p) ∈ N.surface q ξ) : ∃ r ∈ Icc 0 (H.radius 0), spacePoint (r, 0) = p := by
  have hps : closedBall 0 (H.radius 0) ⊆ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ closedBall_subset_ball hB
  have h1 (i : Fin g ⊕ Fin g) {p' : ℂ × ℝ} (hp' : p' ∈ lineDomain δ μ (-δ) (N.delay i)) :
      N.line i p' ≠ N.handle j p := fun h1 => by
    obtain rfl | hij := eq_or_ne i j
    · exact N.line_notMem i p' hp' ⟨p, hp, h1.symm⟩
    · exact disjoint_left.1 (N.disjoint hij) (.inr ⟨p', hp', rfl⟩)
        (h1 ▸ .inl ((N.handle j).map_source (hps hp)))
  obtain (⟨ζ, hζ, p', hp', hpc, h2⟩ | ⟨i, t, ht, h2⟩) | ⟨i, r, hr, h2⟩ := hs
  · by_cases h3 : ζ.re = ε ∨ ζ.re = 1 - ε
    · obtain ⟨i, hi⟩ := h.exists_line_eq_edge hμ hℓ hd hp' h3
      exact absurd (congrArg Prod.snd (hi.symm.trans h2))
        (h1 i (h.curve_mem i hμ _ ⟨le_rfl, N.delay_pos hμ hd i⟩).2)
    · have h4 : F.page (p', 2 - ζ.re) = N.handle j p := congrArg Prod.snd h2
      push Not at h3
      have h5 := lt_of_le_of_ne hζ.1 h3.1.symm
      have h6 := lt_of_le_of_ne hζ.2 h3.2
      refine absurd (N.handle_subset j ((N.handle j).map_source (hps hp))) (h4 ▸ hF _
        (PlugField.mem_page_source_of_mem_Ioo hpc ⟨?_, ?_⟩) ⟨?_, ?_⟩) <;> dsimp only <;> linarith
  · exact absurd h2 (h1 i (h.curve_mem i hμ _ ht).2)
  · have h2 : N.handle i (spacePoint (r, 0)) = N.handle j p := h2
    have h3 := hB.trans_le' hr.2
    have h4 := N.axis_mem_source i (abs_lt.2 ⟨by linarith [hr.1, hr.2], h3⟩)
    obtain rfl | hij := eq_or_ne i j
    · exact ⟨r, hr, (N.handle i).injOn h4 (hps hp) h2⟩
    · exact absurd (.inl ((N.handle j).map_source (hps hp))) (disjoint_left.1 (N.disjoint hij)
        (.inl (h2 ▸ (N.handle i).map_source h4)))

/-- Near the axis of a handle the surface is the cylinder over the axis. -/
theorem eventually_mem_surface_iff_axis (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d)
    (hB : H.radius 1 < B) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) (j : Fin g ⊕ Fin g)
    (s : ℝ) {r : ℝ} (hr : r ∈ Ioc 0 (H.radius 0)) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hρ' : ρ ≤ H.radius 1 - H.radius 0) :
    ∀ᶠ x in 𝓝 (s, N.handle j (spacePoint (r, 0))), x ∈ N.surface q ξ ↔
      ∃ t : ℝ, |t - r| < ρ ∧ N.handle j (spacePoint (t, 0)) = x.2 := by
  have hB0 : H.radius 0 < B := (H.strictMono_radius zero_lt_one).trans hB
  have hs {t : ℝ} (ht : t ∈ Ico 0 B) (i : Fin g ⊕ Fin g) :=
    N.axis_mem_source i (abs_lt.2 ⟨by linarith [ht.1, ht.2], ht.2⟩)
  have hrs := hs ⟨hr.1.le, hr.2.trans_lt hB0⟩ j
  -- the part of the surface before the ends of the necks is closed
  let f (y : ℝ × ℝ) : ℝ × M := (y.1, N.line j (ξ j y, y.2))
  let C : Set (ℝ × ℝ) := Icc (s - 1) (s + 1) ×ˢ Icc 0 (N.delay j - μ)
  have h1 : IsClosed (f '' C) := by
    refine ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun y hy => ?_).isClosed
    have h2 : y.2 ∈ Ico 0 (N.delay j) := ⟨hy.2.1, by linarith [hy.2.2]⟩
    exact (continuousAt_fst.prodMk (ContinuousAt.comp (f := fun y : ℝ × ℝ => (ξ j y, y.2))
      ((N.isLineStrip j).contMDiffAt _ ((h.curve_mem j hμ y.1 h2).2)).continuousAt
        ((h.contDiffAt_curve j y.1 ⟨by linarith [h2.1], h2.2⟩).self_of_nhds.continuousAt.prodMk
          continuousAt_snd))).continuousWithinAt
  have h2 : (s, N.handle j (spacePoint (r, 0))) ∉ f '' C := fun ⟨y, hy, hys⟩ =>
    N.line_ne_axis hB0 ((h.curve_mem j hμ y.1 ⟨hy.2.1, by linarith [hy.2.2]⟩).2)
      ⟨hr.1.le, hr.2⟩ (congrArg Prod.snd hys)
  have h3 : ∀ᶠ x : ℝ × M in 𝓝 (s, N.handle j (spacePoint (r, 0))), |x.1 - s| < 1 :=
    (((continuous_fst.sub continuous_const).abs).tendsto' _ 0 (by simp)).eventually
      (eventually_lt_nhds one_pos)
  have h4 : ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), ∀ t ∈ Ico 0 B,
      N.handle j (spacePoint (t, 0)) = y → |t - r| < ρ := by
    have h4 := (N.handle j).continuousAt_symm ((N.handle j).map_source hrs)
    rw [ContinuousAt, (N.handle j).left_inv hrs] at h4
    have h5 : ∀ᶠ p in 𝓝 (spacePoint ((r : ℂ), 0)), |p 0 - r| < ρ := by
      have h5 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0 - r| := by fun_prop
      exact (h5.tendsto' _ 0 (by simp [spacePoint])).eventually (eventually_lt_nhds hρ)
    filter_upwards [h4.eventually h5] with y hy t ht hty
    rw [← hty, (N.handle j).left_inv (hs ht j)] at hy
    simpa [spacePoint] using hy
  filter_upwards [h1.isOpen_compl.mem_nhds h2, h3, (continuous_snd.tendsto
    (s, N.handle j (spacePoint (r, 0)))).eventually (h4.and ((N.handle j).open_target.mem_nhds
      ((N.handle j).map_source hrs)))] with x e1 e2 ⟨e3, e4⟩
  have hline (i : Fin g ⊕ Fin g) (t : ℝ) (ht : t ∈ Ico 0 (N.delay i))
      (hx : N.line i (ξ i (x.1, t), t) = x.2) :
      ∃ t : ℝ, |t - r| < ρ ∧ N.handle j (spacePoint (t, 0)) = x.2 := by
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (N.disjoint hij) (.inr ⟨_, (h.curve_mem i hμ x.1 ht).2, hx⟩)
        (.inl e4)
    have h5 : N.delay i - μ < t := by
      by_contra h5
      refine e1 ⟨(x.1, t), ⟨?_, ht.1, not_lt.1 h5⟩, Prod.ext rfl hx⟩
      have := abs_lt.1 e2
      constructor <;> simp only <;> linarith
    have h6 : (N.delay i - t) / μ ∈ Ioo 0 1 :=
      ⟨div_pos (by linarith [ht.2]) hμ, by rw [div_lt_one hμ]; linarith⟩
    have h7 := N.line_eq_axis i hμ hB ⟨h5.le, ht.2⟩
    rw [← (h.isGuide i).curve_eq_zero x.1 t ⟨h5.le, ht.2⟩, hx] at h7
    have h8 : H.radius ((N.delay i - t) / μ) ∈ Ico 0 B :=
      ⟨(H.radius_pos h6.1.le).le, (H.strictMono_radius h6.2).trans hB⟩
    exact ⟨_, e3 _ h8 h7.symm, h7.symm⟩
  constructor
  · rintro ((⟨ζ, hζ, p', hp', hpc, rfl⟩ | ⟨i, t, ht, hxi⟩) | ⟨i, t, ht, hxi⟩)
    · by_cases h5 : ζ.re = ε ∨ ζ.re = 1 - ε
      · obtain ⟨i, h6⟩ := h.exists_line_eq_edge hμ hℓ hd hp' h5
        refine hline i 0 ⟨le_rfl, N.delay_pos hμ hd i⟩ ?_
        rw [h6]
      · rw [not_or] at h5
        refine absurd (N.handle_subset j e4)
          (hF _ (PlugField.mem_page_source_of_mem_Ioo hpc ?_) ⟨?_, ?_⟩)
        · constructor <;> linarith [hζ.1, hζ.2, hε.1]
        · linarith [lt_of_le_of_ne hζ.2 h5.2]
        · linarith [lt_of_le_of_ne hζ.1 (Ne.symm h5.1)]
    · exact hline i t ht hxi
    · have h5 : t ∈ Ico 0 B := ⟨ht.1, ht.2.trans_lt hB0⟩
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (N.disjoint hij) (.inl (hxi ▸ (N.handle i).map_source (hs h5 i)))
          (.inl e4)
      exact ⟨t, e3 t h5 hxi, hxi⟩
  · rintro ⟨t, ht, hxt⟩
    have h5 := abs_lt.1 ht
    obtain h6 | h6 := le_or_gt t (H.radius 0)
    · exact .inr ⟨j, t, ⟨by linarith, h6⟩, hxt⟩
    · obtain ⟨t', ht', rfl⟩ := intermediate_value_Ioo zero_le_one
        H.contDiff_radius.continuous.continuousOn ⟨h6, by linarith [hr.2]⟩
      have h7 : μ * (d + 2) < N.delay j := N.lt_delay j
      have h8 : μ * t' ∈ Ioo 0 μ := ⟨mul_pos hμ ht'.1, mul_lt_of_lt_one_right hμ ht'.2⟩
      have h9 : N.delay j - μ * t' ∈ Ico (N.delay j - μ) (N.delay j) :=
        ⟨by linarith [h8.2], by linarith [h8.1]⟩
      refine .inl (.inr ⟨j, N.delay j - μ * t', ⟨by nlinarith [h8.2], h9.2⟩, ?_⟩)
      rw [(h.isGuide j).curve_eq_zero _ _ h9, N.line_eq_axis j hμ hB h9, sub_sub_cancel,
        mul_div_cancel_left₀ _ hμ.ne', hxt]

/-- The surface is holomorphic near the axes of the handles. -/
theorem isCurveAt_axis (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hB : H.radius 1 < B)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (j : Fin g ⊕ Fin g) (s : ℝ) {r : ℝ} (hr : r ∈ Ioc 0 (H.radius 0)) :
    IsCurveAt G (N.surface q ξ) (s, N.handle j (spacePoint (r, 0))) := by
  have hB0 : H.radius 0 < B := (H.strictMono_radius zero_lt_one).trans hB
  have hrs {t : ℝ} (ht : t ∈ Ioo 0 B) :=
    N.axis_mem_source j (abs_lt.2 ⟨by linarith [ht.1, ht.2], ht.2⟩)
  have hrB : r ∈ Ioo 0 B := ⟨hr.1, hr.2.trans_lt hB0⟩
  have hγ : ∀ᶠ t in 𝓝 r, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun r : ℝ => N.handle j (spacePoint (r, 0))) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hrB] with t ht
      using (N.exists_mfderiv_axis hμ j ht.1 (hrs ht)).1
  have hR := sub_pos.2 (H.strictMono_radius zero_lt_one)
  have h1 := h.eventually_field_eq_axis hμ hB0 j ⟨hr.1.le, hr.2⟩
  refine isCurveAt_of_trajectory (x := (s, r)) (γ := fun r : ℝ => N.handle j (spacePoint (r, 0)))
    (lt_min hr.1 hR) hγ (fun h2 => ?_) ?_ fun ρ hρ hρr => h.eventually_mem_surface_iff_axis hμ hℓ
      hd hB hε hF j s hr hρ (hρr.trans (min_le_left _ _)) (hρr.trans (min_le_right _ _))
  · change (G s).field (N.handle j (spacePoint (r, 0))) = 0 at h2
    rw [h1.self_of_nhds s, (N.isScaled j).field_apply _ ((N.isScaled j).source_eq ▸ hrs hrB)] at h2
    have h3 := H.eq_zero ((smul_eq_zero.1 h2).resolve_left fun h3 => by
      obtain h4 | h4 := zeroSign_eq j <;> simp [h4] at h3)
    exact hr.1.ne' (by simpa [spacePoint] using congrArg (fun p => p 0) h3)
  filter_upwards [(continuous_snd.tendsto (s, r)).eventually
    (hγ.self_of_nhds.continuousAt.eventually h1),
    (continuous_snd.tendsto (s, r)).eventually (isOpen_Ioo.mem_nhds hrB)] with y e1 e2
  obtain ⟨k, hk, h2⟩ := (N.exists_mfderiv_axis hμ j e2.1 (hrs e2)).2
  refine ⟨k, hk, ?_⟩
  rw [e1, ExactField.vector, h.frame_eq]
  exact h2

end IsGuided

end AlignedField

end SeibergWitten.HeegaardPlug
