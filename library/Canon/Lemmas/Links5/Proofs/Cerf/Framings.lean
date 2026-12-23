/-
Tubes with one core and one framing direction are isotopic.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.FramedCores

/-!
# Tubes with the same framed cores

The core of a tube and the direction into which the tube pushes it off determine the tube up to
isotopy and reflections of the normal plane which fix this direction.

## Main results

* `Links5.Cerf.exists_areIsotopicTubes_of_framing`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {h : M → ℝ} {m : ℕ}

/-- A tube which sends points of its positive half-line close to the core to the half-planes of
another tube with the same core pushes the core off to the side of this tube. -/
theorem isFramed_of_frequently (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T T' : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (hT' : IsTubeSystem {x | h x = 0} T') {i : Fin m}
    (hcore : ∀ t, T' i (t, 0) = T i (t, 0)) {t : ℝ}
    (hframe : ∃ᶠ u : ℝ in 𝓝[>] 0, ∃ s x : ℝ, 0 ≤ x ∧ T' i (t, u) = T i (s, x)) :
    IsFramed (T i) t (frameVec (T' i) t) := by
  obtain ⟨Γ, r, hr, hΓs, -, hΓ0, hΓ⟩ := exists_tube_coordinates hh hreg hT hT' hcore
  have hTD := mfderiv_tube_eq (hT.contMDiff i) hΓs hr hΓ0 hΓ t
  set D : ℝ × ℂ →L[ℝ] ℝ × ℂ := fderiv ℝ Γ (t, 0)
  have hD : HasFDerivAt Γ D (t, 0) := (hΓs.differentiable (by simp) _).hasFDerivAt
  have hDi : Injective D := Injective.of_comp (hTD ▸ hT'.mfderiv_injective i (t, 0))
  rw [show frameVec (T' i) t = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (t, 0) (D (0, 1)) from
    congrFun hTD (0, 1), isFramed_mfderiv_iff (hT.mfderiv_injective i (t, 0))]
  have h1 : HasDerivAt (fun u : ℝ => ((t, (u : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
    (hasDerivAt_const _ t).prodMk Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ => (Γ (t, u)).2) (D (0, 1)).2 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun q => (Γ q).2)
      (l' := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp D) 0 (by simpa using hD.snd) h1
  have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).mono_left
    (nhdsWithin_mono (0 : ℝ) fun (u : ℝ) (hu : u ∈ Ioi 0) => (ne_of_gt hu : u ≠ 0))
  have hcl : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hfr : ∃ᶠ u : ℝ in 𝓝[>] 0, slope (fun u : ℝ => (Γ (t, u)).2) 0 u ∈
      {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
    refine (hframe.and_eventually (Ioo_mem_nhdsGT hr)).mono fun u hu => ?_
    obtain ⟨⟨s, x, hx, e⟩, hu⟩ := hu
    rw [← hΓ t u (by simpa [abs_of_pos hu.1] using hu.2)] at e
    obtain ⟨-, e2, -⟩ := hT.injective i i (Γ (t, u)).1 s (Γ (t, u)).2 x e
    have h7 : slope (fun u : ℝ => (Γ (t, u)).2) 0 u = ((u⁻¹ * x : ℝ) : ℂ) := by
      simp [slope, e2, hΓ0]
    rw [h7]
    exact ⟨by simpa using mul_nonneg (inv_pos.2 hu.1).le hx, Complex.ofReal_im _⟩
  obtain ⟨h4, h5⟩ := hcl.mem_of_frequently_of_tendsto hfr h3
  refine ⟨lt_of_le_of_ne h4 fun h0 => ?_, h5⟩
  have h7 : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))
  have h8 : D (1, 0) = (1, 0) := (hD.comp_hasDerivAt t h7).unique
    (h7.congr_of_eventuallyEq (Eventually.of_forall hΓ0))
  have h6 : D (0, 1) = D ((D (0, 1)).1, 0) := by
    rw [show (((D (0, 1)).1, 0) : ℝ × ℂ) = (D (0, 1)).1 • (1, 0) by simp, map_smul, h8]
    exact Prod.ext (by simp) (by simpa using Complex.ext h0.symm h5)
  simpa using congrArg Prod.snd (hDi h6)

/-- **Tubes with one core and one framing direction are isotopic**, up to reflections of the normal
plane. -/
theorem exists_areIsotopicTubes_of_framing [T2Space M] (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T T' : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (hT' : IsTubeSystem {x | h x = 0} T')
    (hcore : ∀ i t, T' i (t, 0) = T i (t, 0))
    (hframe : ∀ i t, ∃ᶠ u : ℝ in 𝓝[>] 0, ∃ s x : ℝ, 0 ≤ x ∧ T' i (t, u) = T i (s, x)) :
    ∃ σ : Fin m → Bool,
      AreIsotopicTubes {x | h x = 0} T' fun i p => T i (p.1, reflection (σ i) p.2) :=
  exists_areIsotopicTubes_of_isFramed hh hreg hT hT' hcore fun i t =>
    isFramed_of_frequently hh hreg hT hT' (hcore i) (hframe i t)

end Links5.Cerf
