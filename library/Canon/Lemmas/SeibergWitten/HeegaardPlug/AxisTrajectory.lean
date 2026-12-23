/-
The trajectories of a guided field through the axes of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedAxis
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TangentCurve

/-!
# Trajectories through the axes of the handles

The fields of a family that is guided by a path of divisors are constant near the axes of the
handles. The axes are trajectories of these fields, so a trajectory that meets an axis stays there.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eventually_mem_axis`
-/

open Complex Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

namespace AlignedField

/-- A trajectory that meets the axis of a handle stays there, if its field is the aligned field near
this point. -/
theorem eventually_mem_axis (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (j : Fin g ⊕ Fin g)
    {r : ℝ} (hr : r ∈ Ioo 0 B) (hG : G.frame = N.frame) {γ : ℝ → M} (hγ : G.IsTrajectory γ) {t : ℝ}
    (ht : γ t = N.handle j (spacePoint (r, 0))) (hGN : ∀ᶠ y in 𝓝 (γ t), G.field y = N.field y)
    {E : Set ℝ} (hE : E ∈ 𝓝 r) :
    ∀ᶠ s in 𝓝 t, ∃ r' ∈ E, N.handle j (spacePoint (r', 0)) = γ s := by
  let φ := N.handle j
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (EuclideanSpace.proj 1).smulRight 1 + (EuclideanSpace.proj 2).smulRight I
  have hP (p : EuclideanSpace ℝ (Fin 3)) : P p = ⟨p 1, p 2⟩ := by
    apply Complex.ext <;> simp [P]
  have hs {r : ℝ} (hr : r ∈ Ioo 0 B) : spacePoint ((r : ℂ), 0) ∈ φ.source :=
    N.axis_mem_source j (abs_lt.2 ⟨by linarith [hr.1, hr.2], hr.2⟩)
  have hy : γ t ∈ φ.target := ht ▸ φ.map_source (hs hr)
  -- near the point
  have h1 : ∀ᶠ y in 𝓝 (γ t), y ∈ φ.target ∧ (φ.symm y) 0 ∈ E ∩ Ioo 0 B := by
    have e1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 := by fun_prop
    refine (show ∀ᶠ y in 𝓝 (γ t), y ∈ φ.target from φ.open_target.mem_nhds hy).and
      ((e1.continuousAt.comp (φ.continuousAt_symm hy)).eventually_mem ?_)
    rw [Function.comp_apply, ht, φ.left_inv (hs hr)]
    simpa [spacePoint] using ⟨hE, isOpen_Ioo.mem_nhds hr⟩
  have h2 (y : M) (hy : y ∈ φ.target) (h0 : P (φ.symm y) = 0) :
      φ (spacePoint ((φ.symm y 0 : ℝ), 0)) = y := by
    rw [hP] at h0
    have e1 := congrArg re h0
    have e2 := congrArg im h0
    simp only [zero_re, zero_im] at e1 e2
    refine (congrArg φ ?_).trans (φ.right_inv hy)
    ext k
    fin_cases k <;> simp [spacePoint, e1, e2]
  have hc := (N.isScaled j).isSmoothChart
  have hf {y : M} (hy : y ∈ φ.target) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => P (φ.symm y)) y :=
    P.contDiff.contMDiff.contMDiffAt.comp y
      (hc.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hy))
  have h3 := hγ.eventually_eq_zero (f := fun y => P (φ.symm y)) (t := t) ?_ ?_ ?_ ?_
  · filter_upwards [h3, hγ.continuous.continuousAt.eventually h1] with s h3 h4
      using ⟨_, h4.2.1, h2 _ h4.1 h3⟩
  · filter_upwards [h1] with y hy using hf hy.1
  · intro z
    let p := φ.symm (γ t)
    have e1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) (fun p => P (φ.symm (φ p))) p P := by
      refine (P.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds (φ.map_target hy)] with p hp
      rw [φ.left_inv hp]
    have e2 := ((hc.contMDiffOn.contMDiffAt
      (φ.open_source.mem_nhds (φ.map_target hy))).mdifferentiableAt (by simp)).hasMFDerivAt
    have e3 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => P (φ.symm y)) (φ p) _ :=
      ((hf (φ.map_source (φ.map_target hy))).mdifferentiableAt (by simp)).hasMFDerivAt
    have e4 := hasMFDerivAt_unique (HasMFDerivAt.comp p e3 e2) e1
    rw [φ.right_inv hy] at e4
    refine ⟨mfderiv (𝓡 3) (𝓡 3) φ p (WithLp.toLp 2 ![0, z.re, z.im] : EuclideanSpace ℝ (Fin 3)),
      (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => A (WithLp.toLp 2 ![0, z.re, z.im]))
        e4).trans ?_⟩
    rw [hP]
    exact Complex.ext (by simp) (by simp)
  · rw [ht, φ.left_inv (hs hr), hP]
    simp [spacePoint, Complex.ext_iff]
  · filter_upwards [h1, hGN] with y h4 h5 h6
    obtain ⟨r', hr', rfl⟩ : ∃ r' ∈ Ioo 0 B, N.handle j (spacePoint ((r' : ℝ), 0)) = y :=
      ⟨_, h4.2.2, h2 y h4.1 h6⟩
    obtain ⟨α, hα, e1, k, hk, e2⟩ : ∃ α : ℝ → M, (∀ r : ℝ, N.handle j (spacePoint (r, 0)) = α r) ∧
        ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ α r' ∧ ∃ k : ℝ, k ≠ 0 ∧
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α r' (1 : ℝ) = k • N.vector (N.field (α r')) (α r') :=
      ⟨_, fun _ => rfl, N.exists_mfderiv_axis hμ j hr'.1 (hs hr')⟩
    obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ,
        HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => P (φ.symm y)) (α r') L :=
      ⟨_, ((hf (hα r' ▸ h4.1)).mdifferentiableAt (by simp)).hasMFDerivAt⟩
    have e5 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun r => P (φ.symm (α r))) r' _ :=
      HasMFDerivAt.comp (g := fun y => P (φ.symm y)) r' hL
        (e1.mdifferentiableAt (by simp)).hasMFDerivAt
    have e6 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun r => P (φ.symm (α r))) r' _ :=
      (hasMFDerivAt_const (0 : ℂ) r').congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hr'] with r hr
        rw [← hα, φ.left_inv (hs hr), hP]
        simp [spacePoint, Complex.ext_iff])
    have e7 := congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) (hasMFDerivAt_unique e5 e6)
    have e8 : L (k • (show EuclideanSpace ℝ (Fin 3) from N.vector (N.field (α r')) (α r'))) = 0 :=
      (congrArg L e2).symm.trans e7
    rw [map_smul] at e8
    rw [hα r'] at h5 ⊢
    rw [hL.mfderiv, ExactField.vector, h5, hG]
    exact (smul_eq_zero.1 e8).resolve_left hk

/-- A trajectory that meets the axis of a handle stays there. -/
theorem IsGuided.eventually_mem_axis (h : N.IsGuided K κ ℓ η q (fun _ => G) ξ V)
    (hμ : 0 < μ) (hB : H.radius 0 < B) (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Ioo 0 (H.radius 0))
    {γ : ℝ → M} (hγ : G.IsTrajectory γ) {t : ℝ} (ht : γ t = N.handle j (spacePoint (r, 0))) :
    ∀ᶠ s in 𝓝 t, ∃ r' ∈ Icc 0 (H.radius 0), N.handle j (spacePoint (r', 0)) = γ s :=
  N.eventually_mem_axis hμ j ⟨hr.1, hr.2.trans hB⟩ (h.frame_eq 0) hγ ht
    (ht ▸ (h.eventually_field_eq_axis hμ hB j ⟨hr.1.le, hr.2.le⟩).mono fun _ h => h 0)
      (Icc_mem_nhds hr.1 hr.2)

end AlignedField

end SeibergWitten.HeegaardPlug
