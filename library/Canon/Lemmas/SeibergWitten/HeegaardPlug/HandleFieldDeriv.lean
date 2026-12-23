/-
The derivatives of aligned fields in the handles.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.FrameScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaisedHandle
import Canon.Lemmas.SeibergWitten.VortexSurface.DirectionDeriv

/-!
# The derivatives of the field in a handle

The handles of an aligned field have the scale `μ`. So the covariant derivatives of the field are
those of one handle on `ℝ³`, divided by `μ`. They do not depend on the barriers off these.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsScaled.fieldDeriv_eq`: the derivatives in a scale.
* `SeibergWitten.HeegaardPlug.Handle.exists_norm_fieldDeriv_le`: **bounds in all handles.**
-/

open Manifold Metric Set SeibergWitten.Cylinder SeibergWitten.VortexSurface Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The derivatives of a field in a scale.** -/
theorem ExactField.IsScaled.fieldDeriv_eq {N : ExactField o}
    {H : ExactField (Manifold.Orientation.euclidean 3)} {σ μ B : ℝ}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M} (h : N.IsScaled H σ μ B φ)
    (hμ : μ ≠ 0) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (i : Fin 3) :
    fieldDeriv N.isFrame N.field (φ p) i = (σ / μ) • fieldDeriv H.isFrame H.field p i := by
  have hs := isLocalFrameOn_scaledFrame N.isFrame hμ
  have hj : IsFrameIdentification H.frame (scaledFrame μ N.frame) φ :=
    ⟨h.isSmoothChart.contMDiffOn, h.isSmoothChart.contMDiffOn_symm, fun p hp k =>
      h.mfderiv_frame p (h.source_eq ▸ hp) k⟩
  have hp' : p ∈ φ.source := h.source_eq ▸ hp
  have h1 : frameDeriv N.frame i N.field (φ p) = (σ / μ) • frameDeriv H.frame i H.field p := by
    have h2 := hj.frameDeriv_comp hp' i (N.contMDiff.mdifferentiableAt (by simp))
    have h3 : N.field ∘ φ =ᶠ[𝓝 p] σ • H.field := by
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq using h.field_apply q hq
    have h4 : frameDeriv H.frame i (N.field ∘ φ) p = σ • frameDeriv H.frame i H.field p := by
      rw [frameDeriv, h3.mfderiv_eq, const_smul_mfderiv (H.contMDiff.mdifferentiableAt (by simp))]
      rfl
    rw [frameDeriv_scaledFrame, h4] at h2
    rw [div_eq_inv_mul, mul_smul, h2, inv_smul_smul₀ hμ]
  have h2 (i j k : Fin 3) : frameLeviCivitaCoeff N.isFrame i j k (φ p) =
      μ⁻¹ * frameLeviCivitaCoeff H.isFrame i j k p := by
    have h3 (i j k : Fin 3) : structureFunction H.isFrame i j k p =
        μ * structureFunction N.isFrame i j k (φ p) :=
      (hj.structureFunction_eq (he := hs) hp' i j k).trans
        (structureFunction_scaledFrame hμ i j k _)
    simp only [frameLeviCivitaCoeff, h3]
    field_simp
  rw [fieldDeriv, h1, fieldDeriv, smul_add, h.field_apply p hp]
  congr 1
  funext k
  simp only [h2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A barrier changes the derivatives of the field along the barrier only. -/
theorem Handle.IsRaised.fieldDeriv_eq {w d a b : ℝ} {H H' : Handle w d} (h : H.IsRaised H' a b)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 ∉ Icc a b) (i : Fin 3) :
    fieldDeriv H'.isFrame H'.field p i = fieldDeriv H.isFrame H.field p i := by
  have h0 : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 ∉ Icc a b} :=
    (isClosed_Icc.preimage (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
      q 0)).isOpen_compl
  refine fieldDeriv_congr h0 (fun q hq => ?_) hp i
  have h1 (k : Fin 3) : H'.frame k q = H.frame k q := congrFun (congrFun h.frame_eq k) q
  exact ⟨ExactField.field_eq_of_eventually ((h0.eventually_mem hq).mono h.form_eq) h1, h1⟩

/-- **Bounds for the derivatives of aligned fields** in the handles, off the barriers. -/
theorem Handle.exists_norm_fieldDeriv_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {w d : ℝ}
    (H : Handle w d) (r : ℝ) : ∃ K : ℝ, ∀ {thin : Set (S × ℝ)} {T L : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H' : Handle w d}
      {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
      (N : AlignedField F A H' P ν ε δ μ B) {a₁ b₁ : ℝ}, H.IsRaised H' a₁ b₁ → 0 < μ →
      ∀ (j : Fin g ⊕ Fin g), ∀ p ∈ ball 0 B ∩ closedBall 0 r, p 0 ∉ Icc a₁ b₁ → ∀ i,
        ‖imQ (fieldDeriv N.isFrame N.field (N.handle j p) i)‖ ≤ K / μ := by
  choose K hK using fun i => (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    r).exists_bound_of_continuousOn (imQCLM.continuous.comp
      (continuous_fieldDeriv (he := H.isFrame) H.contMDiff i)).continuousOn
  refine ⟨∑ i, |K i|, ?_⟩
  intro thin T L F A H' P ν ε δ μ B N a₁ b₁ h hμ j p hp hpa i
  have h1 : |zeroSign j| = 1 := by obtain j | j := j <;> simp [zeroSign]
  rw [(N.isScaled j).fieldDeriv_eq hμ.ne' hp.1, h.fieldDeriv_eq hpa, ← imQCLM_apply, map_smul,
    norm_smul, Real.norm_eq_abs, abs_div, h1, abs_of_pos hμ, one_div, div_eq_inv_mul]
  gcongr
  exact (hK i p hp.2).trans ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun i => |K i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))

end SeibergWitten.HeegaardPlug
