import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Comparison
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Distortion

/-!
# Hyperbolic volume is a topological invariant

Two groups of finite covolume that uniformize the same orientable space, one of them with a cusp
cover, have the same covolume: the lifted homeomorphism carries the cusps along, smoothing gives
equivariant maps with bounded distortion in both directions, and smearing shows that neither
enlarges volume.

## Main results

* `Canon.CuspCover.measure_le`
* `Canon.IsUniformizingGroup.measure_eq_of_cuspCover`
-/

noncomputable section

open MeasureTheory Set Topology Filter
open scoped MatrixGroups ContDiff

namespace Canon

open UpperHalfSpace3

variable {Γ Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {ι : Type*} [Finite ι]
  {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- An isomorphism that carries the cusps of one cover onto those of another does not enlarge
volume. -/
theorem CuspCover.measure_le (C : CuspCover Γ ι) (C' : CuspCover Γ' ι)
    (hΓ : IsUniformizingGroup Γ X) (hΓ' : IsUniformizingGroup Γ' X')
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hlift' : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (θ : Γ ≃* Γ')
    (hθ : ∀ i m n, θ (C.translation i m n) = C'.translation i m n) {D D' : Set UpperHalfSpace3}
    (hD : IsFundamentalDomain Γ D hyperbolicMeasure)
    (hD' : IsFundamentalDomain Γ' D' hyperbolicMeasure) (hDf : hyperbolicMeasure D ≠ ⊤)
    (hD'f : hyperbolicMeasure D' ≠ ⊤) :
    hyperbolicMeasure D' ≤ hyperbolicMeasure D := by
  obtain ⟨f, T, hd, heq, hTC, hT⟩ := C.exists_equivariantMap C' hΓ hlift hlift' θ hθ
  obtain ⟨f', T', hd', heq', -, hT'⟩ := C'.exists_equivariantMap C hΓ' hlift' hlift θ.symm
    fun i m n => by rw [← hθ, MulEquiv.symm_apply_apply]
  have hf := continuous_of_contDiffOn_coneLift (contDiffOn_coneLift hd)
  have hf' := continuous_of_contDiffOn_coneLift (contDiffOn_coneLift hd')
  obtain ⟨R, hR⟩ := C.exists_dist_comp_le C' θ hf hf' heq heq' hT hT'
  obtain ⟨R', hR'⟩ := C'.exists_dist_comp_le C θ.symm hf' hf heq'
    (by simpa using heq) hT' hT
  obtain ⟨hproper, k, hk, hint⟩ := exists_degree_coneLift hf hf' (contDiffOn_coneLift hd)
    (contDiffOn_coneLift hd') (fun p => (hR p).trans (le_max_left R R'))
    fun p => (hR' p).trans (le_max_right R R')
  have := hΓ.countable
  obtain ⟨s, hsm, hs⟩ := hΓ.exists_measurableSet_existsUnique
  have hsD : IsFundamentalDomain Γ s hyperbolicMeasure := .mk' hsm.nullMeasurableSet hs
  have hsf : hyperbolicMeasure s ≠ ⊤ := by rwa [← hD.measure_eq hsD]
  have H : IsSmearable Γ f s :=
    { isFundamentalDomain := hsD
      measurableSet := hsm
      measure_ne_top := hsf
      lift := hlift
      smooth := hd
      equivariant := fun a ha => by
        obtain ⟨b, hb⟩ := hlift' (θ ⟨_, ha⟩)
        exact ⟨b, fun p => (heq ⟨_, ha⟩ p).trans (by rw [Subgroup.smul_def, ← hb]; rfl)⟩
      distortion := C.exists_inFrames_fderiv_le C' hlift hlift' θ hd heq hTC hT }
  obtain ⟨B, hB⟩ := H.exists_abs_liftJacobian_le
  have h := H.abs_setIntegral_liftJacobian_le
  rw [setIntegral_liftJacobian hΓ hΓ' hlift hlift' θ (contDiffOn_coneLift hd) hf heq hB hproper
    hint hsD hD' hsf hD'f, abs_mul, hk, one_mul, abs_of_nonneg ENNReal.toReal_nonneg] at h
  rw [hD.measure_eq hsD]
  exact (ENNReal.toReal_le_toReal hD'f hsf).1 h

/-- Groups of finite covolume that uniformize one orientable space, one of them with a cusp
cover, have the same covolume. -/
theorem IsUniformizingGroup.measure_eq_of_cuspCover (h : IsUniformizingGroup Γ X)
    (h' : IsUniformizingGroup Γ' X) (hX : IsOrientableManifold 3 X) (C : CuspCover Γ ι)
    {D D' : Set UpperHalfSpace3} (hD : IsFundamentalDomain Γ D hyperbolicMeasure)
    (hD' : IsFundamentalDomain Γ' D' hyperbolicMeasure) (hDf : hyperbolicMeasure D ≠ ⊤)
    (hD'f : hyperbolicMeasure D' ≠ ⊤) :
    hyperbolicMeasure D = hyperbolicMeasure D' := by
  have hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1 := fun γ =>
    (h.exists_eq_toIsometryEquiv hX γ.2).imp fun _ e => e.symm
  have hlift' : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1 := fun γ =>
    (h'.exists_eq_toIsometryEquiv hX γ.2).imp fun _ e => e.symm
  obtain ⟨θ, F, hF⟩ := h.exists_mulEquiv_homeomorph h'
  obtain ⟨C', hC'⟩ := C.exists_transfer h' hlift' hD' hD'f θ F hF
  exact le_antisymm
    (C'.measure_le C h' h hlift' hlift θ.symm
      (fun i m n => by rw [← hC', MulEquiv.symm_apply_apply]) hD' hD hD'f hDf)
    (C.measure_le C' h h' hlift hlift' θ hC' hD hD' hDf hD'f)

end Canon

end
