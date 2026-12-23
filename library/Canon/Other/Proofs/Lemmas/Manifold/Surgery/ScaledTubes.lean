import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CollarFields
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantModB
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Tubes with scaled radius

Multiplying the radius of the tubes and of the new solid tori of a surgery by one positive factor
gives the same surgery, with the same framings and senses, the same fixed fields in the collars
and, for a factor at most one, the same adapted fields, so the same charges.

## Main definitions

* `Canon.tubeScale`

## Main results

* `Canon.Link.IsSurgeryGluing.scale`, `Canon.Link.HasTubeFramings.scale`
* `Canon.Link.IsChargeField.scale`, `Canon.Link.HasCharge.scale`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function

namespace Canon

/-- The coordinates of a tube with the radius multiplied by `c`. -/
def tubeScale (c : ℝ) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℂ)

variable {c : ℝ}

@[simp]
theorem tubeScale_apply (c : ℝ) (p : ℝ × ℂ) : tubeScale c p = (p.1, c • p.2) := rfl

theorem norm_tubeScale_snd (hc : 0 ≤ c) (p : ℝ × ℂ) : ‖(tubeScale c p).2‖ = c * ‖p.2‖ := by
  simp [abs_of_nonneg hc]

theorem tubeScale_mul_unitPoint (c r t u : ℝ) :
    tubeScale c (t, (r : ℂ) * unitPoint u) = (t, ((c * r : ℝ) : ℂ) * unitPoint u) := by
  simp [Complex.real_smul, mul_assoc]

theorem tubeScale_tubeScale_inv (hc : c ≠ 0) (p : ℝ × ℂ) : tubeScale c (tubeScale c⁻¹ p) = p := by
  simp [hc]

theorem injective_tubeScale (hc : c ≠ 0) : Injective (tubeScale c) := fun p q h => by
  simp only [tubeScale_apply, Prod.ext_iff] at h
  exact Prod.ext h.1 (smul_right_injective ℂ hc h.2)

theorem isLocalDiffeomorph_tubeScale (hc : c ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (tubeScale c) := fun p =>
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))).toDiffeomorph.isLocalDiffeomorph p

section Differential

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : ℝ × ℂ → M}

theorem differential_comp_tubeScale {p : ℝ × ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (tubeScale c p)) (v : ℝ × ℂ) :
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f ∘ tubeScale c) p v =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (tubeScale c p) (tubeScale c v) :=
  congrArg (fun T => T v) (hf.hasMFDerivAt.comp p (tubeScale c).hasFDerivAt.hasMFDerivAt).mfderiv

end Differential

theorem IsTubeSystem.scale {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {n : ℕ} {σ : Fin n → ℝ × ℂ → M} (h : IsTubeSystem σ) (hc : c ≠ 0) :
    IsTubeSystem fun i => σ i ∘ tubeScale c where
  isLocalDiffeomorph i p :=
    (isLocalDiffeomorph_tubeScale hc p).comp (hg := h.isLocalDiffeomorph i _)
  periodic i t z := by simp [h.periodic]
  eq_imp i j p q e := by
    obtain ⟨h1, h2, h3⟩ := h.eq_imp _ _ _ _ e
    exact ⟨h1, smul_right_injective ℂ hc h2, h3⟩

namespace Link

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}

theorem IsOpenTubeFamily.fderiv_scale (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    (p v : ℝ × ℂ) :
    fderiv ℝ (τ i ∘ tubeScale c) p v = fderiv ℝ (τ i) (tubeScale c p) (tubeScale c v) :=
  congrArg (fun T => T v)
    (((h.smooth i).differentiable (by simp) _).hasFDerivAt.comp p (tubeScale c).hasFDerivAt).fderiv

theorem IsOpenTubeFamily.scale (h : L.IsOpenTubeFamily τ) (hc : c ≠ 0) :
    L.IsOpenTubeFamily fun i => τ i ∘ tubeScale c where
  smooth i := (h.smooth i).comp (tubeScale c).contDiff
  periodic i t z := by simp [h.periodic]
  deriv_bijective i p := by
    rw [show ⇑(fderiv ℝ (τ i ∘ tubeScale c) p) = fderiv ℝ (τ i) (tubeScale c p) ∘ tubeScale c from
      funext (h.fderiv_scale i p)]
    exact (h.deriv_bijective i _).comp ⟨injective_tubeScale hc,
      fun q => ⟨_, tubeScale_tubeScale_inv hc q⟩⟩
  eq_imp i j p q e := by
    obtain ⟨h1, h2, h3⟩ := h.eq_imp _ _ _ _ e
    exact ⟨h1, smul_right_injective ℂ hc h2, h3⟩
  core i t := by simp [h.core]

theorem HasTubeFramings.scale {f : Fin L.numComponents → ℤ} (h : L.HasTubeFramings τ f)
    (hc : 0 < c) : L.HasTubeFramings (fun i => τ i ∘ tubeScale c) f := by
  refine ⟨h.1.scale hc.ne', fun i => ?_⟩
  obtain ⟨hd, hl⟩ := h.2 i
  have e : (fun t => (τ i ∘ tubeScale c) (t, 1)) = fun t => τ i (t, (c : ℂ)) := by
    simp [Complex.real_smul]
  refine ⟨by simpa [e] using h.1.areDisjointLoops i hc.ne', ?_⟩
  rw [Canon.linkingNumber]
  simp only [e]
  rw [h.1.gaussLinkingIntegral_eq i hc one_pos, Complex.ofReal_one]
  exact hl

theorem IsOpenTubeFamily.tubeSign_scale (h : L.IsOpenTubeFamily τ) (hc : 0 < c)
    (i : Fin L.numComponents) : tubeSign (τ i ∘ tubeScale c) = tubeSign (τ i) := by
  have e0 : tubeScale c (0, 0) = (0, 0) := by simp
  have key : ∀ a b d : (EuclideanSpace ℝ (Fin 3)), tripleProduct a (c • b) (c • d) = c ^ 2 *
      tripleProduct a b d :=
    fun a b d => by simp [tripleProduct, Matrix.det_fin_three]; ring
  have hsnd : ∀ z : ℂ, tubeScale c (0, z) = c • ((0 : ℝ), z) := fun z => by simp
  rw [tubeSign, tubeSign, h.fderiv_scale, h.fderiv_scale, h.fderiv_scale, e0, hsnd, hsnd,
    show tubeScale c (1, 0) = (1, 0) by simp, map_smul, map_smul, key]
  generalize tripleProduct (fderiv ℝ (τ i) (0, 0) (1, 0)) (fderiv ℝ (τ i) (0, 0) (0, 1))
    (fderiv ℝ (τ i) (0, 0) (0, Complex.I)) = T
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · rw [Real.sign_of_neg hT, Real.sign_of_neg (mul_neg_of_pos_of_neg (by positivity) hT)]
  · rw [mul_zero]
  · rw [Real.sign_of_pos hT, Real.sign_of_pos (mul_pos (by positivity) hT)]

/-- The punctured tubes of scaled radius. -/
theorem thinCollar_scale (hc : 0 < c) (r : ℝ) :
    thinCollar (fun i => τ i ∘ tubeScale c) r = thinCollar τ (c * r) := by
  ext x
  constructor
  · rintro ⟨i, p, h0, h1, rfl⟩
    refine ⟨i, tubeScale c p, smul_ne_zero hc.ne' h0, ?_, rfl⟩
    rw [norm_tubeScale_snd hc.le]
    exact mul_lt_mul_of_pos_left h1 hc
  · rintro ⟨i, p, h0, h1, rfl⟩
    refine ⟨i, tubeScale c⁻¹ p, smul_ne_zero (inv_ne_zero hc.ne') h0, ?_, ?_⟩
    · rw [norm_tubeScale_snd (inv_nonneg.2 hc.le), inv_mul_lt_iff₀ hc]
      exact h1
    · exact congrArg (τ i) (tubeScale_tubeScale_inv hc.ne' p)

/-- The fixed field of the collars does not see the scale. -/
theorem IsOpenTubeFamily.collarField_scale (h : L.IsOpenTubeFamily τ) (hc : 0 < c) :
    collarField (fun i => τ i ∘ tubeScale c) = collarField τ := by
  funext x
  by_cases hx : ∃ i p, τ i p = x
  · obtain ⟨i, p, rfl⟩ := hx
    conv_lhs => rw [← tubeScale_tubeScale_inv hc.ne' p]
    refine ((h.scale hc.ne').collarField_apply i (tubeScale c⁻¹ p)).trans ?_
    rw [h.tubeSign_scale hc, h.fderiv_scale, tubeScale_tubeScale_inv hc.ne',
      h.collarField_apply]
    congr 2
    simp [mul_left_comm, hc.ne']
  · push Not at hx
    exact (tubeExtend_of_notMem (F := _) fun i p => hx i _).trans (tubeExtend_of_notMem hx).symm

/-- The chain of a longitude and meridians of scaled tubes is that of the scaled radius. -/
theorem IsOpenTubeFamily.tubeBoundary_scale (h : L.IsOpenTubeFamily τ) (hc : c ≠ 0)
    (i : Fin L.numComponents) (a : Fin L.numComponents → ℤ) (r : ℝ) :
    FieldDegree.tubeBoundary (h.scale hc) i a r = FieldDegree.tubeBoundary h i a (c * r) := by
  simp only [FieldDegree.tubeBoundary, FieldDegree.tubeLongitudeChain,
    FieldDegree.tubeMeridianChain]
  simp [Complex.real_smul, mul_assoc]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Scaling the tubes and the new solid tori alike keeps a surgery gluing. -/
theorem IsSurgeryGluing.scale (g : L.IsSurgeryGluing o τ ψ σ) (hc : 0 < c) :
    L.IsSurgeryGluing o (fun i => τ i ∘ tubeScale c) ψ (fun i => σ i ∘ tubeScale c) where
  tubes := g.tubes.scale hc.ne'
  exterior_localDiffeomorph := g.exterior_localDiffeomorph
  exterior_injective := g.exterior_injective
  exterior_oriented := g.exterior_oriented
  solid_localDiffeomorph i p :=
    (isLocalDiffeomorph_tubeScale hc.ne' p).comp (hg := g.solid_localDiffeomorph i _)
  solid_periodic i t z := by simp [g.solid_periodic]
  gluing i t u r hr := by
    simpa only [comp_apply, tubeScale_mul_unitPoint] using g.gluing i t u _ (mul_pos hc hr)
  core_eq_imp i j s t e := g.core_eq_imp i j s t (by simpa using e)
  core_notMem i t := by simpa using g.core_notMem i t
  cover x := by simpa using g.cover x

/-- An adapted field and its transverse field are adapted to narrower tubes. -/
theorem IsChargeField.scale {v : NonsingularVectorField 3 M} {w : ∀ x : M, TangentSpace (𝓡 3) x}
    {C : Link} (g : L.IsSurgeryGluing o τ ψ σ) (h : L.IsChargeField τ ψ σ v w C) (hc : 0 < c)
    (hc1 : c ≤ 1) :
    L.IsChargeField (fun i => τ i ∘ tubeScale c) ψ (fun i => σ i ∘ tubeScale c) v w C := by
  obtain ⟨hw, hv, hr, hC, hz, hind, htr⟩ := h
  have hlt : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → ‖(tubeScale c p).2‖ < 1 := fun p hp => by
    rw [norm_tubeScale_snd hc.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans_lt hp
  have hd := fun i p v => differential_comp_tubeScale (f := σ i) (c := c) (p := p)
    ((g.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp)) v
  refine ⟨hw, fun i p hp => ?_, fun i p hp => ?_, hC, hz,
    fun q hq => hind q fun i t => by simpa using hq i t, htr⟩
  · refine (hv i _ (hlt p hp)).trans ?_
    rw [g.tubes.tubeSign_scale hc, hd,
      show tubeScale c (1, 0) = (1, 0) by simp]
  · refine (hr i _ (hlt p hp)).trans ?_
    rw [hd]
    rfl

/-- The charges do not see the scale, if it is at most one. -/
theorem HasCharge.scale [ConnectedSpace M] {u : NonsingularVectorField 3 M}
    {k : Fin L.numComponents → ℤ} (h : L.HasCharge o τ ψ σ u k) (hc : 0 < c) (hc1 : c ≤ 1) :
    L.HasCharge o (fun i => τ i ∘ tubeScale c) ψ (fun i => σ i ∘ tubeScale c) u k := by
  obtain ⟨g, v, w, C, hl, huv, hcf, hk⟩ := h
  exact ⟨g.scale hc, v, w, C, hl, huv, hcf.scale g hc hc1, hk⟩

end Link

end Canon

end
