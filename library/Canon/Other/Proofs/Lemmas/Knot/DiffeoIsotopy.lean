import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Analysis.AlexanderFamily
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Topology.MatrixPath
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Orientation-preserving diffeomorphisms of space are ambient isotopies

A diffeomorphism of `ℝ³` fixing the origin with derivative the identity there is shrunk to the
identity by the Alexander family `x ↦ t⁻¹ Φ (t x)`, which the lemma of Hadamard makes smooth at
`t = 0`. A linear map of positive determinant is reached from the identity by a smooth path of
invertible maps. So every diffeomorphism with positive Jacobian determinant at the origin is the
end of an ambient isotopy, and isotopies of links may be given by diffeomorphisms.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter MeasureTheory

namespace Canon

namespace AmbientIsotopy

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The end of the translation isotopy. -/
lemma translation_toFun_one (v x : E) : (translation v).toFun 1 x = x + v := by
  simp [translation]

/-- A smooth path of invertible linear maps from the identity. -/
def IsLinearlyReached (A : E →L[ℝ] E) : Prop :=
  ∃ γ : ℝ → E →L[ℝ] E, ContDiff ℝ ∞ γ ∧ (∀ t, IsUnit (γ t)) ∧ γ 0 = 1 ∧ γ 1 = A

/-- The identity is reached by the constant path. -/
lemma isLinearlyReached_one : IsLinearlyReached 1 :=
  ⟨fun _ => 1, contDiff_const, fun _ => isUnit_one, rfl, rfl⟩

/-- Multiplication by a map at distance less than one from the identity keeps a map reached. -/
lemma IsLinearlyReached.mul_near {A B : E →L[ℝ] E} (hA : IsLinearlyReached A)
    (hB : ‖B - 1‖ < 1) : IsLinearlyReached (A * B) := by
  obtain ⟨γ, hγ, hu, h0, h1⟩ := hA
  refine ⟨fun t => γ t * (1 + Real.smoothTransition t • (B - 1)),
    hγ.mul (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)),
    fun t => (hu t).mul ?_, by simp [h0, Real.smoothTransition.zero, zero_smul ℝ (B - 1)],
    by simp [h1]⟩
  have : ‖-(Real.smoothTransition t • (B - 1))‖ < 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (Real.smoothTransition.le_one t)) hB
  simpa using isUnit_one_sub_of_norm_lt_one this

/-- A linear map of positive determinant is reached from the identity. -/
lemma isLinearlyReached_of_det_pos {A : E →L[ℝ] E} (hA : 0 < A.det) :
    IsLinearlyReached A := by
  set φ := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) with hφ
  obtain ⟨M, rfl⟩ := φ.surjective A
  have hdet : ∀ N : Matrix (Fin 3) (Fin 3) ℝ, (φ N).det = N.det := fun N => by
    rw [ContinuousLinearMap.det, hφ, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  change 0 < (φ M).det at hA
  change IsLinearlyReached (φ M)
  rw [hdet] at hA
  obtain ⟨p, hp⟩ := (joinedIn_det_ne_zero_one hA).symm
  have hcont : Continuous fun t => φ (p t) :=
    (LinearMap.continuous_of_finiteDimensional
      (φ.toAlgEquiv.toLinearEquiv.toLinearMap)).comp p.continuous
  have hu : ∀ t, IsUnit (φ (p t)) := fun t =>
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hp t))).map φ
  have hlc : IsLocallyConstant fun t => IsLinearlyReached (φ (p t)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨u, hu'⟩ := hu t
    have h1 : Tendsto (fun s => ‖(↑u⁻¹ : E →L[ℝ] E) * φ (p s) - 1‖) (𝓝 t) (𝓝 0) := by
      have := ((continuous_const.mul hcont).sub continuous_const).norm.tendsto t
        (f := fun s => ‖(↑u⁻¹ : E →L[ℝ] E) * φ (p s) - 1‖)
      simpa [← hu'] using this
    have h2 : Tendsto (fun s => ‖Ring.inverse (φ (p s)) * φ (p t) - 1‖) (𝓝 t) (𝓝 0) := by
      have hc : ContinuousAt (fun s => ‖Ring.inverse (φ (p s)) * φ (p t) - 1‖) t := by
        have := NormedRing.inverse_continuousAt u
        rw [hu'] at this
        exact (((ContinuousAt.comp (f := fun s => φ (p s)) this hcont.continuousAt).mul
          continuousAt_const).sub continuousAt_const).norm
      simpa [ContinuousAt, Ring.inverse_mul_cancel _ (hu t)] using hc
    filter_upwards [h1.eventually (gt_mem_nhds one_pos), h2.eventually (gt_mem_nhds one_pos)]
      with s hs hs'
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have := h.mul_near hs'
      rwa [← mul_assoc, Ring.mul_inverse_cancel _ (hu s), one_mul] at this
    · have := h.mul_near hs
      rwa [← mul_assoc, ← hu', u.mul_inv, one_mul] at this
  have := hlc.apply_eq_of_preconnectedSpace 0 1
  simp only [p.source, p.target, map_one] at this
  exact this ▸ isLinearlyReached_one

/-- A reached linear map is the end of an ambient isotopy. -/
lemma IsLinearlyReached.exists_ambientIsotopy {A : E →L[ℝ] E} (hA : IsLinearlyReached A) :
    ∃ ψ : AmbientIsotopy, ∀ x, ψ.toFun 1 x = A x := by
  obtain ⟨γ, hγ, hu, h0, h1⟩ := hA
  have hi : ContDiff ℝ ∞ fun t => Ring.inverse (γ t) := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    obtain ⟨u, hu'⟩ := hu t
    have := contDiffAt_ringInverse ℝ u (n := ∞)
    rw [hu'] at this
    exact this.comp t hγ.contDiffAt
  refine ⟨⟨fun t x => γ t x, fun t x => Ring.inverse (γ t) x,
    (hγ.comp contDiff_fst).clm_apply contDiff_snd, (hi.comp contDiff_fst).clm_apply contDiff_snd,
    fun t x => ?_, fun t x => ?_, fun x => by simp [h0]⟩, fun x => by simp [h1]⟩
  · show (Ring.inverse (γ t) * γ t) x = x
    rw [Ring.inverse_mul_cancel _ (hu t)]; rfl
  · show (γ t * Ring.inverse (γ t)) x = x
    rw [Ring.mul_inverse_cancel _ (hu t)]; rfl

/-- A diffeomorphism fixing the origin with derivative the identity there is the end of an
ambient isotopy. -/
lemma exists_eq_of_fderiv_eq_one {Φ Ψ : E → E} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hl : Function.LeftInverse Ψ Φ) (hr : Function.RightInverse Ψ Φ) (h0 : Φ 0 = 0)
    (h1 : fderiv ℝ Φ 0 = 1) : ∃ ψ : AmbientIsotopy, ∀ x, ψ.toFun 1 x = Φ x := by
  have hΨ0 : Ψ 0 = 0 := by simpa [h0] using hl 0
  have hΨ1 : fderiv ℝ Ψ 0 = 1 := by
    have hc := ((hΨ.differentiable (by simp) (Φ 0)).hasFDerivAt.comp 0
      (hΦ.differentiable (by simp) 0).hasFDerivAt).fderiv
    rw [show Ψ ∘ Φ = id from funext hl, fderiv_id, h0, h1] at hc
    exact hc.symm
  refine ⟨⟨alexanderFamily Φ, alexanderFamily Ψ, contDiff_alexanderFamily hΦ,
    contDiff_alexanderFamily hΨ, alexanderFamily_leftInverse hΦ hΨ h0 hΨ0 h1 hΨ1 hl,
    alexanderFamily_leftInverse hΨ hΦ hΨ0 h0 hΨ1 h1 hr, alexanderFamily_zero h1⟩, fun x => ?_⟩
  simpa using smul_alexanderFamily hΦ h0 1 x

/-- A diffeomorphism of space with positive Jacobian determinant at the origin is the end of an
ambient isotopy. -/
theorem exists_eq_of_det_pos {Φ Ψ : E → E} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hl : Function.LeftInverse Ψ Φ) (hr : Function.RightInverse Ψ Φ)
    (hdet : 0 < (fderiv ℝ Φ 0).det) : ∃ ψ : AmbientIsotopy, ∀ x, ψ.toFun 1 x = Φ x := by
  set A := fderiv ℝ Φ 0
  obtain ⟨l, hlA⟩ := (isLinearlyReached_of_det_pos hdet).exists_ambientIsotopy
  set B := fderiv ℝ Ψ (Φ 0)
  have hBA : B * A = 1 := by
    have hc := ((hΨ.differentiable (by simp) (Φ 0)).hasFDerivAt.comp 0
      (hΦ.differentiable (by simp) 0).hasFDerivAt).fderiv
    rw [show Ψ ∘ Φ = id from funext hl, fderiv_id] at hc
    exact hc.symm
  have hAB : A * B = 1 := by
    have hc := ((hΦ.differentiable (by simp) (Ψ (Φ 0))).hasFDerivAt.comp (Φ 0)
      (hΨ.differentiable (by simp) (Φ 0)).hasFDerivAt).fderiv
    rw [show Φ ∘ Ψ = id from funext hr, fderiv_id, hl 0] at hc
    exact hc.symm
  have hAB' : ∀ x, A (B x) = x := fun x => by simpa using congrArg (· x) hAB
  have hBA' : ∀ x, B (A x) = x := fun x => by simpa using congrArg (· x) hBA
  obtain ⟨ψ, hψ⟩ := exists_eq_of_fderiv_eq_one (Φ := fun x => B (Φ x - Φ 0))
    (Ψ := fun y => Ψ (A y + Φ 0)) (B.contDiff.comp (hΦ.sub contDiff_const))
    (hΨ.comp (A.contDiff.add contDiff_const)) (fun x => by simp [hAB', hl x])
    (fun y => by simp [hr _, hBA']) (by simp) (by
      have h : HasFDerivAt (fun x => B (Φ x - Φ 0)) (B * A) 0 :=
        B.hasFDerivAt.comp 0 ((hΦ.differentiable (by simp) 0).hasFDerivAt.sub_const _)
      rw [h.fderiv, hBA])
  refine ⟨(ψ.trans l).trans (translation (Φ 0)), fun x => ?_⟩
  show (translation (Φ 0)).toFun 1 (l.toFun 1 (ψ.toFun 1 x)) = Φ x
  rw [translation_toFun_one, hlA, hψ, hAB', sub_add_cancel]

end AmbientIsotopy

namespace Link

/-- Links that correspond under a diffeomorphism of space of positive Jacobian determinant at the
origin are isotopic. -/
theorem isIsotopic_of_diffeomorphism {L L' : Link}
    {Φ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiff ℝ ∞ Φ)
    (hΨ : ContDiff ℝ ∞ Ψ) (hl : Function.LeftInverse Ψ Φ) (hr : Function.RightInverse Ψ Φ)
    (hdet : 0 < (fderiv ℝ Φ 0).det) (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (h : Fin L.numComponents → CircleReparam)
    (H : ∀ i t, Φ (L.curve i t) = L'.curve (e i) ((h i).toFun t)) : L.IsIsotopic L' := by
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eq_of_det_pos hΦ hΨ hl hr hdet
  exact ⟨e, ψ, h, fun i t => (hψ _).trans (H i t)⟩

end Link

end Canon
