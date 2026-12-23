/-
Degrees of fields of pieces along diffeomorphisms which carry positive frames to each other.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Fields

/-!
# Degrees along a diffeomorphism of pieces

The degree of a field of a datum is an integral for the volume of its frame, so a diffeomorphism
which carries a positive frame to that frame keeps it.

## Main results

* `SeibergWitten.angularForm_comp_eq_pullback`: the angular form of a composite.
* `SeibergWitten.TorsionSide.TorusManifold.degree_pushField_symm`: the degrees agree.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Filter Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {f : N → M}

/-- The angular form of a composite is the pull-back. -/
theorem angularForm_comp_eq_pullback (hf : MDifferentiable I I f) {θ : M → ℂ}
    (hθ : MDifferentiable I 𝓘(ℝ, ℂ) θ) :
    angularForm I (θ ∘ f) = pullback I I f (angularForm I θ) := by
  funext x
  ext v
  have hc : (show E →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) (θ ∘ f) x) =
      (show E →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) θ (f x)).comp
        (show E →L[ℝ] E from mfderiv I I f x) := mfderiv_comp x (hθ _) (hf x)
  show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (f x)) *
      (show E →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) (θ ∘ f) x) (v 0)).im = _
  rw [hc]
  rfl

end SeibergWitten

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {E M : TorusManifold} {F : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier} {n : ℕ}
  {b : Basis (Fin n) ℤ M.H} (d : M.Data b) {e' : Fin 3 → E.Field}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}

/-- **The degree is kept** when a positive frame is carried to the frame of the datum. -/
theorem degree_pushField_symm (hF : ∀ x i, mfderiv (𝓡 3) (𝓡 3) F x (e' i x) = d.frame i (F x))
    (ho : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = E.orientation.toFun x)
    {u : M.Field} (hu : IsEndField d.isFrame d.endField u) {θ : M.carrier → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) :
    IsTuraevClass.degree E.orientation he' (θ ∘ F) (pushField F.symm u) =
      IsTuraevClass.degree M.orientation d.isFrame θ u := by
  obtain ⟨K, hK, hK2⟩ := d.exists_isCompact_direction_two hu
  obtain ⟨hs, h0⟩ := (contMDiff_ne_zero_iff_of_diffeomorph hF (mfderiv_pushField_symm u)).2
    ⟨hu.contMDiff, hu.ne_zero⟩
  have hdir : direction he' (pushField F.symm u) = direction d.isFrame u ∘ F :=
    funext (direction_pushField_symm (he := d.isFrame) hF u)
  have hn := contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero
  rw [degree_eq_integral_of_horizontal E.orientation he' ho he' (hθ.comp F.contMDiff) hs h0
      (F.toHomeomorph.isCompact_preimage.2 hK)
      (fun x hx => by rw [hdir]; exact hK2 _ hx),
    degree_eq_integral_of_horizontal M.orientation d.isFrame d.orientation_eq d.isFrame hθ
      hu.contMDiff hu.ne_zero hK hK2,
    ← (measurePreserving_of_diffeomorph hF).integral_comp F.toHomeomorph.measurableEmbedding]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x => ?_))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Manifold.angularForm_apply_frame, Manifold.angularForm_apply_frame,
    frameDeriv_comp_diffeomorph hF (hθ.mdifferentiableAt (by simp)), hdir]
  simp only [areaComponent, Function.comp_apply,
    frameDeriv_comp_diffeomorph hF (hn.mdifferentiableAt (by simp) (x := F x))]

end SeibergWitten.TorsionSide.TorusManifold

end
