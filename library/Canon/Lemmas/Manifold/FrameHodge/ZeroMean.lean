/-
Functions of mean value zero are divergences.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Functions of mean value zero

On a closed connected three-manifold with a frame every smooth function of mean value zero is the
divergence of a smooth one-form.

## Main result

* `Manifold.FrameHodge.exists_codifferential_eq`: the one-form can be a linear function of its
  divergence.
-/

open Set MeasureTheory Quaternion
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold.FrameHodge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Functions of mean value zero are divergences** of one-forms which depend linearly on them. -/
theorem exists_codifferential_eq (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ R : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] M → Fin 3 → ℝ, ∀ g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R g) ∧ (∫ x, g x ∂frameVolume e = 0 →
        ∀ x, codifferential he (fun i y => R g y i) x = g x) := by
  let D : C^∞⟮I, M; 𝓘(ℝ, ℍ[ℝ]), ℍ[ℝ]⟯ × ℝ →ₗ[ℝ] M → ℝ :=
    { toFun p x := reCoord (signature he p.1 x) + p.2
      map_add' p q := funext fun x => by
        have h1 := signature_add he (p.1.contMDiff.mdifferentiableAt (x := x) (by simp))
          (q.1.contMDiff.mdifferentiableAt (by simp))
        simp only [Prod.fst_add, Prod.snd_add, ContMDiffMap.coe_add, h1, map_add, Pi.add_apply]
        ring
      map_smul' c p := funext fun x => by
        have h1 := signature_smul he c (p.1.contMDiff.mdifferentiableAt (x := x) (by simp))
        simp only [Prod.smul_fst, Prod.smul_snd, ContMDiffMap.coe_smul, h1, map_smul,
          Pi.smul_apply, smul_add, RingHom.id_apply] }
  have hD (g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : ⇑g ∈ LinearMap.range D := by
    obtain ⟨p, q, hp, hq, hSq, h1⟩ := exists_signature_decomposition_smooth he
      (contMDiff_mk_zero g.contMDiff)
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    · refine ⟨(⟨p, hp⟩, reCoord (q x₀)), funext fun x => ?_⟩
      have h2 := eq_of_frameDeriv_eq_zero he ((reCoord.contMDiff.comp hq).mdifferentiable (by simp))
        (frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq).1 x x₀
      have h3 := congrArg reCoord (h1 x)
      rw [map_add, reCoord_mk] at h3
      exact (congrArg _ h2.symm).trans h3
  obtain ⟨R, hR⟩ := Module.projective_lifting_property D.rangeRestrict
    (LinearMap.codRestrict D.range ContMDiffMap.coeFnLinearMap hD) D.surjective_rangeRestrict
  refine ⟨imCoords.toLinearMap.compLeft M ∘ₗ ContMDiffMap.coeFnLinearMap ∘ₗ .fst ℝ _ ℝ ∘ₗ R,
    fun g => ⟨imCoords.contMDiff.comp (R g).1.contMDiff, fun h0 x => ?_⟩⟩
  have h1 (x : M) : reCoord (signature he (R g).1 x) + (R g).2 = g x :=
    congrFun (congrArg Subtype.val (LinearMap.congr_fun hR g)) x
  have h2 := eq_zero_of_integral_inner_self he (d := fun _ => mk (R g).2 0) continuous_const ?_ x
  · have h3 := congrArg reCoord h2
    rw [reCoord_mk, map_zero] at h3
    rw [← h1, h3, add_zero, reCoord_signature he ((R g).1.contMDiff.mdifferentiableAt (by simp))]
    rfl
  · have h3 := integral_inner_signature he (contMDiff_const (c := mk (R g).2 0)) (R g).1.contMDiff
    have h4 (x : M) : signature he (fun _ => mk (R g).2 0) x = 0 := by
      rw [signature_mk_zero he mdifferentiableAt_const, ← mk_coord 0]
      simp [frameDeriv_constant]
    have h5 := integral_sub (integrable_inner_of_continuous he
      (continuous_const (y := mk (R g).2 0)) (contMDiff_mk_zero g.contMDiff).continuous)
      (integrable_inner_of_continuous he (continuous_const (y := mk (R g).2 0))
        (contMDiff_signature he (R g).1.contMDiff).continuous)
    simp only [h3, h4, inner_zero_left, integral_zero, sub_zero, inner_mk, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, integral_const_mul, h0] at h5
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans h5
    simp only [inner_eq_coord, reCoord_mk, imCoord_mk, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, ← h1]
    ring

end Manifold.FrameHodge
