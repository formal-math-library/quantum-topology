/-
Collars moved by local diffeomorphisms and flipped to a given orientation.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Coordinates
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndExtension

/-!
# Collars in other manifolds and of either orientation

An injective local diffeomorphism carries collars to collars, and adaptedness to a pulled back
frame can be checked downstream.  One of the two flips of the first coordinate makes a collar of
every width positive for a given frame.

## Main results

* `SeibergWitten.Cylinder.IsTorusCollar.comp_injective`: the image collar.
* `SeibergWitten.Cylinder.IsAdaptedFrame.of_comp`: pulled back frames are adapted.
* `SeibergWitten.Cylinder.exists_flip_positive`: the sign.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {Φ : (Fin 3 → ℝ) → N} {L : AddSubgroup (Fin 3 → ℝ)} {ℓ : ℝ} {g : N → M}

/-- An injective local diffeomorphism carries collars to collars. -/
theorem IsTorusCollar.comp_injective (hΦ : IsTorusCollar I' Φ L ℓ)
    (hg : IsLocalDiffeomorph I' I ∞ g) (hinj : Injective g) :
    IsTorusCollar I (g ∘ Φ) L ℓ := by
  refine ⟨hg.contMDiff.comp_contMDiffOn hΦ.contMDiffOn, fun y hy => ?_, hΦ.horizontal,
    fun y hy z hz => hinj.eq_iff.trans (hΦ.eq_iff y hy z hz), hΦ.exists_basis⟩
  rw [mfderiv_comp y ((hg (Φ y)).mdifferentiableAt (by simp))
    ((hΦ.contMDiffAt hy).mdifferentiableAt (by simp))]
  exact ((hg (Φ y)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
    (hΦ.bijective_mfderiv y hy)

/-- A frame which a local diffeomorphism carries to a frame adapted to the image collar is
adapted to the collar. -/
theorem IsAdaptedFrame.of_comp {e : Fin 3 → (x : M) → TangentSpace I x}
    {e' : Fin 3 → (x : N) → TangentSpace I' x} {w : ℝ} {φ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (h : IsAdaptedFrame I (g ∘ Φ) L w e φ) (hΦ : IsTorusCollar I' Φ L w)
    (hg : IsLocalDiffeomorph I' I ∞ g)
    (he : ∀ x j, mfderiv I' I g x (e' j x) = e j (g x)) : IsAdaptedFrame I' Φ L w e' φ := by
  refine ⟨h.angle_across, h.angle_period, fun y hy j => ?_⟩
  set Dg : E →L[ℝ] E := mfderiv I' I g (Φ y) with hDg
  have hinj : Injective Dg := ((hg (Φ y)).mfderivToContinuousLinearEquiv (by simp)).injective
  refine hinj ?_
  have hc := mfderiv_comp y ((hg (Φ y)).mdifferentiableAt (by simp))
    ((hΦ.contMDiffAt hy).mdifferentiableAt (by simp))
  refine ((he (Φ y) j).trans (h.apply_eq y hy j)).trans (Eq.trans ?_ (map_sum Dg _ _).symm)
  refine Finset.sum_congr rfl fun k _ => Eq.trans ?_ (map_smul Dg _ _).symm
  exact congrArg (axisRotation (φ y) j k • ·) (DFunLike.congr_fun hc (Pi.single k 1))

/-- **One flip is positive.**  For a collar of every width one of the two flips of the first
coordinate has positive coordinate fields for a given frame. -/
theorem exists_flip_positive [IsManifold I' ∞ N] [FiniteDimensional ℝ E]
    [BoundarylessManifold I' N] {e : Fin 3 → (x : N) → TangentSpace I' x}
    (he : IsLocalFrameOn I' E ∞ e univ) (hΦ : ∀ ℓ, IsTorusCollar I' Φ L ℓ) :
    ∃ (σ : ℤ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)), (σ = 1 ∨ σ = -1) ∧
      (∀ y, T y = ![σ * y 0, y 1, y 2]) ∧ ∀ y, 0 < (collarMatrix he (Φ ∘ T) y).det := by
  set f : (Fin 3 → ℝ) → ℝ := fun y => (collarMatrix he Φ y).det with hf
  have hne : ∀ y, f y ≠ 0 := fun y =>
    (hΦ _).det_collarMatrix_ne_zero he (mem_slab_abs_add_one y)
  have hc : Continuous f := by
    have h : ∀ a b, Continuous fun y => collarMatrix he Φ y a b := fun a b =>
      continuous_iff_continuousAt.2 fun y =>
        ((hΦ _).contDiffAt_collarMatrix he (mem_slab_abs_add_one y) a b).continuousAt
    simp only [hf, Matrix.det_fin_three]
    fun_prop
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ y, 0 < σ * f y := by
    have hsame : ∀ y z, 0 < f y → 0 < f z := fun y z hy =>
      (hne z).lt_or_gt.resolve_left fun hz => by
        obtain ⟨q, -, hq⟩ := isPreconnected_univ.intermediate_value (mem_univ z) (mem_univ y)
          hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hz.le, hy.le⟩)
        exact hne q hq
    rcases (hne 0).lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, fun y => by
        have := (hne y).lt_or_gt.resolve_right fun hy => h.not_gt (hsame y 0 hy)
        push_cast
        linarith⟩
    · exact ⟨1, Or.inl rfl, fun y => by simpa using hsame 0 y h⟩
  have hσ0 : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨T, hT0, hT1, hT2, hTy, -⟩ := exists_planeEquiv (Pi.single 0 (σ : ℝ)) (Pi.single 1 1)
    (by simp) (by simp) (by simp [hσ0])
  have hT : ∀ y, T y = ![σ * y 0, y 1, y 2] := fun y => by
    conv_lhs => rw [pi_eq_sum_univ' y]
    simp only [Fin.sum_univ_three]
    funext c
    fin_cases c <;> simp [hT0, hT1, hT2, mul_comm]
  refine ⟨σ, T, hσ, hT, fun y => ?_⟩
  have h := (hΦ _).collarMatrix_comp_linear he (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (mem_slab_abs_add_one (T y))
  rw [show collarMatrix he (Φ ∘ T) y = _ from h, Matrix.det_mul]
  refine lt_of_lt_of_eq (hpos (T y)) (congrArg (· * f (T y)) ?_)
  simp [Matrix.det_fin_three, hT]

end SeibergWitten.Cylinder

end
