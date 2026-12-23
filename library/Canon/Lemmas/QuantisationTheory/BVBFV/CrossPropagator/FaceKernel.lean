/-
Flat kernels smooth up to the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermKernel

/-!
# Flat kernels up to the face

A flat kernel of the seam which is differentiable wherever the direction is not zero, vanishes on
horizontal velocities over horizontal directions and is even on motions equal to zero is one up to
the face.  The germ of the image charge at radius zero is such a kernel.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.IsFaceKernel`: these kernels.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.isFaceKernel_germFlat`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set AngularForm
open scoped ContDiff
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ}

section Universal

variable {g : Coord N → ℝ} {ε : ℝ} {A : Coord (n + 1) →L[ℝ] Coord N}
  (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) (hA : A ∈ immersive)
include hg hε

/-- The universal Thom form is smooth. -/
theorem contDiff_universalThom : ContDiff ℝ ∞ (universalThom g A) :=
  contDiffOn_univ.1 (contDiffOn_integral (μ := (volume : Measure (Coord N)))
    (f := universalIntegrand g A) (R := fun u => 2 * ‖A‖ + ε + ‖u‖) isOpen_univ
    (contDiff_universalIntegrand hg).contDiffOn (by fun_prop)
    fun u _ x hx => norm_le_of_universalIntegrand_ne_zero hε hx)

include hA

/-- The universal form of a flat edge is smooth off the normal space. -/
theorem contDiffOn_universalEdge :
    ContDiffOn ℝ ∞ (universalEdge g A) {u | rangeProj A u ≠ 0} := by
  have hO : IsOpen {p : ℝ × Coord N | rangeProj A p.2 ≠ 0} :=
    isOpen_ne.preimage ((rangeProj A).continuous.comp continuous_snd)
  have h := contDiffOn_radialValue (E := Coord N →L[ℝ] Coord (n + 1))
    (Φ := fun p : ℝ × Coord N => universalThom g A p.2) (O' := univ)
    (B := fun p => ε / ‖rangeProj A p.2‖)
    ((contDiff_universalThom hg hε).comp contDiff_snd).contDiffOn hO (fun p _ ρ => mem_univ _)
    (continuousOn_const.div ((rangeProj A).continuous.comp continuous_snd).norm.continuousOn
      fun p hp => norm_ne_zero_iff.2 hp)
    fun p hp ρ hρ => universalThom_smul_eq_zero hA hε
      (((div_lt_iff₀ (norm_pos_iff.2 hp)).1 hρ).trans_le
        (mul_le_mul_of_nonneg_right (le_abs_self ρ) (norm_nonneg _)))
  exact h.comp (f := fun u : Coord N => ((0 : ℝ), ((0 : ℝ), u)))
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
    fun u hu => ⟨mem_univ _, hu⟩

end Universal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **A flat kernel up to the face**: differentiable off zero, zero on horizontal velocities over
horizontal directions, and even on motions equal to zero. -/
structure IsFaceKernel
    (F : EuclideanSpace ℝ (Fin (n + 1)) → (X × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ) :
    Prop extends IsFlatKernel F where
  contDiffOn : ContDiffOn ℝ 1 F {θ | θ ≠ 0}
  face : ∀ θ : EuclideanSpace ℝ (Fin (n + 1)), θ ≠ 0 → θ 0 = 0 →
    ∀ ξ : Fin n → X × EuclideanSpace ℝ (Fin (n + 1)), (∀ i, (ξ i).2 0 = 0) → F θ ξ = 0
  even : ∀ (θ : EuclideanSpace ℝ (Fin (n + 1))) (w : Fin n → EuclideanSpace ℝ (Fin (n + 1))),
    F (-mirror θ) (fun i => (0, mirror (w i))) = F θ fun i => (0, w i)

variable
  {F F' : EuclideanSpace ℝ (Fin (n + 1)) → (X × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

/-- Multiples of flat kernels up to the face are such kernels. -/
theorem IsFaceKernel.const_smul (hF : IsFaceKernel F) (c : ℝ) :
    IsFaceKernel fun θ => c • F θ where
  homogeneous a θ ha hθ ξ := congrArg (c * ·) (hF.homogeneous a θ ha hθ ξ)
  radial θ hθ ξ a := congrArg (c * ·) (hF.radial θ hθ ξ a)
  contDiffOn := hF.contDiffOn.const_smul c
  face θ hθ h0 ξ hξ := by simp [hF.face θ hθ h0 ξ hξ]
  even θ w := congrArg (c * ·) (hF.even θ w)

section Germ

variable {g : Coord N → ℝ} {ε : ℝ} {A : Coord (n + 1) →L[ℝ] Coord N}
  (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) (hA : A ∈ immersive)
include hg hε hA

-- instance search on forms of pairs of linear maps is slow
set_option synthInstance.maxHeartbeats 80000 in
/-- **The germ of the image charge is a flat kernel up to the face.** -/
theorem isFaceKernel_germFlat : IsFaceKernel (germFlat g A ((-1) ^ (n + 1))) := by
  have hedge : ContDiffOn ℝ ∞ (fun θ : Coord (n + 1) => universalPolar g A θ) {θ | θ ≠ 0} :=
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (((contDiffOn_universalEdge hg hε hA).comp A.contDiff.contDiffOn
        fun θ hθ => rangeProj_map_ne_zero hA hθ).prodMk contDiffOn_const)
  have hsym : ContDiffOn ℝ ∞ (symmetricPolar g A ((-1) ^ (n + 1))) {θ | θ ≠ 0} :=
    (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hedge.comp contDiff_neg.contDiffOn fun θ hθ => neg_ne_zero.2 hθ).prodMk
        contDiffOn_const)).add (hedge.const_smul _)
  refine { toIsFlatKernel := isFlatKernel_germFlat hg hε hA, contDiffOn := ?_, face := ?_,
           even := germFlat_neg_mirror }
  · exact (hsym.sub (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hsym.comp mirror.contDiff.contDiffOn fun θ (hθ : θ ≠ 0) (h0 : mirror θ = 0) => hθ (by
        rw [← mirror_mirror θ, h0, map_zero])).prodMk contDiffOn_const))).of_le (by simp)
  · intro θ _ h0 ξ hξ
    rw [germFlat_apply, mirror_eq_self h0,
      show (fun i => ((ξ i).1, mirror (ξ i).2)) = ξ from
        funext fun i => Prod.ext rfl (mirror_eq_self (hξ i)), sub_self]

end Germ

end QuantisationTheory.BVBFV.CrossPropagator

end
