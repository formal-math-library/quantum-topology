/-
Tubes squeezed radially into small discs.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# Squeezing a tube

For numbers `S i ≥ 0` the tube `T.squash S` is the tube of the same link whose point `(t, w)` is
the point `(t, w / √(1 + S i |w|²))` of `T`: it keeps the rays of the discs and its `i`-th solid
torus lies in the discs of radius `1 / √(S i)`.

## Main definitions

* `Knot.Tube.squash T S`: the squeezed tube.

## Main results

* `Knot.Tube.squash_preservesOrientation`: squeezing keeps the orientation.
* `Knot.Tube.sphereLinkingNumber_corePair_squash`: in the sphere it keeps the framing.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

/-- A shrunk point lies in the disc of radius `1 / √s`. -/
theorem norm_radialShrink_lt {s r : ℝ} (hr : 0 < r) (hs : r⁻¹ ^ 2 ≤ s) (w : ℂ) :
    ‖radialShrink s w‖ < r := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h := mul_normSq_radialShrink_lt hs0.le w
  rw [Complex.normSq_eq_norm_sq] at h
  refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
  have h1 : r⁻¹ ^ 2 * ‖radialShrink s w‖ ^ 2 < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (by positivity)) h
  rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one] at h1
  exact h1

/-- Shrinking has the identity as derivative at the centre. -/
theorem hasFDerivAt_radialShrink_zero (s : ℝ) :
    HasFDerivAt (radialShrink s) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => 1 + s * Complex.normSq w) 0 :=
    (differentiableAt_const _).add
      ((differentiableAt_const _).mul ((contDiff_normSq.differentiable (by simp)) 0))
  have h2 : (1 : ℝ) + s * Complex.normSq (0 : ℂ) ≠ 0 := by simp
  have h3 : √(1 + s * Complex.normSq (0 : ℂ)) ≠ 0 := by simp
  have hc := ((h1.sqrt h2).inv h3).hasFDerivAt
  have h : HasFDerivAt (radialShrink s) _ 0 := hc.smul (hasFDerivAt_id (0 : ℂ))
  refine h.congr_fderiv ?_
  ext v
  simp

/-- Shrinking keeps the orientation of the plane at every point. -/
theorem det_fderiv_radialShrink_pos {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    0 < LinearMap.det (fderiv ℝ (radialShrink s) w : ℂ →ₗ[ℝ] ℂ) := by
  have hr : ContDiff ℝ ∞ (radialShrink s) :=
    contDiff_radialShrink (g := fun _ : ℂ => s) contDiff_const contDiff_id fun _ => hs
  set f : ℂ → ℝ := fun w => (fderiv ℝ (radialShrink s) w).det
  have hf : Continuous f :=
    ContinuousLinearMap.continuous_det.comp (hr.continuous_fderiv (by simp))
  have hne : ∀ v, f v ≠ 0 := fun v h0 => by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hx0 (fderiv_radialShrink_injective hs v ((LinearMap.mem_ker.1 hx).trans (map_zero _).symm))
  by_contra hle
  have h1 : f w ≤ 0 := le_of_not_gt hle
  have h2 : (0 : ℝ) ≤ f 0 := by
    simp only [f, (hasFDerivAt_radialShrink_zero s).fderiv]
    change 0 ≤ LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_id]
    exact zero_le_one
  obtain ⟨v, -, hv⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ w) (Set.mem_univ (0 : ℂ))
    hf.continuousOn ⟨h1, h2⟩
  exact hne v hv

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The tube squeezed radially: its point `(t, w)` in the `i`-th torus is the point
`(t, radialShrink (S i) w)` of the given tube. -/
def squash (T : Tube L) (S : Fin n → ℝ) (hS : ∀ i, 0 ≤ S i) : Tube L where
  toFun i p := T i (p.1, radialShrink (S i) p.2)
  contMDiff' i := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, radialShrink (S i) p.2) :=
      contDiff_fst.prodMk (contDiff_radialShrink contDiff_const contDiff_snd fun _ => hS i)
    have h' := (T.contMDiff_self i).comp h.contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h'
  periodic' i t w := T.periodic i t _
  mfderiv_injective' i p := by
    set g : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, radialShrink (S i) p.2)
    have hg : ContDiff ℝ ∞ g :=
      contDiff_fst.prodMk (contDiff_radialShrink contDiff_const contDiff_snd fun _ => hS i)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ g) p)
    rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
      ((hg.differentiable (by simp) p).mdifferentiableAt), mfderiv_eq_fderiv]
    exact (T.mfderiv_self_bijective i _).1.comp (fderiv_prod_radialShrink_injective (hS i) p)
  injective' i j s t w w' h := by
    obtain ⟨rfl, hw, hk⟩ := T.injective h
    exact ⟨rfl, radialShrink_injective (hS i) hw, hk⟩
  core' i t := by
    change T i (t, radialShrink (S i) 0) = L i t
    rw [radialShrink_zero, T.core]

/-- The points of the squeezed tube. -/
theorem squash_apply (T : Tube L) (S : Fin n → ℝ) (hS : ∀ i, 0 ≤ S i) (i : Fin n) (t : ℝ)
    (w : ℂ) : T.squash S hS i (t, w) = T i (t, radialShrink (S i) w) :=
  rfl

/-- Squeezing by zero changes nothing. -/
theorem squash_apply_of_eq_zero (T : Tube L) (S : Fin n → ℝ) (hS : ∀ i, 0 ≤ S i) {i : Fin n}
    (h : S i = 0) (p : ℝ × ℂ) : T.squash S hS i p = T i p := by
  obtain ⟨t, w⟩ := p
  rw [squash_apply, h, radialShrink_zero_left]

/-- Squeezing keeps the orientation. -/
theorem squash_preservesOrientation [IsManifold (𝓡 3) ∞ M] {T : Tube L}
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o) (S : Fin n → ℝ)
    (hS : ∀ i, 0 ≤ S i) : (T.squash S hS).PreservesOrientation o := by
  refine (preservesOrientation_iff_forall_exists _ o).2 fun i => ⟨0, ?_⟩
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, radialShrink (S i) p.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) 0 := by
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => radialShrink (S i) p.2)
        (ContinuousLinearMap.snd ℝ ℝ ℂ) (0 : ℝ × ℂ) := by
      refine (HasFDerivAt.comp (0 : ℝ × ℂ) (g := radialShrink (S i)) ?_
        hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.id_comp _)
      exact hasFDerivAt_radialShrink_zero (S i)
    exact (hasFDerivAt_fst.prodMk h2).congr_fderiv ContinuousLinearMap.fst_prod_snd
  refine Manifold.Orientation.PreservesAt.comp (g := T i)
    (f := fun p : ℝ × ℂ => (p.1, radialShrink (S i) p.2)) (hT i _) ?_
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hd.fderiv]
  change 0 < LinearMap.det (LinearMap.id : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ)
  rw [LinearMap.det_id]
  exact one_pos

/-- In the sphere a squeezed tube has the framing of the tube. -/
theorem sphereLinkingNumber_corePair_squash
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) (S : Fin n → ℝ)
    (hS : ∀ i, 0 ≤ S i) (i : Fin n) :
    ((T.squash S hS).corePair i).sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 := by
  have hσ : ∀ u : ℝ, ∀ j, 0 ≤ Real.smoothTransition u * S j := fun u j =>
    mul_nonneg (Real.smoothTransition.nonneg u) (hS j)
  have hF : Link.IsSmoothFamily fun u =>
      (T.squash (fun j => Real.smoothTransition u * S j) (hσ u)).corePair i := by
    intro j
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (p.2, radialShrink (Real.smoothTransition p.1 * S i) ((j : ℕ) : ℂ)) :=
      contDiff_snd.prodMk (contDiff_radialShrink
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const) contDiff_const
        fun p => hσ p.1 i)
    exact (T.contMDiff_self i).comp (Link.contMDiff_prod_iff_contDiff.2 h)
  have h := (Link.isotopic_of_isSmoothFamily hF 1 0).sphereLinkingNumber_eq 0 1
  have h0 : (T.squash (fun j => Real.smoothTransition 0 * S j) (hσ 0)).corePair i = T.corePair i :=
    Link.ext fun j t => by simp [corePair, squash_apply]
  have h1 : (T.squash (fun j => Real.smoothTransition 1 * S j) (hσ 1)).corePair i =
      (T.squash S hS).corePair i :=
    Link.ext fun j t => by simp [corePair, squash_apply]
  rwa [h0, h1] at h

end Tube

end Knot

end
