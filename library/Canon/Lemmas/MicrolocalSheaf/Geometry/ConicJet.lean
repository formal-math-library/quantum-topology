/-
Conic Hamiltonians with a prescribed one-jet along a Legendrian family.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.ConicHamiltonian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# One-jets of conic Hamiltonians

A smooth function of compact support on the times and covectors is read on the unit covectors and
extended by homogeneity.  If a family `K τ` of maps into the unit covectors annihilates the form
`p dx` in the directions of its parameter, the function `legendrianJet K` has along the family the
one-jet of a Hamiltonian whose flow follows it.

## Main definitions

* `MicrolocalSheaf.conicExtension w`, `MicrolocalSheaf.legendrianJet K`.

## Main results

* `MicrolocalSheaf.isConicHamiltonian_conicExtension`.
* `MicrolocalSheaf.grad_conicExtension`: the gradients at a unit covector.
* `MicrolocalSheaf.fderiv_legendrianJet`: the one-jet.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The function on the non-zero covectors, homogeneous of degree one, that is `w` on the unit
covectors. -/
def conicExtension (w : ℝ × E × E → ℝ) (q : ℝ × E × E) : ℝ :=
  ‖q.2.2‖ * w (q.1, q.2.1, direction q.2.2)

/-- The extension of a smooth function of compact support is a conic Hamiltonian. -/
theorem isConicHamiltonian_conicExtension {w : ℝ × E × E → ℝ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) : IsConicHamiltonian (conicExtension w) where
  contDiffOn q hq := by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × E × E => q.2.2) q := by fun_prop
    exact ((h1.norm ℝ hq).mul (hw.contDiffAt.comp q (contDiffAt_fst.prodMk
      ((contDiffAt_fst.comp q contDiffAt_snd).prodMk
        ((contDiffAt_direction hq).comp q h1))))).contDiffWithinAt
  smul t x p c hc0 _ := by
    simp only [conicExtension, direction_smul hc0, norm_smul, Real.norm_of_nonneg hc0.le, mul_assoc]
  exists_radius := by
    obtain ⟨R, hR⟩ := (hc.image (f := fun q : ℝ × E × E => q.2.1)
      (by fun_prop)).isBounded.exists_norm_le
    refine ⟨R + 1, fun t x p hx => ?_⟩
    have h1 : (t, x, direction p) ∉ tsupport w := fun h => by
      have := hR x ⟨_, h, rfl⟩
      linarith
    simp only [conicExtension, image_eq_zero_of_notMem_tsupport h1, mul_zero]

/-- The gradients of the extension at a unit covector where the one-jet of the function is that of
a velocity `(q', p')`. -/
theorem grad_conicExtension [CompleteSpace E] {w : ℝ × E × E → ℝ} (hw : ContDiff ℝ ∞ w) {t : ℝ}
    {x n q' p' : E} (hn : ‖n‖ = 1) (h0 : w (t, x, n) = ⟪n, q'⟫)
    (h1 : ∀ a b, fderiv ℝ w (t, x, n) (0, a, b) = ⟪b, q'⟫ - ⟪p', a⟫) :
    gradFib (conicExtension w) (t, x, n) = q' ∧ gradBase (conicExtension w) (t, x, n) = -p' := by
  have hn0 : n ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have hdn : direction n = n := by rw [direction, hn, inv_one, one_smul]
  have hN : HasFDerivAt (fun ξ : E => ‖ξ‖) (fderiv ℝ (fun ξ : E => ‖ξ‖) n) n :=
    ((contDiffAt_norm ℝ hn0).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have hD : HasFDerivAt (direction : E → E) (fderiv ℝ direction n) n :=
    ((contDiffAt_direction hn0).differentiableAt (by simp)).hasFDerivAt
  have h2 : ∀ b, fderiv ℝ direction n b = b - fderiv ℝ (fun ξ : E => ‖ξ‖) n b • n := fun b => by
    have h3 := DFunLike.congr_fun ((hN.smul hD).unique ((hasFDerivAt_id n).congr_of_eventuallyEq
      (Eventually.of_forall norm_smul_direction))) b
    exact eq_sub_of_add_eq (by simpa [hn, hdn] using h3)
  set N := fderiv ℝ (fun ξ : E => ‖ξ‖) n
  have hH : HasFDerivAt (conicExtension w) _ (t, x, n) :=
    (HasFDerivAt.comp (t, x, n) (f := fun q : ℝ × E × E => q.2.2) hN
      ((ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ ℝ (E × E))).hasFDerivAt).mul
    (HasFDerivAt.comp (t, x, n) (f := fun q : ℝ × E × E => (q.1, q.2.1, direction q.2.2))
      (hw.differentiable (by simp) (t, x, direction n)).hasFDerivAt
      ((ContinuousLinearMap.fst ℝ ℝ (E × E)).hasFDerivAt.prodMk
        (((ContinuousLinearMap.fst ℝ E E).comp (.snd ℝ ℝ (E × E))).hasFDerivAt.prodMk
          (HasFDerivAt.comp (t, x, n) (f := fun q : ℝ × E × E => q.2.2) hD
            ((ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ ℝ (E × E))).hasFDerivAt))))
  have h4 : ∀ a b, fderiv ℝ (conicExtension w) (t, x, n) (0, a, b) =
      ⟪b, q'⟫ - ⟪p', a⟫ := fun a b => by
    have h5 : fderiv ℝ (conicExtension w) (t, x, n) (0, a, b) =
        fderiv ℝ w (t, x, n) (0, a, fderiv ℝ direction n b) + ⟪n, q'⟫ * N b := by
      rw [hH.fderiv]
      simp [hdn, hn, h0]
    rw [h5, h1, h2, inner_sub_left, real_inner_smul_left]
    ring
  constructor <;> refine ext_inner_right ℝ fun v => ?_
  · rw [inner_gradFib, h4, inner_zero_right, sub_zero, real_inner_comm]
  · rw [inner_gradBase, h4, inner_zero_left, zero_sub, inner_neg_left]

/-- The pairing of a covector with the velocity of the base point of a family `K`, corrected by the
displacement of the base point: the family is read at the time `z.1` and the parameter `z`. -/
def legendrianJet (K : ℝ × ℝ × E × E → E × E) (z : ℝ × E × E) : ℝ :=
  ⟪z.2.2, (fderiv ℝ K (z.1, z) (1, 0)).1⟫ -
    ⟪(fderiv ℝ K (z.1, z) (1, 0)).2, z.2.1 - (K (z.1, z)).1⟫

/-- The function `legendrianJet K` is smooth where the family is. -/
theorem contDiffOn_legendrianJet {K : ℝ × ℝ × E × E → E × E} {U : Set (ℝ × E × E)}
    (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (univ ×ˢ U)) : ContDiffOn ℝ ∞ (legendrianJet K) U := by
  have hm : ContDiff ℝ ∞ fun z : ℝ × E × E => (z.1, z) := contDiff_fst.prodMk contDiff_id
  have h1 : ContDiffOn ℝ ∞ (fun z => K (z.1, z)) U :=
    hK.comp hm.contDiffOn fun z hz => ⟨trivial, hz⟩
  have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ K (z.1, z) (1, 0)) U :=
    ((hK.fderiv_of_isOpen (isOpen_univ.prod hU) (by simp)).comp hm.contDiffOn
      fun z hz => ⟨trivial, hz⟩).clm_apply contDiffOn_const
  have h3 : ContDiff ℝ ∞ fun z : ℝ × E × E => z.2.1 := by fun_prop
  have h4 : ContDiff ℝ ∞ fun z : ℝ × E × E => z.2.2 := by fun_prop
  exact (h4.contDiffOn.inner ℝ h2.fst).sub (h2.snd.inner ℝ (h3.contDiffOn.sub h1.fst))

/-- **The one-jet.**  At a point of the family the differential of `legendrianJet K` is the one of
the velocity of the family, when the family annihilates `p dx` in the directions of its
parameter. -/
theorem fderiv_legendrianJet {K : ℝ × ℝ × E × E → E × E} {z : ℝ × E × E}
    (hK : ContDiffAt ℝ ∞ K (z.1, z)) (hz : K (z.1, z) = z.2) (a b : E)
    (hl : ∀ᶠ τ in 𝓝 z.1, ⟪(K (τ, z)).2, (fderiv ℝ K (τ, z) (0, 0, a, b)).1⟫ = 0) :
    fderiv ℝ (legendrianJet K) z (0, a, b) = ⟪b, (fderiv ℝ K (z.1, z) (1, 0)).1⟫ -
      ⟪(fderiv ℝ K (z.1, z) (1, 0)).2, a⟫ := by
  have h1 : HasFDerivAt K (fderiv ℝ K (z.1, z)) (z.1, z) :=
    (hK.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) (z.1, z)) (z.1, z) :=
    ((hK.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ K (z.1, z)
  set D2 := fderiv ℝ (fderiv ℝ K) (z.1, z)
  -- the condition, differentiated in the time
  have hs : HasDerivAt (fun τ : ℝ => (τ, z)) ((1 : ℝ), (0 : ℝ × E × E)) z.1 :=
    HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z)
  have h3 : ⟪z.2.2, (D2 (1, 0) (0, 0, a, b)).1⟫ + ⟪(D (1, 0)).2, (D (0, 0, a, b)).1⟫ = 0 := by
    have h4 := HasDerivAt.inner ℝ (h1.comp_hasDerivAt z.1 hs).hasFDerivAt.snd.hasDerivAt
      ((ContinuousLinearMap.apply ℝ (E × E) ((0 : ℝ), (0 : ℝ), a, b)).hasFDerivAt.comp_hasDerivAt
        z.1 (h2.comp_hasDerivAt z.1 hs)).hasFDerivAt.fst.hasDerivAt
    have h5 := h4.unique ((hasDerivAt_const z.1 (0 : ℝ)).congr_of_eventuallyEq hl)
    simpa [hz] using h5
  -- the differential
  have hm : HasFDerivAt (fun y : ℝ × E × E => (y.1, y))
      ((ContinuousLinearMap.fst ℝ ℝ (E × E)).prod (.id ℝ (ℝ × E × E))) z :=
    ((ContinuousLinearMap.fst ℝ ℝ (E × E)).prod (.id ℝ (ℝ × E × E))).hasFDerivAt
  have hV := (ContinuousLinearMap.apply ℝ (E × E) ((1 : ℝ), (0 : ℝ × E × E))).hasFDerivAt.comp z
    (h2.comp z hm)
  have hb : HasFDerivAt (fun y : ℝ × E × E => y.2.2)
      ((ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ ℝ (E × E))) z :=
    ((ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ ℝ (E × E))).hasFDerivAt
  have ha : HasFDerivAt (fun y : ℝ × E × E => y.2.1)
      ((ContinuousLinearMap.fst ℝ E E).comp (.snd ℝ ℝ (E × E))) z :=
    ((ContinuousLinearMap.fst ℝ E E).comp (.snd ℝ ℝ (E × E))).hasFDerivAt
  have hk : HasFDerivAt (fun y : ℝ × E × E => K (y.1, y)) _ z :=
    HasFDerivAt.comp z (g := K) (f := fun y : ℝ × E × E => (y.1, y)) h1 hm
  have hJ : HasFDerivAt (legendrianJet K) _ z :=
    (hb.inner ℝ hV.fst).sub (hV.snd.inner ℝ (ha.sub hk.fst))
  have hsym := hK.isSymmSndFDerivAt (by
    simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))) (1, 0) (0, 0, a, b)
  have h6 : fderiv ℝ (legendrianJet K) z (0, a, b) =
      ⟪z.2.2, (D2 (0, 0, a, b) (1, 0)).1⟫ + ⟪b, (D (1, 0)).1⟫ -
        ⟪(D (1, 0)).2, a - (D (0, 0, a, b)).1⟫ := by
    rw [hJ.fderiv]
    simp [hz, D]
  rw [hsym] at h3
  rw [h6, inner_sub_right]
  linarith

end MicrolocalSheaf
