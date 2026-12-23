/-
The pull-back to the three-torus of a closed two-form of the half-turn manifold.
-/
import Canon.Lemmas.Manifold.HalfTurnDescent
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.SeibergWitten.Count

/-!
# Closed two-forms of the half-turn manifold on its double cover

The half-turn manifold is the quotient of the three-torus by the half turn.  A two-form with
components `c` in the twisted frame of the half-turn manifold pulls back to the two-form of the
torus with the components `Manifold.HalfTurn.torusComponents c` in the coordinate frame.

* `Manifold.HalfTurn.integral_torusComponents`: the periods of the pull-back: the first is twice
  the period of the form, the two others vanish.
* `SeibergWitten.frameTwoForm_torusComponents_mem_closedTwoForms`: the pull-back of a closed
  two-form of class `L²` is a closed two-form of class `L²` of the torus.  A test function on
  the torus is replaced by its average over the fibres
  (`Manifold.HalfTurn.torusTwistDeriv_fiberAvg_comp_mk`), which is a test function on the
  half-turn manifold; the half turn preserves the integral.
-/

open Set Manifold MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace HalfTurn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The periods of the pull-back.**  The integral over the three-torus of the first component
of the pull-back of a two-form of the half-turn manifold is twice the integral of its first
component over the half-turn manifold, and the integrals of the two other components vanish:
they change sign under the half turn. -/
theorem integral_torusComponents (c : HalfTurn → Fin 3 → ℝ) (i : Fin 3) :
    ∫ q, torusComponents c q i ∂FlatTorus.haar 3 =
      if i = 0 then 2 * ∫ Q, c Q 0 ∂frameVolume frame else 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl]
    simp only [torusComponents_zero]
    have h := integral_comp_mk (fun Q => c Q 0)
    rw [h, smul_eq_mul]
  · rw [if_neg hi]
    have h := integral_comp_halfTurn (fun q => torusComponents c q i)
    simp only [torusComponents_halfTurn, if_neg hi] at h
    rw [integral_neg] at h
    linarith

end HalfTurn

end Manifold

namespace SeibergWitten

/-- **The periods of the pull-back of a two-form of the half-turn manifold.**  For a two-form `η`
of the half-turn manifold, the integral over the three-torus of the first component of its
pull-back is twice the period of `η`, the integral of `η (e 1, e 2)` for the twisted frame `e`,
and the integrals of the two other components vanish. -/
theorem integral_torusComponents_apply
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) (i : Fin 3) :
    ∫ q, HalfTurn.torusComponents (fun Q j =>
        η Q ![HalfTurn.frame (j + 1) Q, HalfTurn.frame (j + 2) Q]) q i ∂FlatTorus.haar 3 =
      if i = 0 then
        2 * ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame
      else 0 :=
  HalfTurn.integral_torusComponents _ i

/-- **The pull-back to the torus of a closed two-form of the half-turn manifold is closed.**
Let `η` be a closed two-form of class `L²` of the half-turn manifold with its twisted frame.
The two-form of the three-torus whose components in the coordinate frame are those of the
pull-back of `η` by the projection is a closed two-form of class `L²`: its components are square
integrable, and the pairing with a test function `w` on the torus is the pairing of `η` with the
average of `w` over the fibres of the projection. -/
theorem frameTwoForm_torusComponents_mem_closedTwoForms
    {hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (FlatTorus.torusFrame (d := 3)) univ}
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms hframe 0) :
    frameTwoForm he (HalfTurn.torusComponents fun Q j =>
      η Q ![HalfTurn.frame (j + 1) Q, HalfTurn.frame (j + 2) Q]) ∈ closedTwoForms he 0 := by
  set c : HalfTurn → Fin 3 → ℝ :=
    fun Q j => η Q ![HalfTurn.frame (j + 1) Q, HalfTurn.frame (j + 2) Q] with hc
  have hE : ∀ m, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun q => (⟨q, FlatTorus.torusFrame m q⟩ : TangentBundle (𝓡 3) (FlatTorus 3)) :=
    fun m => contMDiffOn_univ.1 (he.contMDiffOn m)
  -- the components of the form, read on the torus, are square integrable
  have hcS : ∀ j, MemFrameL2Sobolev he 0 fun q => c (HalfTurn.mk q) j := by
    intro j
    have h : MemLp (fun q => c (HalfTurn.mk q) j) 2 (FlatTorus.haar 3) :=
      (HalfTurn.memLp_comp_mk_iff (f := fun Q => c Q j) 2).2 (hη.1 (j + 1) (j + 2)).memLp
    rw [← FlatTorus.frameVolume_torusFrame_eq_haar] at h
    exact h
  have hC : ∀ i, MemFrameL2Sobolev he 0 fun q => HalfTurn.torusComponents c q i := fun i =>
    MemFrameL2Sobolev.sum _ fun j _ =>
      (hcS j).smul_of_contMDiff (HalfTurn.contMDiff_torusTwist j i)
  refine ⟨fun i l => memFrameL2Sobolev_frameTwoForm he hC i l, fun w hw _ => ?_⟩
  simp only [frameTwoForm_apply_succ]
  rw [FlatTorus.frameVolume_torusFrame_eq_haar]
  -- the pairing with a test function, through the lifted twisted frame
  set G : (FlatTorus 3 → ℝ) → FlatTorus 3 → ℝ :=
    fun w q => ∑ j, HalfTurn.torusTwistDeriv j w q * c (HalfTurn.mk q) j with hG
  have hpt : ∀ q, ∑ i, frameDeriv FlatTorus.torusFrame i w q * HalfTurn.torusComponents c q i =
      G w q := by
    intro q
    simp only [hG, HalfTurn.torusComponents, HalfTurn.torusTwistDeriv, Finset.mul_sum,
      Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [hpt]
  have hGint : Integrable (G w) (FlatTorus.haar 3) := by
    refine integrable_finsetSum _ fun j _ => ?_
    have hsm : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (HalfTurn.torusTwistDeriv j w) :=
      contMDiff_finsetSum fun m _ =>
        (HalfTurn.contMDiff_torusTwist j m).smul (contMDiff_frameDeriv (hE m) hw)
    have h : MemLp (fun q => HalfTurn.torusTwistDeriv j w q • c (HalfTurn.mk q) j) 2
        (frameVolume (FlatTorus.torusFrame (d := 3))) :=
      ((hcS j).smul_of_contMDiff hsm).memLp
    rw [FlatTorus.frameVolume_torusFrame_eq_haar] at h
    exact h.integrable (by norm_num)
  -- the pairing of the form with the average of the test function over the fibres
  obtain ⟨-, hH⟩ := hη.2 (HalfTurn.fiberAvg w) (HalfTurn.contMDiff_fiberAvg hw)
    (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ q, G (HalfTurn.fiberAvg w ∘ HalfTurn.mk) q ∂FlatTorus.haar 3 = 0 := by
    have h := HalfTurn.integral_comp_mk
      (fun Q => ∑ i, frameDeriv HalfTurn.frame i (HalfTurn.fiberAvg w) Q * c Q i)
    simp only [HalfTurn.frameDeriv_frame_mk] at h
    rw [hG]
    simp only
    rw [h, hH, smul_zero]
  have h2 : ∀ q, G (HalfTurn.fiberAvg w ∘ HalfTurn.mk) q =
      (1 / 2 : ℝ) * (G w q + G w (FlatTorus.halfTurn q)) := by
    intro q
    simp only [hG, HalfTurn.torusTwistDeriv_fiberAvg_comp_mk hw, HalfTurn.mk_halfTurn,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : ∫ q, G w (FlatTorus.halfTurn q) ∂FlatTorus.haar 3 = ∫ q, G w q ∂FlatTorus.haar 3 :=
    HalfTurn.integral_comp_halfTurn (G w)
  have h4 : ∫ q, G (HalfTurn.fiberAvg w ∘ HalfTurn.mk) q ∂FlatTorus.haar 3 =
      (1 / 2 : ℝ) * (∫ q, G w q ∂FlatTorus.haar 3
        + ∫ q, G w (FlatTorus.halfTurn q) ∂FlatTorus.haar 3) := by
    simp only [h2]
    rw [integral_const_mul, integral_add hGint (HalfTurn.integrable_comp_halfTurn hGint)]
  rw [h1, h3] at h4
  exact ⟨hGint, by linarith⟩

end SeibergWitten

