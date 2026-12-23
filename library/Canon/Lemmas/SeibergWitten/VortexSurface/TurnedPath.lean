/-
The path of data from an orthonormal frame of a contact form to a turned one.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Turn
import Canon.Lemmas.SeibergWitten.LargeField.FamilyBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFramePath
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPath
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The path of turned frames

An orthonormal frame of a contact form may be turned by a homotopy of unit quaternions.  The metric
and the contact form do not change, so this is a slow path.

## Main results

* `SeibergWitten.VortexSurface.exists_isSlow_turnedFrame`: the path to a turned frame.
-/

open EmbeddedContact EmbeddedContact.Flat Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A path of orthogonal matrices through the identity has an antisymmetric derivative there. -/
private theorem deriv_add_deriv_eq_zero {m : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hm : ∀ i j, DifferentiableAt ℝ (fun s => m s i j) t) (h : ∀ s, m s * (m s)ᵀ = 1)
    (h1 : m t = 1) (i j : Fin 3) :
    deriv (fun s => m s i j) t + deriv (fun s => m s j i) t = 0 := by
  have h2 := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    (hm i k).hasDerivAt.mul (hm j k).hasDerivAt
  have h3 : (fun s => ∑ k, m s i k * m s j k) = fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    funext fun s => congrFun (congrFun (h s) i) j
  have h4 := h2.unique (h3 ▸ hasDerivAt_const t _)
  simp only [h1, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h4
  exact h4

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {k : Y → ℍ[ℝ]}

/-- **The path of turned frames.** -/
theorem exists_isSlow_turnedFrame {P₁ : DataPath Y} (hP : IsReebPath P₁ o α v)
    (hk : IsUnitHomotopic k) : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ (Q : DataPath Y) (l : _) (K : ℝ), Q.opposite.IsSlow l K 0 ∧ Q.direction = P₁.direction ∧
      Q.frame 0 = P₁.frame 0 ∧ Q.frame 1 = turnedFrame k (P₁.frame 0) ∧ Q.form 0 = v ∧
        ∀ y, Q.form 1 y = imVec (star (k y) * imQ (v y) * k y) := by
  borelize Y
  obtain ⟨K, hK, hK1, hK0, hKk⟩ := hk
  have h := hP.isReebFrame
  let s (p : ℝ × Y) : ℝ × Y := (Real.smoothTransition p.1, p.2)
  have hs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ s :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  let κ (t : ℝ) (y : Y) : ℍ[ℝ] := K (s (t, y))
  have hκ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => κ p.1 p.2 := hK.comp hs
  have hκt (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (κ t) :=
    hκ.comp (contMDiff_const.prodMk contMDiff_id)
  have hκ0 : κ 0 = 1 := funext fun y => by simp [κ, s, hK0]
  have hκ1 : κ 1 = k := funext fun y => by simp [κ, s, hKk]
  have hκp (t : ℝ) : κ t = κ (projIcc 0 1 zero_le_one t) := funext fun y => by
    simp only [κ, s, Real.smoothTransition.projIcc]
  let e := P₁.frame 0
  let E (t : ℝ) := turnedFrame (κ t) e
  let V (t : ℝ) (y : Y) : Fin 3 → ℝ := imVec (star (κ t y) * imQ (v y) * κ t y)
  let m (t : ℝ) (y : Y) : Matrix (Fin 3) (Fin 3) ℝ :=
    .of fun k => imVec (κ t y * imQ (Pi.single k 1) * star (κ t y))
  choose hE hR using fun t => (isReebFrame_turnedFrame h (hκt t) fun y => hK1 _).imp fun _ h => h.1
  have hE0 : E 0 = e := funext fun i => funext fun y => by
    simp [E, turnedFrame, hκ0, imVec_imQ, Pi.single_apply, ite_smul]
  have hm (t : ℝ) (y : Y) : frameMatrix (hE 0) (E t) y = m t y :=
    frameMatrix_eq_of_forall_eq_sum_smul _ fun i => by
      rw [show turnedFrame (κ 0) e = e from hE0]
      rfl
  have hmm (t : ℝ) (y : Y) : m t y * (m t y)ᵀ = 1 := (mul_transpose_of_norm_eq_one (hK1 _)).1
  have hms (i j : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℝ × Y => frameMatrix (hE 0) (E p.1) p.2 i j := by
    simp only [hm]
    exact (contDiff_pi.1 (imVecCLM.contDiff.comp ((contDiff_id.mul contDiff_const).mul
      starQuaternionCLM.contDiff)) j).comp_contMDiff hκ
  have hV : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => V p.1 p.2 :=
    imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hκ)
        (imQCLM.contMDiff.comp (h.contMDiff.comp contMDiff_snd))) hκ)
  have hα : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun (p : ℝ × Y) k => α p.2 fun _ => E p.1 k p.2 :=
    contMDiff_pi_space.2 fun k => ContMDiff.congr (.sum (t := Finset.univ) fun j _ =>
      (hms k j).mul (((hR 0).contMDiff_apply j).comp contMDiff_snd)) fun p =>
        apply_eq_sum_frameMatrix_mul (hE 0) (E p.1) (α p.2) k
  obtain ⟨B, hB⟩ := LargeField.IsFrameFamily.exists_hasFrameBounds (I := Icc (0 : ℝ) 1)
    ⟨E 0, hE 0, hms⟩ hE isCompact_Icc hV (fun t _ => ⟨(hR t).contMDiff, (hR t).dotProduct_self,
      (hR t).codifferential_eq_zero⟩) P₁.contMDiff_direction P₁.direction_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ
    |>.exists_bound_of_continuousOn hα.continuous.continuousOn
  have hb (t : ℝ) : LargeField.HasFrameBounds (hE t) (fun y => ∑ k, P₁.direction y k • E t k y)
      (V t) (max B C) := by
    have h1 {q : Y → ℍ[ℝ]} (hq : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (turnedFrame q e) univ) (h : q = κ (projIcc 0 1 zero_le_one t)) :
        LargeField.HasFrameBounds hq (fun y => ∑ k, P₁.direction y k • turnedFrame q e k y)
          (fun y => imVec (star (q y) * imQ (v y) * q y)) (max B C) := by
      subst h
      exact (hB _ (projIcc 0 1 zero_le_one t).2).mono (le_max_left _ _)
    exact h1 (hE t) (hκp t)
  have hαK (t : ℝ) (y : Y) (k : Fin 3) : |α y fun _ => E t k y| ≤ max B C := by
    simp only [E]
    rw [hκp]
    exact (norm_le_pi_norm (fun k => α y fun _ => E (projIcc 0 1 zero_le_one t) k y) k).trans
      ((hC (_, y) ⟨(projIcc 0 1 zero_le_one t).2, trivial⟩).trans (le_max_right _ _))
  have hst (t : ℝ) (y : Y) (i j : Fin 3) : deriv (fun s => frameMatrix (hE t) (E s) y i j) t +
      deriv (fun s => frameMatrix (hE t) (E s) y j i) t = 0 := by
    have h1 (s : ℝ) : frameMatrix (hE t) (E s) y = m s y * (m t y)ᵀ := by
      refine frameMatrix_eq_of_forall_eq_sum_smul _ fun i => ?_
      have h2 (l : Fin 3) : m s y i l = ∑ j, (m s y * (m t y)ᵀ) i j * m t y j l := by
        rw [← Matrix.mul_apply, Matrix.mul_assoc, mul_eq_one_comm.1 (hmm t y), Matrix.mul_one]
      change ∑ l, m s y i l • e l y = ∑ j, _ • ∑ l, m t y j l • e l y
      simp only [h2, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    have h2 (i j : Fin 3) : DifferentiableAt ℝ (fun s => m s y i j) t := by
      simp only [← hm]
      exact ((hms i j).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
        (by simp) t
    refine deriv_add_deriv_eq_zero (m := fun s => frameMatrix (hE t) (E s) y) (fun i j => ?_)
      (fun s => ?_) ((h1 t).trans (hmm t y)) i j
    · simp only [h1, Matrix.mul_apply]
      exact .fun_sum fun l _ => (h2 i l).mul_const _
    · rw [h1, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ (m t y), mul_eq_one_comm.1 (hmm t y), Matrix.one_mul, hmm]
  obtain ⟨Q, l, hl, hn, hf, hv⟩ := exists_isSlow_of_isReebFrame (A := fun _ => α) (c := 0) hR hms hα
    hV P₁.contMDiff_direction P₁.direction_ne_zero hb hαK
    (fun t y i j => (abs_eq_zero.2 (hst t y i j)).trans_le (mul_zero _).ge)
    fun t y k => by rw [deriv_const, abs_zero]
  exact ⟨Q, l, _, hl, hn, (congrFun hf 0).trans hE0, (congrFun hf 1).trans
    (congrArg (turnedFrame · e) hκ1), by simp [hv, hκ0, imVec_imQ], fun y => by simp only [hv, hκ1]⟩

end SeibergWitten.VortexSurface
