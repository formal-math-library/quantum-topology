/-
The product spin-c structure of the flat four-torus with a second frame of opposite sign.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorusConnection

/-!
# A frame of opposite sign

The product structure of `ℝ⁴ / ℤ⁴` in the standard frame and in the one that differs from it by the
sign `-1` on `S⁺` alone.  The second frame is chosen at the origin and the first elsewhere, so a
constant function is a smooth negative spinor and not a smooth positive one.

## Main definitions and results

* `Manifold.SpincStructureFour.signFrameTorus`: the structure with the two frames.
* `Manifold.SpincStructureFour.signFrameConnection`: the trivial connection.
* `Manifold.SpincStructureFour.const_mem_minusSections_signFrameTorus`,
  `Manifold.SpincStructureFour.const_notMem_plusSections_signFrameTorus`.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

/-- The sign of a frame. -/
def frameSign (b : Bool) : ℂ := if b then -1 else 1

/-- Clifford multiplication of the product structure in the two frames. -/
def signClifford (b : Bool) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  if b then -flatMatrix else flatMatrix

theorem signClifford_apply (b : Bool) (v : EuclideanSpace ℝ (Fin 4)) :
    signClifford b v = frameSign b • flatMatrix v := by
  cases b <;> simp [signClifford, frameSign]

/-- Clifford multiplication changes by the sign of the frame. -/
theorem signClifford_mul (i j : Bool) (v : EuclideanSpace ℝ (Fin 4)) :
    signClifford i v * ((frameSign i * frameSign j) • 1) = 1 * signClifford j v := by
  cases i <;> cases j <;> simp [signClifford_apply, frameSign]

/-- Clifford multiplication by a unit vector is unitary in both frames. -/
theorem conjTranspose_signClifford_mul (i : Bool) (v : EuclideanSpace ℝ (Fin 4)) :
    (signClifford i v)ᴴ * signClifford i v = ((inner ℝ v v : ℝ) : ℂ) • 1 := by
  rw [← conjTranspose_flatMatrix_mul]
  cases i <;> simp [signClifford_apply, frameSign]

/-- The volume element is the same in both frames. -/
theorem signClifford_volume (i : Bool) (b : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    (signClifford i (b 0))ᴴ * signClifford i (b 1) * (signClifford i (b 2))ᴴ *
        signClifford i (b 3) =
      (flatMatrix (b 0))ᴴ * flatMatrix (b 1) * (flatMatrix (b 2))ᴴ * flatMatrix (b 3) := by
  cases i <;> simp [signClifford_apply, frameSign]

/-- Clifford multiplication is smooth in both frames. -/
theorem contMDiff_signClifford (i : Bool) (a b : Fin 2) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞ fun p : TangentBundle (𝓡 4) (FlatTorus 4) =>
      signClifford i (p.2 : EuclideanSpace ℝ (Fin 4)) a b := by
  have h := (frameSign i • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp (contMDiff_flatMatrix a b)
  refine h.congr fun p => ?_
  exact congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m a b) (signClifford_apply i _)

open scoped Classical in
/-- The flat torus with a second frame, of opposite sign on `S⁺`, which is chosen at the origin
alone. -/
def signFrameTorus : SpincStructureFour (FlatTorus.metric 4) (FlatTorus.orientation 4) where
  Index := Bool
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt x := decide (x = 0)
  mem_baseSet_at _ := mem_univ _
  coordPlus i j _ := (frameSign i * frameSign j) • 1
  coordMinus _ _ _ := 1
  coordPlus_mem_unitaryGroup i j _ _ := by
    rw [mem_unitaryGroup_iff]; cases i <;> cases j <;> simp [frameSign]
  coordMinus_mem_unitaryGroup _ _ _ _ := one_mem _
  coordPlus_mul i j k _ _ := by cases i <;> cases j <;> cases k <;> simp [frameSign]
  coordMinus_mul _ _ _ _ _ := one_mul 1
  contMDiffOn_coordPlus _ _ _ _ := contMDiffOn_const
  contMDiffOn_coordMinus _ _ _ _ := contMDiffOn_const
  clifford i _ := signClifford i
  contMDiffOn_clifford i a b := (contMDiff_signClifford i a b).contMDiffOn
  clifford_coordChange i j _ _ v := signClifford_mul i j v
  conjTranspose_clifford_mul i _ _ v := conjTranspose_signClifford_mul i v
  clifford_orientation i _ _ b hb ho :=
    (signClifford_volume i b).trans (flatMatrix_orientation b hb ((_root_.Orientation.reindex ℝ _
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).injective
        ((Basis.orientation_reindex b _).symm.trans ho)))

/-- The trivial connection on the determinant line, which has the same frame twice. -/
def signFrameConnection : DeterminantConnection signFrameTorus where
  form _ _ := 0
  contDiffOn_form _ x₀ := (isSmoothForm_const 0 x₀).mono inter_subset_left
  mfderiv_det_coordPlus i j x _ v := by
    have h : (fun y : FlatTorus 4 => (signFrameTorus.coordPlus i j y).det) = fun _ => 1 :=
      funext fun _ => by
        show ((frameSign i * frameSign j) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 1
        cases i <;> cases j <;> simp [frameSign, det_fin_two]
    rw [h, mfderiv_const]
    simp
    rfl

/-- A constant function is a smooth negative spinor. -/
theorem const_mem_minusSections_signFrameTorus (c : Fin 2 → ℂ) :
    (fun _ => c) ∈ signFrameTorus.minusSections := fun _ =>
  contMDiffOn_const.congr fun _ _ => one_mulVec c

/-- The points other than the origin come arbitrarily near to it. -/
theorem not_eventually_eq_zero_flatTorus : ¬ ∀ᶠ y in nhds (0 : FlatTorus 4), y = 0 := by
  intro hz
  have hcz : ContinuousAt (FlatTorus.proj : EuclideanSpace ℝ (Fin 4) → FlatTorus 4) 0 :=
    FlatTorus.continuous_proj.continuousAt
  have hz' : ∀ᶠ z in nhds (0 : EuclideanSpace ℝ (Fin 4)), FlatTorus.proj z = 0 :=
    (FlatTorus.proj_zero (d := 4) ▸ hcz.tendsto).eventually hz
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hz'
  set t := min (ε / 2) (1 / 2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have h := congrFun (hball (y := EuclideanSpace.single (0 : Fin 4) t) (by
    rw [dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith))) 0
  have h0 : (t : AddCircle (1 : ℝ)) = 0 := by
    rw [← show (EuclideanSpace.single (0 : Fin 4) t) 0 = t from by simp]
    exact h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h0
  rw [zsmul_one] at hn
  have h3 : 0 < n := by exact_mod_cast (hn ▸ ht : (0 : ℝ) < n)
  have h4 : (n : ℝ) < 1 := hn ▸ (min_le_right _ _).trans_lt (by norm_num)
  have : n < 1 := by exact_mod_cast h4
  omega

/-- A constant function other than zero is no smooth positive spinor: in either frame its
coordinates change sign at the origin. -/
theorem const_notMem_plusSections_signFrameTorus {c : Fin 2 → ℂ} (hc : c ≠ 0) :
    (fun _ => c) ∉ signFrameTorus.plusSections := by
  classical
  intro h
  have h0 : ContinuousAt (signFrameTorus.plusCoord true fun _ => c) 0 :=
    ((h true).contMDiffAt (by simp [signFrameTorus])).continuousAt
  have hv : ∀ y : FlatTorus 4, signFrameTorus.plusCoord true (fun _ => c) y =
      if y = 0 then c else -c := fun y => by
    by_cases hy : y = 0 <;> simp [plusCoord, signFrameTorus, frameSign, hy, neg_mulVec]
  refine not_eventually_eq_zero_flatTorus ?_
  have hne : c ≠ -c := fun e => hc (self_eq_neg.1 e)
  filter_upwards [h0.eventually_ne (y := -c) (by rw [hv, if_pos rfl]; exact hne)] with y hy
  by_contra hy0
  exact hy (by rw [hv, if_neg hy0])

end Manifold.SpincStructureFour
