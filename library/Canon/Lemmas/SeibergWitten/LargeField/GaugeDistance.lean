/-
The gauge in which the main part of a spinor has a given direction.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Orbit
import Canon.Lemmas.SeibergWitten.LargeField.Parts
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra

/-!
# The connection in the gauge of the spinor

Let `α` be the main part of the spinor of a solution with a large perturbation, and let a gauge
transformation turn it into `|α| φ`, where `φ` and a connection `a` solve the Dirac equation. Then
the connection of the solution is near `a` as long as the covariant derivatives of the spinor are
small against `|α|`.

## Main results

* `SeibergWitten.LargeField.abs_frameDeriv_norm_le`: the inequality of Kato.
* `SeibergWitten.LargeField.norm_mul_norm_gaugeField_sub_le`: the distance of the connections.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {r : ℝ}
  {x : MonopoleFloer.Field Y} {g : Y → ℂ} {φ : Y → ℍ[ℝ]} {y : Y}

/-- The length of `i ψ`. -/
theorem norm_spinorSMul_I {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (ψ : ℍ[ℝ]) :
    ‖spinorSMul n Complex.I ψ‖ = ‖ψ‖ := by
  rw [spinorSMul_I, norm_neg, norm_mul, norm_imQ hn, mul_one]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The norm is differentiable where it does not vanish. -/
theorem mdifferentiableAt_norm {f : Y → ℍ[ℝ]} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f y)
    (h0 : f y ≠ 0) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ‖f y‖) y :=
  ((contDiffAt_norm (n := 1) ℝ h0).differentiableAt one_ne_zero).mdifferentiableAt.comp y hf

/-- The inequality of Kato. -/
theorem abs_frameDeriv_norm_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {f : Y → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (h0 : f y ≠ 0) (a : Y → Fin 3 → ℝ) (i : Fin 3) :
    |frameDeriv e i (fun y => ‖f y‖) y| ≤ gradientNorm he u (fun _ => a) (fun _ => f) 0 y := by
  have h1 := congrFun (congrFun (pathDeriv_inner (a := fun _ => a) hdir hn (some i)
    (isSmoothFunctionFamily_const (P := ℝ) hf) (isSmoothFunctionFamily_const hf)) 0) y
  have h2 : pathDeriv e (some i) (fun (_ : ℝ) y => ⟪f y, f y⟫) 0 y =
      2 * ‖f y‖ * frameDeriv e i (fun y => ‖f y‖) y := by
    have h3 := mdifferentiableAt_norm (hf.mdifferentiableAt (x := y) (by simp)) h0
    change frameDeriv e i (fun y => ⟪f y, f y⟫) y = _
    simp only [real_inner_self_eq_norm_mul_norm]
    rw [frameDeriv_fun_mul e i h3 h3]
    ring
  rw [h2, real_inner_comm, ← two_mul, mul_assoc] at h1
  have h4 : 0 < ‖f y‖ := norm_pos_iff.2 h0
  refine le_of_mul_le_mul_left ?_ h4
  rw [← abs_of_pos h4, ← abs_mul, mul_left_cancel₀ two_ne_zero h1, abs_of_pos h4]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_covariantPath_le (some i) 0 y) (norm_nonneg _))

/-- **The distance of the connections** in the gauge in which the spinor has the direction `φ`. -/
theorem norm_mul_norm_gaugeField_sub_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hx : IsPath he u v b r fun _ => x) (hg : g ∈ gaugeGroup Y)
    (h0 : alphaPath he u v (fun _ => x) 0 y ≠ 0)
    (hgφ : ∀ᶠ y in 𝓝 y, spinorSMul (direction he u y) (g y) (alphaPath he u v (fun _ => x) 0 y) =
      ‖alphaPath he u v (fun _ => x) 0 y‖ • φ y) (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) φ y)
    {a : Fin 3 → ℝ} (ha : dirac he u y a (φ y) (fun i => frameDeriv e i φ y) = 0) :
    ‖alphaPath he u v (fun _ => x) 0 y‖ * ‖(gaugeField he u g x).1 y - a‖ ≤
      6 * (gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0 y +
        gradientNorm he u (fun _ => x.1) (betaPath he u v fun _ => x) 0 y) := by
  set α := alphaPath he u v (fun _ => x) 0 with hαd
  set β := betaPath he u v (fun _ => x) 0 with hβd
  have hu (y : Y) : u y ≠ 0 := by
    intro h
    have := hn y
    simp [direction, h] at this
  have hu2 (y : Y) := direction_sq_add_sq_add_sq he u (hu y)
  obtain ⟨hxs, -, hx0⟩ := isPath_const_iff.1 hx
  have hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ α :=
    (isSmoothFunctionFamily_alphaPath hdir hv hx.smooth).contMDiff 0
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ β :=
    (isSmoothFunctionFamily_betaPath hdir hv hx.smooth).contMDiff 0
  have hD : dirac he u y (x.1 y) (α y) (fun i => frameDeriv e i α y) =
      -dirac he u y (x.1 y) (β y) (fun i => frameDeriv e i β y) := by
    have h1 (i : Fin 3) : frameDeriv e i x.2 y = frameDeriv e i α y + frameDeriv e i β y := by
      rw [← frameDeriv_fun_add e i (hα.mdifferentiableAt (by simp))
        (hβ.mdifferentiableAt (by simp))]
      congr 1
      funext y
      exact (alphaPath_add_betaPath (z := fun _ => x) 0 y).symm
    rw [eq_neg_iff_add_eq_zero, ← dirac_add, ← hx0 y]
    congr 1
    · exact alphaPath_add_betaPath (z := fun _ => x) 0 y
    · exact funext fun i => (h1 i).symm
  set w := gaugeField he u g x
  have h1 : dirac he u y (w.1 y) (‖α y‖ • φ y)
      (fun i => ‖α y‖ • frameDeriv e i φ y + frameDeriv e i (fun y => ‖α y‖) y • φ y) =
      -spinorSMul (direction he u y) (g y)
        (dirac he u y (x.1 y) (β y) (fun i => frameDeriv e i β y)) := by
    have h2 := congrFun (congrArg Prod.snd (gradient_gaugeField_of_equivariant hu hdir hg
      (q := fun _ => 0) (x := (x.1, α)) ⟨hxs.1, hα⟩
      (Prod.ext rfl (funext fun y => (zero_mul _).symm)))) y
    have h3 (i : Fin 3) : frameDeriv e i (gaugeField he u g (x.1, α)).2 y =
        ‖α y‖ • frameDeriv e i φ y + frameDeriv e i (fun y => ‖α y‖) y • φ y := by
      rw [← frameDeriv_fun_smul e i (mdifferentiableAt_norm (hα.mdifferentiableAt (by simp)) h0) hφ]
      unfold frameDeriv
      exact congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => L (e i y))
        (Filter.EventuallyEq.mfderiv_eq hgφ)
    have h4 : (gaugeField he u g (x.1, α)).2 y = ‖α y‖ • φ y := hgφ.self_of_nhds
    simp only [gradient, diracOperator, turnField, h3] at h2
    rw [hD, neg_neg, Prod.snd_zero, Pi.zero_apply, add_zero, add_zero, h4] at h2
    exact neg_eq_iff_eq_neg.1 h2
  have h2 : dirac he u y (w.1 y) (‖α y‖ • φ y)
      (fun i => ‖α y‖ • frameDeriv e i φ y + frameDeriv e i (fun y => ‖α y‖) y • φ y) =
      ‖α y‖ • ((1 / 2 : ℝ) • spinorSMul (direction he u y) Complex.I (clifford (w.1 y - a) (φ y))) +
        clifford (fun i => frameDeriv e i (fun y => ‖α y‖) y) (φ y) := by
    have h3 := dirac_add he u y (w.1 y) (‖α y‖ • φ y) 0 (‖α y‖ • fun i => frameDeriv e i φ y)
      fun i => frameDeriv e i (fun y => ‖α y‖) y • φ y
    rw [add_zero, dirac_smul] at h3
    refine h3.trans (congrArg₂ _ (congrArg _ ?_) ?_)
    · rw [← sub_zero (dirac he u y (w.1 y) _ _), ← ha, dirac_eq_add, dirac_eq_add he u y a,
        add_sub_add_left_eq_sub, ← smul_sub]
      simp only [spinorSMul, clifford, ← sub_mul, ← imQCLM_apply, ← map_sub]
    · rw [← sum_clifford_single_smul, dirac]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [spinorDeriv, clifford]
  have h3 : ‖φ y‖ = 1 := by
    have h4 := congrArg norm hgφ.self_of_nhds
    rw [norm_spinorSMul (hu2 y) (hg.2 y), norm_smul, norm_norm] at h4
    exact (mul_eq_left₀ (norm_ne_zero_iff.2 h0)).1 h4.symm
  have h4 : ‖clifford (fun i => frameDeriv e i (fun y => ‖α y‖) y) (φ y)‖ ≤
      3 * gradientNorm he u (fun _ => x.1) (fun _ => α) 0 y := by
    rw [← sum_clifford_single_smul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq
      (by simp; rfl))
    rw [norm_smul, clifford, norm_mul, norm_imQ (by simp), h3, mul_one, mul_one]
    exact abs_frameDeriv_norm_le hdir hn hα h0 x.1 i
  have h5 : ‖dirac he u y (x.1 y) (β y) (fun i => frameDeriv e i β y)‖ ≤
      3 * gradientNorm he u (fun _ => x.1) (fun _ => β) 0 y := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq
      (by simp; rfl))
    rw [clifford, norm_mul, norm_imQ (by simp), one_mul,
      ← covariantPath_some (a := fun _ => x.1) (f := fun _ => β) i 0 y]
    exact norm_covariantPath_le _ _ _
  have h6 : ‖α y‖ * ‖w.1 y - a‖ ≤ 2 * ‖‖α y‖ • ((1 / 2 : ℝ) •
      spinorSMul (direction he u y) Complex.I (clifford (w.1 y - a) (φ y)))‖ := by
    rw [norm_smul, norm_smul, norm_spinorSMul_I (hn y), clifford, norm_mul, h3, norm_norm]
    have := mul_le_mul_of_nonneg_left (Cylinder.norm_le_norm_imQCLM (w.1 y - a)) (norm_nonneg (α y))
    rw [imQCLM_apply] at this
    norm_num
    linarith
  rw [eq_sub_of_add_eq (h2.symm.trans h1)] at h6
  have h7 := norm_sub_le (-spinorSMul (direction he u y) (g y)
    (dirac he u y (x.1 y) (β y) fun i => frameDeriv e i β y))
    (clifford (fun i => frameDeriv e i (fun y => ‖α y‖) y) (φ y))
  rw [norm_neg, norm_spinorSMul (hu2 y) (hg.2 y)] at h7
  change _ ≤ 6 * (gradientNorm he u (fun _ => x.1) (fun _ => α) 0 y +
    gradientNorm he u (fun _ => x.1) (fun _ => β) 0 y)
  linarith

end SeibergWitten.LargeField
