import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Frame
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Extending maps of tuples of unit quaternions to the non-zero quaternions

A map `f` that depends only on the directions of its arguments and takes unit values gives the map
`z ↦ (‖zᵢ‖ fᵢ(z) - cᵢ)ᵢ` of tuples of non-zero quaternions, whose zeros are the unit tuples sent
to `c`. The sign of its determinant there is that of the differential of `f` in quaternion
coordinates.

## Main definitions

* `Canon.CassonHeegaard.coneMap`

## Main results

* `Canon.CassonHeegaard.coneMap_eq_zero_iff`
* `Canon.CassonHeegaard.sign_det_fderiv_coneMap`
-/

noncomputable section

open Quaternion
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

variable {ι : Type*}

/-- The radial extension of `f`, shifted by `c`. -/
def coneMap (f : (ι → ℍ[ℝ]) → ι → ℍ[ℝ]) (c z : ι → ℍ[ℝ]) : ι → ℍ[ℝ] :=
  fun i => ‖z i‖ • f z i - c i

theorem coneMap_eq_zero_iff {f : (ι → ℍ[ℝ]) → ι → ℍ[ℝ]} {c z : ι → ℍ[ℝ]}
    (hf : ∀ i, ‖f z i‖ = 1) (hc : ∀ i, ‖c i‖ = 1) :
    coneMap f c z = 0 ↔ (∀ i, ‖z i‖ = 1) ∧ f z = c := by
  constructor
  · intro h
    have e : ∀ i, ‖z i‖ • f z i = c i := fun i => sub_eq_zero.1 (congrFun h i)
    have hz : ∀ i, ‖z i‖ = 1 := fun i => by
      simpa [norm_smul, hf i, hc i] using congrArg norm (e i)
    exact ⟨hz, funext fun i => by simpa [hz i] using e i⟩
  · rintro ⟨hz, rfl⟩
    funext i
    simp [coneMap, hz i]

variable [Fintype ι]

theorem contDiffAt_coneMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → (ι → ℍ[ℝ]) → ι → ℍ[ℝ]} {c : E → ι → ℍ[ℝ]} {p : E × (ι → ℍ[ℝ])}
    (hp : ∀ i, p.2 i ≠ 0) (hf : ContDiffAt ℝ ∞ (fun q : E × (ι → ℍ[ℝ]) => f q.1 q.2) p)
    (hc : ContDiff ℝ ∞ c) :
    ContDiffAt ℝ ∞ (fun q : E × (ι → ℍ[ℝ]) => coneMap (f q.1) (c q.1) q.2) p := by
  refine contDiffAt_pi.2 fun i => ?_
  have h1 : ContDiffAt ℝ ∞ (fun q : E × (ι → ℍ[ℝ]) => ‖q.2 i‖) p :=
    (contDiffAt_norm ℝ (hp i)).comp p
      ((contDiff_apply ℝ ℍ[ℝ] i).contDiffAt.comp p contDiffAt_snd)
  exact (h1.smul (contDiffAt_pi.1 hf i)).sub
    ((contDiffAt_pi.1 hc.contDiffAt i).comp p contDiffAt_fst)

/-- The curve through a unit quaternion `q` along `q` times a unit. -/
def unitCurve (q : ℍ[ℝ]) (l : Fin 3) (s : ℝ) : ℍ[ℝ] :=
  q * ((Real.cos s : ℍ[ℝ]) + Real.sin s • imQuaternion (Pi.single l 1))

theorem unitCurve_zero (q : ℍ[ℝ]) (l : Fin 3) : unitCurve q l 0 = q := by
  simp [unitCurve]

theorem norm_unitCurve {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (l : Fin 3) (s : ℝ) :
    ‖unitCurve q l s‖ = 1 := by
  rw [unitCurve, norm_mul, hq, one_mul]
  refine norm_cos_add_sin (re_imQuaternion _) ?_ s
  fin_cases l <;> ext <;> simp

theorem hasDerivAt_unitCurve (q : ℍ[ℝ]) (l : Fin 3) :
    HasDerivAt (unitCurve q l) (q * imQuaternion (Pi.single l 1)) 0 := by
  have h := ((((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).fun_add
    ((Real.hasDerivAt_sin 0).smul_const (imQuaternion (Pi.single l 1)))).const_mul q)
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, zero_add, one_smul] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    simp [unitCurve, ← Algebra.algebraMap_eq_smul_one])

variable [DecidableEq ι]

omit [Fintype ι] in
theorem hasDerivAt_update_curve {z : ι → ℍ[ℝ]} {j : ι} {c : ℝ → ℍ[ℝ]} {d : ℍ[ℝ]}
    (h : HasDerivAt c d 0) :
    HasDerivAt (fun s => Function.update z j (c s)) (Pi.single j d) 0 := by
  refine hasDerivAt_pi.2 fun i => ?_
  rcases eq_or_ne i j with rfl | hi
  · simpa using h
  · simpa [hi] using hasDerivAt_const (0 : ℝ) (z i)

/-- The sign of the determinant of the extension at a zero is that of the differential in
quaternion coordinates. -/
theorem sign_det_fderiv_coneMap {f : (ι → ℍ[ℝ]) → ι → ℍ[ℝ]} {c z : ι → ℍ[ℝ]}
    (hz : ∀ i, ‖z i‖ = 1) (hfz : ∀ i, ‖f z i‖ = 1) (hf : DifferentiableAt ℝ f z)
    (hrad : ∀ j, ∀ r : ℝ, 0 < r → f (Function.update z j (r • z j)) = f z)
    (M : Matrix (ι × Fin 3) (ι × Fin 3) ℝ)
    (htan : ∀ j l i, HasDerivAt (fun s => f (Function.update z j (unitCurve (z j) l s)) i)
      (f z i * imQuaternion fun m => M (i, m) (j, l)) 0) :
    SignType.sign (fderiv ℝ (coneMap f c) z).det = SignType.sign M.det := by
  have hd : DifferentiableAt ℝ (coneMap f c) z := by
    refine differentiableAt_pi.2 fun i => ?_
    have h1 : DifferentiableAt ℝ (fun y : ι → ℍ[ℝ] => ‖y i‖) z :=
      (differentiableAt_apply (𝕜 := ℝ) i z).norm ℝ fun e => by simpa [e] using hz i
    exact (h1.smul (differentiableAt_pi.1 hf i)).sub_const _
  have key : ∀ (γ : ℝ → ι → ℍ[ℝ]) (v d : ι → ℍ[ℝ]), γ 0 = z → HasDerivAt γ v 0 →
      HasDerivAt (fun s => coneMap f c (γ s)) d 0 → fderiv ℝ (coneMap f c) z v = d := by
    intro γ v d hγ hv h
    have h' := (hγ ▸ hd.hasFDerivAt : HasFDerivAt (coneMap f c) (fderiv ℝ (coneMap f c) z) (γ 0))
    exact (h'.comp_hasDerivAt 0 hv).unique h
  refine sign_det_of_frames _ hz hfz M (fun j => ?_) fun j l => ?_
  · have hv : HasDerivAt (fun s : ℝ => (1 + s) • z j) (z j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (z j)
    refine key (fun s => Function.update z j ((1 + s) • z j)) _ _ (by simp)
      (hasDerivAt_update_curve hv) (hasDerivAt_pi.2 fun i => ?_)
    have ev : ∀ᶠ s : ℝ in nhds 0, (0 : ℝ) < 1 + s :=
      (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num))
    rcases eq_or_ne i j with rfl | hi
    · have h1 := (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (f z i)).sub_const (c i)
      refine (by simpa using h1 : HasDerivAt (fun s : ℝ => (1 + s) • f z i - c i) _ 0)
        |>.congr_of_eventuallyEq (ev.mono fun s hs => ?_)
      simp [coneMap, hrad i _ hs, norm_smul, hz i, abs_of_pos hs]
    · rw [Pi.single_eq_of_ne hi]
      exact (hasDerivAt_const (0 : ℝ) (f z i - c i)).congr_of_eventuallyEq
        (ev.mono fun s hs => by simp [coneMap, hrad j _ hs, hi, hz i])
  · refine key (fun s => Function.update z j (unitCurve (z j) l s)) _ _
      (by simp [unitCurve_zero]) (hasDerivAt_update_curve (hasDerivAt_unitCurve _ l))
      (hasDerivAt_pi.2 fun i => ?_)
    refine ((htan j l i).sub_const (c i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    rcases eq_or_ne i j with rfl | hi
    · simp [coneMap, norm_unitCurve (hz i)]
    · simp [coneMap, hi, hz i]

end Canon.CassonHeegaard

end
