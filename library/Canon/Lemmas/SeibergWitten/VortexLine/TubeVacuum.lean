/-
Vacua in linear tubes.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Vacuum
import Canon.Lemmas.SeibergWitten.VortexLine.FromManifold

/-!
# Vacua in linear tubes

The connection of a vacuum is determined by its spinor. In a linear tube about a zero of order `m`
it is flat.

## Main results

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.form_eq`: the connection in a tube.
* `SeibergWitten.VortexLine.LinearTube.IsAdapted.starCurvature_eq_zero`: it is flat.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {m : ℕ} {z : ℂ}

/-- The derivative of the phase of a power. -/
private theorem hasDerivAt_phase (hz : z ≠ 0) (v : ℂ) :
    HasDerivAt (fun s : ℝ => ((z + s * v) / ‖z + s * v‖) ^ m)
      ((z / ‖z‖) ^ m * (I * (m * (v / z).im : ℝ))) 0 := by
  have hz0 : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have h1 : HasDerivAt (fun s : ℝ => z + s * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add z
  have h2 := (h1.norm_sq.sqrt (by simpa using hz)).ofReal_comp
  simp only [Real.sqrt_sq (norm_nonneg _), ofReal_zero, zero_mul, add_zero] at h2
  have h3 := (h1.div h2 (by simpa using hz)).pow m
  refine h3.congr_deriv ?_
  have h4 : (v * ‖z‖ - z * (inner ℝ z v / ‖z‖ : ℝ)) / (‖z‖ : ℂ) ^ 2 =
      z / ‖z‖ * (I * ((v / z).im : ℝ)) := by
    have h5 : conj z ≠ 0 := by simpa using hz
    have h6 : (‖z‖ : ℂ) ^ 2 = z * conj z := (mul_conj' z).symm
    rw [ofReal_div, Complex.inner, re_eq_add_conj, im_eq_sub_conj, map_mul, map_div₀, conj_conj]
    field_simp
    rw [h6]
    ring
  cases m with
  | zero => simp
  | succ m =>
    simp only [Pi.div_apply, ofReal_zero, zero_mul, add_zero, Nat.add_sub_cancel,
      mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    rw [h4, pow_succ]
    push_cast
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {p : ℝ × ℂ}

/-- The Dirac operator in a tube, on spinors without the part `β`. -/
private theorem dirac_eq (hT : T.IsAdapted he u v b)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hp : ‖p.2‖ < T.radius)
    (a : Fin 3 → ℝ) {ψ : ℍ[ℝ]} {dψ : Fin 3 → ℍ[ℝ]} (hψ : secondValue ψ = 0)
    (hdψ : ∀ k, secondValue (dψ k) = 0) :
    firstValue (dirac he u (T p) a ψ dψ) =
        -I * (firstValue (dψ 0) + I * ((a 0 + T.rotation p.1) / 2 : ℝ) * firstValue ψ) ∧
      secondValue (dirac he u (T p) a ψ dψ) = -(firstValue (dψ 1) + I * firstValue (dψ 2) +
        I / 2 * (a 1 + I * a 2) * firstValue ψ) := by
  have h1 := LinearTube.frameDeriv_eq_zero (f := fun y => imQ (direction he u y))
    ((imQCLM.contMDiff.comp hn).mdifferentiableAt (by simp))
    (fun p hp => congrArg imQ (hT.direction_eq p hp)) hp
  have h2 (k : Fin 3) : (spinCoeff he k (T p)).re = 0 ∧
      (spinCoeff he k (T p)).imI = frameLeviCivitaCoeff he k 1 2 (T p) ∧
      (spinCoeff he k (T p)).imJ = frameLeviCivitaCoeff he k 2 0 (T p) ∧
      (spinCoeff he k (T p)).imK = frameLeviCivitaCoeff he k 0 1 (T p) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h3, h4⟩ : ψ.re = 0 ∧ ψ.imI = 0 := Complex.ext_iff.1 hψ
  have h5 (k : Fin 3) : (dψ k).re = 0 ∧ (dψ k).imI = 0 := Complex.ext_iff.1 (hdψ k)
  constructor
  · apply Complex.ext <;> simp [dirac, spinorDeriv, clifford, Fin.sum_univ_three, firstValue_apply,
      h1, h2, h3, h4, h5, frameLeviCivitaCoeff, LinearTube.structureFunction_apply hp,
      hT.direction_eq p hp, imQ_re, imQ_imI, imQ_imJ, imQ_imK, flow]
    all_goals ring
  · apply Complex.ext <;> simp [dirac, spinorDeriv, clifford, Fin.sum_univ_three, firstValue_apply,
      secondValue_apply, h1, h2, h3, h4, h5, frameLeviCivitaCoeff,
      LinearTube.structureFunction_apply hp, hT.direction_eq p hp, imQ_re, imQ_imI, imQ_imJ,
      imQ_imK, flow]
    all_goals ring

/-- The spinors without the part `β`. -/
private theorem exists_clm_eq : ∃ L : ℂ →L[ℝ] ℍ[ℝ], ∀ w, (L w).re = 0 ∧ (L w).imI = 0 ∧
    (L w).imJ = w.re ∧ (L w).imK = -w.im := by
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℍ[ℝ], k.re = 0 ∧ k.imI = 0 ∧ k.imJ = 0 ∧ k.imK = 1 :=
    ⟨⟨0, 0, 0, 1⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨reCLM.smulRight j - imCLM.smulRight k, fun w => ?_⟩
  rw [show (reCLM.smulRight j - imCLM.smulRight k : ℂ →L[ℝ] ℍ[ℝ]) w = w.re • j - w.im • k from rfl]
  simp [hj, hk]

private theorem eventually_line {R : ℝ} (h0 : p.2 ≠ 0) (hp : ‖p.2‖ < R) (w : ℝ × ℂ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (p + s • w).2 ≠ 0 ∧ ‖(p + s • w).2‖ < R := by
  have h1 : Continuous fun s : ℝ => (p + s • w).2 := by fun_prop
  exact (h1.continuousAt.eventually_ne (by simpa using h0)).and
    (h1.norm.continuousAt.eventually_lt_const (by simpa using hp))

/-- **The connection of a vacuum in a tube** is determined by the order of the zero. -/
theorem LinearTube.IsAdapted.form_eq (hT : T.IsAdapted he u v b)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {S : Set Y} (hS : IsClosed S)
    {x : MonopoleFloer.Field Y} (hx : IsVacuum he u v S x)
    (hTS : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < T.radius → T p ∉ S)
    (hx' : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < T.radius →
      x.2 (T p) = ⟨0, 0, ((p.2 / ‖p.2‖) ^ m).re, -((p.2 / ‖p.2‖) ^ m).im⟩)
    (h0 : p.2 ≠ 0) (hp : ‖p.2‖ < T.radius) :
    x.1 (T p) = ![-(2 * (conj (m * I / conj p.2) * flow (T.rotation p.1) (T.shear p.1) p.2).re +
      T.rotation p.1), -2 * (m * I / conj p.2).re, -2 * (m * I / conj p.2).im] := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) x.2 (T p) :=
    (hx.contMDiffOn_spinor.contMDiffAt (hS.isOpen_compl.mem_nhds (hTS p h0 hp))).mdifferentiableAt
      (by simp)
  obtain ⟨L, hL⟩ := exists_clm_eq
  have hxL (p : ℝ × ℂ) (h0 : p.2 ≠ 0) (hp : ‖p.2‖ < T.radius) :
      x.2 (T p) = L ((p.2 / ‖p.2‖) ^ m) := by
    obtain ⟨h1, h2, h3, h4⟩ := hL ((p.2 / ‖p.2‖) ^ m)
    rw [hx' p h0 hp]
    exact Quaternion.ext _ _ h1.symm h2.symm h3.symm h4.symm
  set c : ℂ := (p.2 / ‖p.2‖) ^ m with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ (div_ne_zero h0 (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)))
  have h2 (k : Fin 3) : frameDeriv e k x.2 (T p) =
      L (c * (I * (m * ((T.field k p).2 / p.2).im : ℝ))) := by
    rw [LinearTube.frameDeriv_apply h1 hp]
    have h3 : DifferentiableAt ℝ (fun p => x.2 (T p)) p :=
      (h1.comp p ((LinearTube.contMDiffAt hp).mdifferentiableAt (by simp))).differentiableAt
    have h4 : HasDerivAt (fun s : ℝ => p + s • T.field k p) (T.field k p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T.field k p)).const_add p
    have h5 := h3.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h4 (by simp)
    have h6 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_phase (m := m) h0 (T.field k p).2)
    refine h5.unique (h6.congr_of_eventuallyEq ?_)
    filter_upwards [eventually_line h0 hp (T.field k p)] with s hs
    refine (hxL _ hs.1 hs.2).trans ?_
    simp
  have hL' (w : ℂ) : firstValue (L w) = w ∧ secondValue (L w) = 0 :=
    ⟨Complex.ext (hL w).2.2.1 (neg_eq_iff_eq_neg.2 (hL w).2.2.2), Complex.ext (hL w).1 (hL w).2.1⟩
  have h3 := dirac_eq hT hn hp (x.1 (T p)) (ψ := x.2 (T p))
    (dψ := fun k => frameDeriv e k x.2 (T p)) (by rw [hxL p h0 hp, (hL' _).2])
      (fun k => by rw [h2, (hL' _).2])
  rw [hx.dirac_eq_zero _ (hTS p h0 hp), map_zero, map_zero, h2, h2, h2, hxL p h0 hp, (hL' _).1,
    (hL' _).1, (hL' _).1, (hL' _).1, ← hc] at h3
  obtain ⟨h4, h5⟩ := h3
  have h6 : m * (flow (T.rotation p.1) (T.shear p.1) p.2 / p.2).im +
      (x.1 (T p) 0 + T.rotation p.1) / 2 = 0 := by
    have h7 : c * ((m * (flow (T.rotation p.1) (T.shear p.1) p.2 / p.2).im +
        (x.1 (T p) 0 + T.rotation p.1) / 2 : ℝ) : ℂ) = 0 := by
      have h8 : (T.field 0 p).2 = flow (T.rotation p.1) (T.shear p.1) p.2 := rfl
      rw [h8] at h4
      push_cast at h4 ⊢
      linear_combination -h4 + c * (m * (flow (T.rotation p.1) (T.shear p.1) p.2 / p.2).im +
        (x.1 (T p) 0 + T.rotation p.1) / 2) * I_mul_I
    exact_mod_cast (mul_eq_zero.1 h7).resolve_left hc0
  have h7 : (x.1 (T p) 1 + I * x.1 (T p) 2 : ℂ) = -2 * (m * I / conj p.2) := by
    have h8 : (T.field 1 p).2 = 1 ∧ (T.field 2 p).2 = I := ⟨rfl, rfl⟩
    rw [h8.1, h8.2] at h5
    have h9 : ((1 / p.2).im + I * (I / p.2).im : ℂ) = I / conj p.2 := by
      have h10 : conj p.2 ≠ 0 := by simpa using h0
      rw [im_eq_sub_conj, im_eq_sub_conj, map_div₀, map_div₀, map_one, conj_I]
      field_simp
      ring_nf
      simp
      ring
    refine mul_left_cancel₀ (mul_ne_zero (div_ne_zero I_ne_zero two_ne_zero) hc0) ?_
    push_cast at h5
    rw [mul_div_assoc, ← h9]
    linear_combination h5
  have h8 : (conj (m * I / conj p.2) * flow (T.rotation p.1) (T.shear p.1) p.2).re =
      m * (flow (T.rotation p.1) (T.shear p.1) p.2 / p.2).im := by
    have h9 (w : ℂ) : conj (m * I / conj p.2) * w = -(I * ((m : ℝ) * (w / p.2))) := by
      simp
      ring
    rw [h9, neg_re, I_mul_re, neg_neg, im_ofReal_mul]
  funext k
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, h8]
    linarith
  · have h9 := congrArg re h7
    rw [show (-2 : ℂ) = (-2 : ℝ) by norm_num, re_ofReal_mul, add_re, I_mul_re, ofReal_re, ofReal_im,
      neg_zero, add_zero] at h9
    exact h9
  · have h9 := congrArg im h7
    rw [show (-2 : ℂ) = (-2 : ℝ) by norm_num, im_ofReal_mul, add_im, I_mul_im, ofReal_re, ofReal_im,
      zero_add] at h9
    exact h9

/-- The connection of a vacuum in a tube is flat. -/
theorem LinearTube.IsAdapted.starCurvature_eq_zero (hT : T.IsAdapted he u v b)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {S : Set Y} (hS : IsClosed S)
    {x : MonopoleFloer.Field Y} (hx : IsVacuum he u v S x)
    (hTS : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < T.radius → T p ∉ S)
    (hx' : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < T.radius →
      x.2 (T p) = ⟨0, 0, ((p.2 / ‖p.2‖) ^ m).re, -((p.2 / ‖p.2‖) ^ m).im⟩)
    (h0 : p.2 ≠ 0) (hp : ‖p.2‖ < T.radius) : starCurvature he u x.1 (T p) = 0 := by
  have h1 (p : ℝ × ℂ) (h0 : p.2 ≠ 0) (hp : ‖p.2‖ < T.radius) :=
    hT.form_eq hn hS hx hTS hx' h0 hp
  have h2 (k j : Fin 3) {d : ℝ}
      (hd : HasDerivAt (fun s : ℝ => x.1 (T (p + s • T.field k p)) j) d 0) :
      frameDeriv e k (fun y => x.1 y j) (T p) = d := by
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => x.1 y j) (T p) :=
      (contMDiffAt_pi_space.1 (hx.contMDiffOn_form.contMDiffAt
        (hS.isOpen_compl.mem_nhds (hTS p h0 hp))) j).mdifferentiableAt (by simp)
    rw [LinearTube.frameDeriv_apply h3 hp]
    have h4 : DifferentiableAt ℝ (fun p => x.1 (T p) j) p :=
      (h3.comp p ((LinearTube.contMDiffAt hp).mdifferentiableAt (by simp))).differentiableAt
    have h5 : HasDerivAt (fun s : ℝ => p + s • T.field k p) (T.field k p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T.field k p)).const_add p
    exact (h4.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h5 (by simp)).unique hd
  set K : ℂ := -(m * I / conj p.2 ^ 2) with hK
  set G : ℂ := m * I / conj p.2 with hG
  have hx1 : x.1 (T p) 1 = -2 * G.re ∧ x.1 (T p) 2 = -2 * G.im := by
    rw [h1 p h0 hp]
    exact ⟨rfl, rfl⟩
  have hv (v : ℂ) : HasDerivAt (fun s : ℝ => p.2 + s * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add p.2
  have h3 (v : ℂ) : HasDerivAt (fun s : ℝ => m * I / conj (p.2 + s * v)) (K * conj v) 0 := by
    have h4 : HasDerivAt (fun s : ℝ => conj (p.2 + s * v)) (conj v) 0 :=
      conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hv v)
    refine ((hasDerivAt_const (0 : ℝ) (m * I)).div h4 (by simpa using h0)).congr_deriv ?_
    simp [hK]
    ring
  have h4 (k : Fin 3) :
      frameDeriv e k (fun y => x.1 y 1) (T p) = -2 * (K * conj (T.field k p).2).re ∧
      frameDeriv e k (fun y => x.1 y 2) (T p) = -2 * (K * conj (T.field k p).2).im := by
    constructor
    · refine h2 k 1 (((reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (h3 (T.field k p).2)).const_mul (-2)).congr_of_eventuallyEq ?_)
      filter_upwards [eventually_line h0 hp (T.field k p)] with s hs
      rw [h1 _ hs.1 hs.2]
      simp
    · refine h2 k 2 (((imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (h3 (T.field k p).2)).const_mul (-2)).congr_of_eventuallyEq ?_)
      filter_upwards [eventually_line h0 hp (T.field k p)] with s hs
      rw [h1 _ hs.1 hs.2]
      simp
  have h5 (v : ℂ) (k : Fin 3) (hk : T.field k p = (0, v)) :
      frameDeriv e k (fun y => x.1 y 0) (T p) =
      -(2 * (conj (K * conj v) * flow (T.rotation p.1) (T.shear p.1) p.2 +
        conj G * flow (T.rotation p.1) (T.shear p.1) v).re) := by
    have h6 : HasDerivAt (fun s : ℝ => flow (T.rotation p.1) (T.shear p.1) (p.2 + s * v))
        (flow (T.rotation p.1) (T.shear p.1) v) 0 := by
      have h7 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
        (flow (T.rotation p.1) (T.shear p.1) v)).const_add (flow (T.rotation p.1) (T.shear p.1) p.2)
      refine (h7.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp [flow]
      ring
    have h7 := (conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3 v)).mul h6
    refine h2 k 0 ((((reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h7).const_mul 2).add_const
      (T.rotation p.1)).neg.congr_deriv ?_ |>.congr_of_eventuallyEq ?_)
    · simp [hG]
    · filter_upwards [eventually_line h0 hp (T.field k p)] with s hs
      rw [h1 _ hs.1 hs.2]
      simp [hk]
  have h6 := LinearTube.frameDeriv_eq_zero (hn.mdifferentiableAt (by simp)) hT.direction_eq hp
  have h7 : T.field 0 p = (1, flow (T.rotation p.1) (T.shear p.1) p.2) ∧ T.field 1 p = (0, 1) ∧
      T.field 2 p = (0, I) := ⟨rfl, rfl, rfl⟩
  have h8 : starCurvature he u x.1 (T p) = fun k =>
      frameDeriv e (k + 1) (fun y => x.1 y (k + 2)) (T p) -
      frameDeriv e (k + 2) (fun y => x.1 y (k + 1)) (T p) -
        ∑ l, structureFunction he (k + 1) (k + 2) l (T p) * x.1 (T p) l := by
    funext k
    simp [starCurvature, curvature, h6]
  rw [h8]
  funext k
  fin_cases k <;> simp [Fin.sum_univ_three, LinearTube.structureFunction_apply hp, hx1, h4,
    h5 _ _ h7.2.1, h5 _ _ h7.2.2, h7]
  all_goals ring

end SeibergWitten.VortexLine
