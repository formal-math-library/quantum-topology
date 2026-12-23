/-
The energy identity for solutions in a tube whose flow has a shear.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearVortex
import Canon.Lemmas.SeibergWitten.VortexLine.Along
import Canon.Lemmas.SeibergWitten.VortexLine.TubeSolution

/-!
# The energy identity in a tube with a shear

Consider a solution in a tube with the linear flow `c z̄`. Its electric field, the covariant
derivative of its section along the line and the antiholomorphic derivative in the plane are given
by the other fields; the sum of the squares of their norms is a derivative, up to small terms.

## Main definitions

* `SeibergWitten.VortexLine.electricField`, `SeibergWitten.VortexLine.timeDerivative`.

## Main results

* `SeibergWitten.VortexLine.energy_identity`: **the identity.**
* `SeibergWitten.VortexLine.IsTubeSolution.electricField_eq`,
  `SeibergWitten.VortexLine.IsTubeSolution.timeDerivative_eq`: its hypotheses hold for solutions.
-/

open Complex Set Metric SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- The electric field of a connection with the part `S` along the time and the derivative `q'` of
the part along the plane. -/
def electricField (S : ℂ → ℝ) (q' : ℂ → ℂ) (z : ℂ) : ℂ :=
  q' z - 2 * wirtingerBar (fun w => (S w : ℂ)) z

/-- The covariant derivative along the time of a section with the derivative `α'`. -/
def timeDerivative (S : ℂ → ℝ) (α α' : ℂ → ℂ) (z : ℂ) : ℂ := α' z - I * S z * α z

variable {κ ρ c : ℝ} {S : ℂ → ℝ} {q α b q' α' b' : ℂ → ℂ} {z : ℂ}

/-- **The energy identity** at a point: on the right there are derivatives in the plane, terms which
are derivatives along the line, and small terms. -/
theorem energy_identity
    (hS : DifferentiableAt ℝ S z) (hα : DifferentiableAt ℝ α z) (hb : DifferentiableAt ℝ b z)
    (hα' : DifferentiableAt ℝ α' z) {F β : ℝ}
    (h1 : electricField S q' z = -(2 * κ * conj (α z) * b z) - I * c * conj z * F)
    (h2 : timeDerivative S α α' z = -(I * del q b z) - along q α (c * conj z) z)
    (h3 : F = κ * (1 - ‖α z‖ ^ 2 + β))
    (h4 : timeDerivative S b b' z = -(I * ρ ^ 2 * dbar q α z) - along q b (c * conj z) z) :
    ((‖electricField S q' z‖ ^ 2 + 2 * κ * ‖timeDerivative S α α' z‖ ^ 2 +
        2 * κ * ρ ^ 2 * ‖dbar q α z‖ ^ 2 : ℝ) : ℂ) =
      2 * κ * (wirtingerBar (fun w => (2 * I * conj (b w) - c * w * conj (α w)) *
          timeDerivative S α α' w) z +
        ((-(I * conj (b' z)) + c * z / 2 * conj (α' z)) * dbar q α z +
          (-(I * conj (b z)) + c * z / 2 * conj (α z)) * (dbar q α' z - I * q' z * α z)) +
        I * c * z / 2 * electricField S q' z +
        (-(I * conj (along q b (c * conj z) z) * dbar q α z) -
          c * z / 2 * conj (timeDerivative S α α' z) * dbar q α z -
          c * conj z / 2 * conj (dbar q α z) * timeDerivative S α α' z +
          I * c * z / 2 * β * electricField S q' z)) := by
  have hSc : DifferentiableAt ℝ (fun w => (S w : ℂ)) z := ofRealCLM.differentiableAt.comp z hS
  have hbc : DifferentiableAt ℝ (fun w => conj (b w)) z := conjCLE.differentiableAt.comp z hb
  have hαc : DifferentiableAt ℝ (fun w => conj (α w)) z := conjCLE.differentiableAt.comp z hα
  have hid : DifferentiableAt ℝ (fun w : ℂ => (c : ℂ) * w) z := by fun_prop
  have e1 : wirtingerBar (timeDerivative S α α') z = wirtingerBar α' z -
      I * (wirtingerBar (fun w => (S w : ℂ)) z * α z + S z * wirtingerBar α z) := by
    have h := (wirtinger_add hα' ((hSc.fun_mul hα).const_mul (-I))).2
    rw [(wirtinger_const_mul (-I) (hSc.fun_mul hα)).2, (wirtinger_mul hSc hα).2] at h
    rw [show timeDerivative S α α' = fun w => α' w + -I * (S w * α w) by
      funext w; rw [timeDerivative]; ring, h]
    ring
  have e2 : wirtingerBar (fun w => 2 * I * conj (b w) - c * w * conj (α w)) z =
      2 * I * conj (wirtinger b z) - c * z * conj (wirtinger α z) := by
    have h := (wirtinger_add (hbc.const_mul (2 * I)) ((hid.fun_mul hαc).const_mul (-1))).2
    have h' : wirtingerBar (fun w : ℂ => (c : ℂ) * w) z = 0 :=
      (wirtinger_of_differentiableAt (by fun_prop)).2
    rw [(wirtinger_const_mul (-1) (hid.fun_mul hαc)).2, (wirtinger_mul hid hαc).2,
      (wirtinger_const_mul _ hbc).2, (wirtinger_conj hb).2, (wirtinger_conj hα).2, h'] at h
    rw [show (fun w => 2 * I * conj (b w) - c * w * conj (α w)) = fun w => 2 * I * conj (b w) +
      -1 * (c * w * conj (α w)) by funext w; ring, h]
    ring
  have hE1 : DifferentiableAt ℝ (timeDerivative S α α') z := by
    exact hα'.sub ((hSc.const_mul I).mul hα)
  rw [(wirtinger_mul ((hbc.const_mul (2 * I)).fun_sub (hid.fun_mul hαc)) hE1).2, e1, e2]
  push_cast
  rw [← mul_conj', ← mul_conj', ← mul_conj']
  have h1' := congrArg conj h1
  have h2' := congrArg conj h2
  have h4' := congrArg conj h4
  have h3' : (F : ℂ) = κ * (1 - α z * conj (α z) + β) := by
    rw [h3, mul_conj']
    push_cast
    ring
  simp only [timeDerivative, electricField, along, del, dbar, map_sub, map_mul, map_neg, map_add,
    map_div₀, conj_conj, conj_I, conj_ofReal, map_ofNat, map_pow] at h1' h2' h4' ⊢
  linear_combination (q' z - 2 * wirtingerBar (fun w => (S w : ℂ)) z) * h1' +
    2 * κ * (α' z - I * S z * α z) * h2' +
    I * c * z * (q' z - 2 * wirtingerBar (fun w => (S w : ℂ)) z) * h3' +
    2 * κ * I * (2 * wirtingerBar α z - I * q z * α z) * h4' +
    2 * κ * (-(q' z * α z * conj (b z)) + 2 * wirtingerBar (fun w => (S w : ℂ)) z * α z *
      conj (b z) - 2 * I * α z * ρ ^ 2 * q z * conj (wirtingerBar α z) +
      2 * I * conj (α z) * ρ ^ 2 * wirtingerBar α z * conj (q z) -
      I ^ 2 * α z * conj (α z) * ρ ^ 2 * q z * conj (q z) +
      4 * ρ ^ 2 * wirtingerBar α z * conj (wirtingerBar α z)) * I_sq

/-- The Wirtinger derivatives of the real part. -/
theorem wirtinger_re {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) :
    wirtinger (fun w => ((f w).re : ℂ)) z = (wirtinger f z + conj (wirtingerBar f z)) / 2 ∧
      wirtingerBar (fun w => ((f w).re : ℂ)) z = (wirtingerBar f z + conj (wirtinger f z)) / 2 := by
  have hc : DifferentiableAt ℝ (fun w => conj (f w)) z := conjCLE.differentiableAt.comp z hf
  have h := wirtinger_const_mul 2⁻¹ (hf.fun_add hc)
  rw [(wirtinger_add hf hc).1, (wirtinger_add hf hc).2, (wirtinger_conj hf).1,
    (wirtinger_conj hf).2] at h
  rw [show (fun w => ((f w).re : ℂ)) = fun w => 2⁻¹ * (f w + conj (f w)) by
    funext w; rw [re_eq_add_conj]; ring, h.1, h.2]
  constructor <;> ring

/-- The term of the identity with the electric field is a derivative along the line, up to one in
the plane: by the equation of Faraday the electric field changes the curvature in the plane. -/
theorem re_mul_electricField (hS : ContDiff ℝ ∞ S) (hq' : DifferentiableAt ℝ q' z) :
    (I * c * z / 2 * electricField S q' z).re = c / 4 * (z ^ 2).re * (2 * (wirtinger q' z).im) -
      c / 2 * (wirtinger (fun w => ((w ^ 2).re : ℂ) * electricField S q' w) z).im := by
  have hE : electricField S q' = fun w =>
      q' w + 2 * wirtingerBar (fun x => ((-S x : ℝ) : ℂ)) w := by
    funext w
    have h : wirtingerBar (fun x => ((-S x : ℝ) : ℂ)) w =
        -wirtingerBar (fun x => (S x : ℂ)) w := by
      simp only [wirtingerBar, ofReal_neg, fderiv_fun_neg, neg_apply]
      ring
    rw [h, electricField]
    ring
  have h1 := im_wirtinger_add hq' (contDiff_infty.1 hS.neg 2).contDiffAt
  rw [← hE] at h1
  have h2 : DifferentiableAt ℝ (electricField S q') z :=
    hq'.fun_sub ((((contDiff_wirtinger (ofRealCLM.contDiff.comp hS)).2).differentiable
      (by simp) z).const_mul 2)
  have h3 : DifferentiableAt ℝ (fun w : ℂ => ((w ^ 2).re : ℂ)) z := by
    have h := (ofRealCLM.comp reCLM).differentiableAt (x := z ^ 2)
    exact h.comp z (by fun_prop : DifferentiableAt ℝ (fun w : ℂ => w ^ 2) z)
  have h4 : wirtinger (fun w : ℂ => ((w ^ 2).re : ℂ)) z = z := by
    have h5 := wirtinger_of_differentiableAt (f := fun w : ℂ => w ^ 2) (z := z) (by fun_prop)
    rw [(wirtinger_re (by fun_prop)).1, h5.1, h5.2]
    simp
  rw [(wirtinger_mul h3 h2).1, h4, add_im, im_ofReal_mul, ← h1]
  simp
  ring

section Tube

variable {K d t : ℝ} {s : ℝ → ℂ → ℝ} {q α b : ℝ → ℂ → ℂ}

/-- The part of the connection along the time, for a linear flow with the shear `c`. -/
def timePart (c : ℝ) (s : ℂ → ℝ) (q : ℂ → ℂ) (z : ℂ) : ℝ := s z - c * (q z * z).re

/-- The slices of a smooth family. -/
theorem contDiffAt_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℝ → ℂ → V}
    (hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) {p | ‖p.2‖ < d}) (t : ℝ) (hz : ‖z‖ < d) :
    ContDiffAt ℝ ∞ (x t) z :=
  (hx.contDiffAt (x := (t, z))
    ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hz)).comp z
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The electric field of a solution. -/
theorem IsTubeSolution.electricField_eq
    (h : IsTubeSolution κ K ρ d (fun _ => 0) (fun _ => c) s q α b) (hz : ‖z‖ < d) :
    electricField (timePart c (s t) (q t)) (fun w => deriv (fun t' => q t' w) t) z =
      -(2 * κ * conj (α t z) * b t z) - I * c * conj z * (2 * (wirtinger (q t) z).im : ℝ) := by
  have h1 := h.curvature_line t z hz
  have hq := (contDiffAt_slice h.contDiffOn_connection t hz).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun w => (s t w : ℂ)) z := ofRealCLM.differentiableAt.comp z
    ((contDiffAt_slice h.contDiffOn_line t hz).differentiableAt (by simp))
  have h2 : wirtingerBar (fun w => (timePart c (s t) (q t) w : ℂ)) z =
      wirtingerBar (fun w => (s t w : ℂ)) z - c * ((wirtingerBar (q t) z * z +
        conj (wirtinger (q t) z * z + q t z)) / 2) := by
    have hid : DifferentiableAt ℝ (fun w : ℂ => w) z := differentiableAt_id
    have hqz : DifferentiableAt ℝ (fun w => q t w * w) z := hq.fun_mul hid
    have hre : DifferentiableAt ℝ (fun w => ((q t w * w).re : ℂ)) z :=
      (ofRealCLM.comp reCLM).differentiableAt.comp z hqz
    have h3 := (wirtinger_add hs (hre.const_mul (-c : ℂ))).2
    have h4 := wirtinger_of_differentiableAt (f := fun w : ℂ => w) (z := z) differentiableAt_id
    rw [(wirtinger_const_mul _ hre).2, (wirtinger_re hqz).2, (wirtinger_mul hq hid).1,
      (wirtinger_mul hq hid).2, h4.1, h4.2, (hasDerivAt_id' z).deriv, mul_one, mul_zero,
      add_zero] at h3
    rw [show (fun w => (timePart c (s t) (q t) w : ℂ)) = fun w => (s t w : ℂ) +
      -c * ((q t w * w).re : ℂ) by funext w; rw [timePart, ofReal_sub, ofReal_mul]; ring, h3]
    ring
  have h3 : ((2 * (wirtinger (q t) z).im : ℝ) : ℂ) * I =
      wirtinger (q t) z - conj (wirtinger (q t) z) := (sub_conj _).symm
  rw [electricField, h2, ← h1, fderiv_apply_eq, flow]
  simp only [map_add, map_mul, conj_conj, conj_I, ofReal_zero, map_zero, conj_ofReal]
  linear_combination (c : ℂ) * conj z * h3

/-- The covariant derivatives of the sections along the line. -/
theorem IsTubeSolution.timeDerivative_eq
    (h : IsTubeSolution κ K ρ d (fun _ => 0) (fun _ => c) s q α b) (hz : ‖z‖ < d) :
    timeDerivative (timePart c (s t) (q t)) (α t) (fun w => deriv (fun t' => α t' w) t) z =
        -(I * del (q t) (b t) z) - along (q t) (α t) (c * conj z) z ∧
      timeDerivative (timePart c (s t) (q t)) (b t) (fun w => deriv (fun t' => b t' w) t) z =
        -(I * ρ ^ 2 * dbar (q t) (α t) z) - along (q t) (b t) (c * conj z) z := by
  have h1 := h.deriv_first t z hz
  have h2 := h.deriv_second t z hz
  have h3 : (conj (q t z) * (c * conj z)).re = c * (q t z * z).re := by
    rw [mul_left_comm, re_ofReal_mul, ← map_mul, conj_re]
  have h4 : flow 0 (c : ℂ) z = c * conj z := by simp [flow]
  rw [h4] at h1 h2
  rw [mul_assoc I (ρ ^ 2 : ℂ), ← h1, ← h2, along_eq, along_eq, h3, timeDerivative, timeDerivative,
    timePart, ofReal_zero, add_zero]
  push_cast
  constructor
  · linear_combination (deriv (fun t' => α t' z) t + fderiv ℝ (α t) z (c * conj z) -
      I * s t z * α t z) * I_sq
  · linear_combination (deriv (fun t' => b t' z) t + fderiv ℝ (b t) z (c * conj z) -
      I * s t z * b t z) * I_sq

end Tube

end SeibergWitten.VortexLine
