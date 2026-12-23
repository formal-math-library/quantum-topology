/-
Covariant derivatives in coordinates and in a frame.
-/
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Gauge.NahmPole.Covariance.Coordinates
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.FrameCalculus

/-!
# Coordinates and frames

For a frame `E` and the components `p_a = ∑ E^μ_a p_μ` of one-forms the covariant derivative along
`E_a` is `∑ E^μ_a D_μ`.  The commutator of two of them is a derivative along the frame plus the
commutator with the frame components of the coordinate curvature, which satisfies Bianchi's
identity.

## Main definitions

* `KapustinWitten.StatementNotions.coordCurv`: the curvature in coordinates.
* `KapustinWitten.StatementNotions.coordDiff`: the covariant exterior derivative of a one-form.
* `KapustinWitten.StatementNotions.structureConst`: the structure functions of a frame.

## Main results

* `KapustinWitten.StatementNotions.covDeriv_sum_smul`: the derivative of a combination.
* `KapustinWitten.StatementNotions.covDeriv_covDeriv_sub`: the commutator in a frame.
* `KapustinWitten.StatementNotions.coordCurv_bianchi`: Bianchi's identity.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {A Φ : Coord → Fin 4 → 𝔸}
  {E : Coord → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coord}

/-- The coordinate frame. -/
def coordFrame : Coord → Matrix (Fin 4) (Fin 4) ℝ :=
  fun _ => 1

theorem contDiffOn_coordFrame (μ a : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => coordFrame z μ a) U :=
  contDiffOn_const

theorem frameVec_coordFrame (μ : Fin 4) (z : Coord) :
    frameVec coordFrame μ z = Pi.single μ 1 := by
  ext ν
  simp [frameVec, coordFrame, Matrix.one_apply, Pi.single_apply]

theorem frameDeriv_coordFrame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 4)
    (f : Coord → F) (z : Coord) :
    frameDeriv coordFrame μ f z = fderiv ℝ f z (Pi.single μ 1) := by
  rw [frameDeriv, frameVec_coordFrame]

/-- The derivative along a vector of the frame is a combination of partial derivatives. -/
theorem frameDeriv_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : Fin 4)
    (f : Coord → F) (z : Coord) :
    frameDeriv E a f z = ∑ μ, E z μ a • frameDeriv coordFrame μ f z := by
  simp only [frameDeriv_coordFrame]
  rw [frameDeriv]
  conv_lhs => rw [pi_eq_sum_univ' (frameVec E a z)]
  simp [map_sum, map_smul, frameVec]

/-- The components of the commutator of two vectors of the frame. -/
def frameBracket (E : Coord → Matrix (Fin 4) (Fin 4) ℝ) (a b μ : Fin 4) (z : Coord) : ℝ :=
  frameDeriv E a (fun w => E w μ b) z - frameDeriv E b (fun w => E w μ a) z

/-- The structure functions of a frame. -/
def structureConst (E : Coord → Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) (z : Coord) : ℝ :=
  ∑ μ, (E z)⁻¹ c μ * frameBracket E a b μ z

theorem frameBracket_eq (hE : ∀ z ∈ U, (E z).det ≠ 0) {z : Coord} (hz : z ∈ U) (a b μ : Fin 4) :
    frameBracket E a b μ z = ∑ c, structureConst E a b c z * E z μ c := by
  simp only [structureConst, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single μ]
  · rw [← mul_one (frameBracket E a b μ z)]
    have h : ∑ c, E z μ c * (E z)⁻¹ c μ = 1 := by
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hE z hz)),
        Matrix.one_apply_eq]
    conv_lhs => rw [← h]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  · intro ν _ hν
    have h : ∑ c, E z μ c * (E z)⁻¹ c ν = 0 := by
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hE z hz)),
        Matrix.one_apply_ne' hν]
    calc ∑ c, (E z)⁻¹ c ν * frameBracket E a b ν z * E z μ c
        = frameBracket E a b ν z * ∑ c, E z μ c * (E z)⁻¹ c ν := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by rw [h, mul_zero]
  · simp

theorem contDiffOn_structureConst (hU : IsOpen U) (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E z μ a) U)
    (hd : ∀ z ∈ U, (E z).det ≠ 0) (a b c : Fin 4) :
    ContDiffOn ℝ ∞ (structureConst E a b c) U :=
  ContDiffOn.sum fun μ _ => (contDiffOn_inv_apply hE hd c μ).mul
    ((contDiffOn_frameDeriv hU hE (hE μ b) a).sub (contDiffOn_frameDeriv hU hE (hE μ a) b))

/-- The components of a one-form in a frame. -/
theorem covDeriv_pullOne (a : Fin 4) (f : Coord → 𝔸) (z : Coord) :
    covDeriv E (fun w => pullOne (E w)ᵀ (A w)) a f z =
      ∑ μ, E z μ a • covDeriv coordFrame A μ f z := by
  simp only [covDeriv, smul_add, Finset.sum_add_distrib, ← frameDeriv_eq_sum, pullOne,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    smul_sub, Finset.sum_sub_distrib]

/-- The derivative along the frame of a combination. -/
theorem covDeriv_sum_smul {ι : Type*} [Fintype ι] {c : ι → Coord → ℝ} {f : ι → Coord → 𝔸}
    {z : Coord} (hc : ∀ i, DifferentiableAt ℝ (c i) z) (hf : ∀ i, DifferentiableAt ℝ (f i) z)
    (a : Fin 4) :
    covDeriv E (fun w => pullOne (E w)ᵀ (A w)) a (fun w => ∑ i, c i w • f i w) z =
      ∑ i, frameDeriv E a (c i) z • f i z +
        ∑ i, ∑ μ, (E z μ a * c i z) • covDeriv coordFrame A μ (f i) z := by
  rw [covDeriv_sum Finset.univ fun i _ => (hc i).fun_smul (hf i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covDeriv_smul (hc i) (hf i), covDeriv_pullOne, Finset.smul_sum]
  simp only [smul_smul, mul_comm]

/-- The curvature of a connection in coordinates. -/
def coordCurv (A : Coord → Fin 4 → 𝔸) (μ ν : Fin 4) (z : Coord) : 𝔸 :=
  frameDeriv coordFrame μ (fun w => A w ν) z - frameDeriv coordFrame ν (fun w => A w μ) z +
    (A z μ * A z ν - A z ν * A z μ)

/-- The covariant exterior derivative of a one-form in coordinates. -/
def coordDiff (A Φ : Coord → Fin 4 → 𝔸) (μ ν : Fin 4) (z : Coord) : 𝔸 :=
  covDeriv coordFrame A μ (fun w => Φ w ν) z - covDeriv coordFrame A ν (fun w => Φ w μ) z

/-- Partial derivatives of a smooth function commute. -/
theorem frameDeriv_coordFrame_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hU : IsOpen U) {f : Coord → F} (hf : ContDiffOn ℝ ∞ f U) {z : Coord} (hz : z ∈ U)
    (μ ν : Fin 4) :
    frameDeriv coordFrame μ (frameDeriv coordFrame ν f) z =
      frameDeriv coordFrame ν (frameDeriv coordFrame μ f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen hU (m := ∞) le_rfl).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have key : ∀ μ ν, frameDeriv coordFrame μ (frameDeriv coordFrame ν f) z =
      fderiv ℝ (fderiv ℝ f) z (Pi.single μ 1) (Pi.single ν 1) := fun μ ν => by
    rw [frameDeriv_coordFrame, show frameDeriv coordFrame ν f =
      fun w => fderiv ℝ f w (Pi.single ν 1) from funext fun w => frameDeriv_coordFrame ν f w,
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hf.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) _ _

section Smooth

variable (hU : IsOpen U) (hA : ∀ μ, ContDiffOn ℝ ∞ (fun z => A z μ) U)
include hU hA

theorem contDiffOn_coordFrame_covDeriv {f : Coord → 𝔸} (hf : ContDiffOn ℝ ∞ f U) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (covDeriv coordFrame A μ f) U :=
  contDiffOn_covDeriv hU contDiffOn_coordFrame hA hf μ

theorem contDiffOn_coordCurv (μ ν : Fin 4) : ContDiffOn ℝ ∞ (coordCurv A μ ν) U :=
  ((contDiffOn_frameDeriv hU contDiffOn_coordFrame (hA ν) μ).sub
    (contDiffOn_frameDeriv hU contDiffOn_coordFrame (hA μ) ν)).add
    (((hA μ).mul (hA ν)).sub ((hA ν).mul (hA μ)))

theorem coordCurv_commutator {f : Coord → 𝔸} (hf : ContDiffOn ℝ ∞ f U) {z : Coord} (hz : z ∈ U)
    (μ ν : Fin 4) :
    covDeriv coordFrame A μ (covDeriv coordFrame A ν f) z -
        covDeriv coordFrame A ν (covDeriv coordFrame A μ f) z =
      coordCurv A μ ν z * f z - f z * coordCurv A μ ν z := by
  have hd : ∀ {g : Coord → 𝔸}, ContDiffOn ℝ ∞ g U → DifferentiableAt ℝ g z := fun hg =>
    (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have key : ∀ μ ν, covDeriv coordFrame A μ (covDeriv coordFrame A ν f) z =
      frameDeriv coordFrame μ (frameDeriv coordFrame ν f) z +
        (frameDeriv coordFrame μ (fun w => A w ν) z * f z +
          A z ν * frameDeriv coordFrame μ f z -
          (frameDeriv coordFrame μ f z * A z ν +
            f z * frameDeriv coordFrame μ (fun w => A w ν) z)) +
        (A z μ * covDeriv coordFrame A ν f z - covDeriv coordFrame A ν f z * A z μ) := fun μ ν => by
    have h1 : DifferentiableAt ℝ (frameDeriv coordFrame ν f) z :=
      hd (contDiffOn_frameDeriv hU contDiffOn_coordFrame hf ν)
    have hm : frameDeriv coordFrame μ (fun w => A w ν * f w - f w * A w ν) z = _ := rfl
    rw [covDeriv, show covDeriv coordFrame A ν f =
        fun w => frameDeriv coordFrame ν f w + (A w ν * f w - f w * A w ν) from rfl,
      frameDeriv_add h1 (((hd (hA ν)).fun_mul (hd hf)).fun_sub ((hd hf).fun_mul (hd (hA ν))))]
    congr 2
    rw [frameDeriv, fderiv_fun_sub ((hd (hA ν)).fun_mul (hd hf)) ((hd hf).fun_mul (hd (hA ν))),
      fderiv_fun_mul' (hd (hA ν)) (hd hf), fderiv_fun_mul' (hd hf) (hd (hA ν))]
    simp [frameDeriv]
    abel
  rw [key, key, frameDeriv_coordFrame_comm hU hf hz μ ν]
  simp only [coordCurv, covDeriv]
  noncomm_ring

/-- **Bianchi's identity.** -/
theorem coordCurv_bianchi {z : Coord} (hz : z ∈ U) (a b c : Fin 4) :
    covDeriv coordFrame A a (coordCurv A b c) z + covDeriv coordFrame A b (coordCurv A c a) z +
      covDeriv coordFrame A c (coordCurv A a b) z = 0 := by
  have hd : ∀ {g : Coord → 𝔸}, ContDiffOn ℝ ∞ g U → DifferentiableAt ℝ g z := fun hg =>
    (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have key : ∀ a b c, frameDeriv coordFrame a (coordCurv A b c) z =
      frameDeriv coordFrame a (frameDeriv coordFrame b fun w => A w c) z -
        frameDeriv coordFrame a (frameDeriv coordFrame c fun w => A w b) z +
      (frameDeriv coordFrame a (fun w => A w b) z * A z c +
          A z b * frameDeriv coordFrame a (fun w => A w c) z -
        (frameDeriv coordFrame a (fun w => A w c) z * A z b +
          A z c * frameDeriv coordFrame a (fun w => A w b) z)) := fun a b c => by
    have h1 : DifferentiableAt ℝ (frameDeriv coordFrame b fun w => A w c) z :=
      hd (contDiffOn_frameDeriv hU contDiffOn_coordFrame (hA c) b)
    have h2 : DifferentiableAt ℝ (frameDeriv coordFrame c fun w => A w b) z :=
      hd (contDiffOn_frameDeriv hU contDiffOn_coordFrame (hA b) c)
    have h3 := (hd (hA b)).fun_mul (hd (hA c))
    have h4 := (hd (hA c)).fun_mul (hd (hA b))
    rw [show coordCurv A b c = fun w => frameDeriv coordFrame b (fun w => A w c) w -
        frameDeriv coordFrame c (fun w => A w b) w + (A w b * A w c - A w c * A w b) from rfl,
      frameDeriv_add (h1.fun_sub h2) (h3.fun_sub h4)]
    congr 1
    · rw [frameDeriv, fderiv_fun_sub h1 h2]; rfl
    · rw [frameDeriv, fderiv_fun_sub h3 h4, fderiv_fun_mul' (hd (hA b)) (hd (hA c)),
        fderiv_fun_mul' (hd (hA c)) (hd (hA b))]
      simp [frameDeriv]
      abel
  simp only [covDeriv, key, frameDeriv_coordFrame_comm hU (hA _) hz b a,
    frameDeriv_coordFrame_comm hU (hA _) hz c b, frameDeriv_coordFrame_comm hU (hA _) hz c a]
  simp only [coordCurv]
  noncomm_ring

/-- The commutator of the covariant derivatives along two vectors of a frame. -/
theorem covDeriv_covDeriv_sub (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E z μ a) U)
    (hdet : ∀ z ∈ U, (E z).det ≠ 0) {f : Coord → 𝔸} (hf : ContDiffOn ℝ ∞ f U) {z : Coord}
    (hz : z ∈ U) (a b : Fin 4) :
    covDeriv E (fun w => pullOne (E w)ᵀ (A w)) a
          (covDeriv E (fun w => pullOne (E w)ᵀ (A w)) b f) z -
        covDeriv E (fun w => pullOne (E w)ᵀ (A w)) b
          (covDeriv E (fun w => pullOne (E w)ᵀ (A w)) a f) z =
      ∑ c, structureConst E a b c z • covDeriv E (fun w => pullOne (E w)ᵀ (A w)) c f z +
        (pullTwo (E z)ᵀ (fun μ ν => coordCurv A μ ν z) a b * f z -
          f z * pullTwo (E z)ᵀ (fun μ ν => coordCurv A μ ν z) a b) := by
  have hc : ∀ μ b, DifferentiableAt ℝ (fun w => E w μ b) z := fun μ b =>
    ((hE μ b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hd : ∀ μ, DifferentiableAt ℝ (covDeriv coordFrame A μ f) z := fun μ =>
    ((contDiffOn_coordFrame_covDeriv hU hA hf μ).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hfst : ∀ b, covDeriv E (fun w => pullOne (E w)ᵀ (A w)) b f =
      fun w => ∑ μ, E w μ b • covDeriv coordFrame A μ f w := fun b =>
    funext fun w => covDeriv_pullOne b f w
  rw [hfst, hfst, covDeriv_sum_smul (fun μ => hc μ b) hd,
    covDeriv_sum_smul (fun μ => hc μ a) hd, add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  · have hV : ∀ μ, frameDeriv E a (fun w => E w μ b) z - frameDeriv E b (fun w => E w μ a) z =
        ∑ c, structureConst E a b c z * E z μ c := fun μ => frameBracket_eq hdet hz a b μ
    simp only [← sub_smul, hV, Finset.sum_smul, hfst,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  · rw [Finset.sum_comm (f := fun i μ => (E z μ b * E z i a) • _), ← Finset.sum_sub_distrib]
    simp only [pullTwo, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub, ← coordCurv_commutator hU hA hf hz]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_sub, mul_comm (E z ν b)]

end Smooth

end KapustinWitten.StatementNotions

end
