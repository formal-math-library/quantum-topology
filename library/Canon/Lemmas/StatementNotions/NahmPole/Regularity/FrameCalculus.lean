/-
Derivatives along a frame and covariant derivatives along it.
-/
import Canon.Gauge.KapustinWitten
import Canon.Lemmas.Manifold.LeviFormMaximum
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Conormal
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Calculus in a frame

For a field `E` of matrices the columns are vector fields `E_a` on the coordinate space.  For
components `A_a` of a connection in this frame the covariant derivative of a function with values
in the algebra along `E_a` is `E_a f + [A_a, f]`.

## Main definitions

* `KapustinWitten.StatementNotions.frameDeriv`: the derivative along a vector field of the frame.
* `KapustinWitten.StatementNotions.covDeriv`: the covariant derivative along it.
* `KapustinWitten.StatementNotions.covIter`: its iterates.

## Main results

* `KapustinWitten.StatementNotions.frameDeriv_eq_zero_and_nonpos`: the second derivative test.
* `KapustinWitten.StatementNotions.frameDeriv_pairing`: an invariant pairing is covariantly constant.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coord}
  {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The `a`-th vector of the frame at a point. -/
def frameVec (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4) (z : Coord) : Coord :=
  fun μ => E₀ z μ a

/-- The derivative along the `a`-th vector of the frame. -/
def frameDeriv (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4) (f : Coord → F) (z : Coord) :
    F :=
  fderiv ℝ f z (frameVec E₀ a z)

/-- The vectors of a smooth frame are smooth. -/
theorem contDiffOn_frameVec (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) U) (a : Fin 4) :
    ContDiffOn ℝ ∞ (frameVec E₀ a) U :=
  contDiffOn_pi.2 fun μ => hE μ a

/-- The derivative of a smooth function along a smooth frame is smooth. -/
theorem contDiffOn_frameDeriv (hU : IsOpen U) (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) U)
    {f : Coord → F} (hf : ContDiffOn ℝ ∞ f U) (a : Fin 4) :
    ContDiffOn ℝ ∞ (frameDeriv E₀ a f) U :=
  ((hf.fderiv_of_isOpen hU le_rfl).clm_apply (contDiffOn_frameVec hE a))

/-- Functions equal on an open set have equal derivatives there. -/
theorem frameDeriv_congr (hU : IsOpen U) {f g : Coord → F} (h : EqOn f g U) (a : Fin 4) :
    EqOn (frameDeriv E₀ a f) (frameDeriv E₀ a g) U := fun z hz => by
  rw [frameDeriv, frameDeriv, (h.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq]

/-- The derivative of a sum along the frame. -/
theorem frameDeriv_add {f g : Coord → F} {z : Coord} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (a : Fin 4) :
    frameDeriv E₀ a (fun w => f w + g w) z = frameDeriv E₀ a f z + frameDeriv E₀ a g z := by
  simp [frameDeriv, fderiv_fun_add hf hg]

/-- The derivative of a finite sum along the frame. -/
theorem frameDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → Coord → F} {z : Coord}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (a : Fin 4) :
    frameDeriv E₀ a (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, frameDeriv E₀ a (f i) z := by
  simp [frameDeriv, fderiv_fun_sum hf]

/-- The product rule along the frame for a bilinear map. -/
theorem frameDeriv_bilinear (B : F →L[ℝ] G →L[ℝ] H) {f : Coord → F} {g : Coord → G} {z : Coord}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin 4) :
    frameDeriv E₀ a (fun w => B (f w) (g w)) z =
      B (frameDeriv E₀ a f z) (g z) + B (f z) (frameDeriv E₀ a g z) := by
  rw [frameDeriv, (B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv]
  simp [frameDeriv, add_comm]

/-- The product rule along the frame for scalars. -/
theorem frameDeriv_mul {f g : Coord → ℝ} {z : Coord} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (a : Fin 4) :
    frameDeriv E₀ a (fun w => f w * g w) z =
      frameDeriv E₀ a f z * g z + f z * frameDeriv E₀ a g z :=
  frameDeriv_bilinear (ContinuousLinearMap.mul ℝ ℝ) hf hg a

/-- **The second derivative test along the frame.** -/
theorem frameDeriv_eq_zero_and_nonpos (hU : IsOpen U)
    (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) U) {f : Coord → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {z : Coord} (hz : z ∈ U) (hmax : IsLocalMax f z) (a : Fin 4) :
    frameDeriv E₀ a f z = 0 ∧ frameDeriv E₀ a (frameDeriv E₀ a f) z ≤ 0 := by
  have hn := hU.mem_nhds hz
  have h0 : fderiv ℝ f z = 0 := hmax.fderiv_eq_zero
  refine ⟨by simp [frameDeriv, h0], ?_⟩
  set v := frameVec E₀ a z
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen hU (m := ∞) le_rfl).contDiffAt hn).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ (frameVec E₀ a) z :=
    ((contDiffOn_frameVec hE a).contDiffAt hn).differentiableAt (by simp)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hz0 : z + (0 : ℝ) • v = z := by simp
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => f (z + s • v)) (fderiv ℝ f (z + t • v) v) t := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • v ∈ U :=
      (hline 0).continuousAt.preimage_mem_nhds (hz0.symm ▸ hn)
    filter_upwards [this] with t ht
    exact ((hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (hline t)
  have hsec : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • v) v)
      (fderiv ℝ (fderiv ℝ f) z v v) 0 := by
    have h1 : HasFDerivAt (fun w => fderiv ℝ f w v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd.hasFDerivAt
    have h2 := h1.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) hz0.symm
    simpa [Function.comp_def] using h2
  have hmax0 : IsLocalMax (fun s : ℝ => f (z + s • v)) 0 :=
    IsLocalMax.comp_continuous (g := fun s : ℝ => z + s • v) (by simpa using hmax)
      (hline 0).continuousAt
  have h2 := (hmax0.eq_zero_and_nonpos_of_hasDerivAt hev hsec).2
  have e : frameDeriv E₀ a (frameDeriv E₀ a f) z = fderiv ℝ (fderiv ℝ f) z v v := by
    show fderiv ℝ (fun w => fderiv ℝ f w (frameVec E₀ a w)) z v = _
    rw [fderiv_clm_apply hd hv]
    simp [h0, v]
  rw [e]
  exact h2

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {A : Coord → Fin 4 → 𝔸}

/-- The covariant derivative along the `a`-th vector of the frame, for the components `A` of a
connection in the frame. -/
def covDeriv (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A : Coord → Fin 4 → 𝔸) (a : Fin 4)
    (f : Coord → 𝔸) (z : Coord) : 𝔸 :=
  frameDeriv E₀ a f z + (A z a * f z - f z * A z a)

/-- The iterated covariant derivatives, the head of the list acting last. -/
def covIter (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A : Coord → Fin 4 → 𝔸) :
    List (Fin 4) → (Coord → 𝔸) → Coord → 𝔸
  | [], f => f
  | a :: l, f => covDeriv E₀ A a (covIter E₀ A l f)

/-- The covariant derivative of a smooth function is smooth. -/
theorem contDiffOn_covDeriv (hU : IsOpen U) (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) U)
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z => A z a) U) {f : Coord → 𝔸} (hf : ContDiffOn ℝ ∞ f U)
    (a : Fin 4) : ContDiffOn ℝ ∞ (covDeriv E₀ A a f) U :=
  (contDiffOn_frameDeriv hU hE hf a).add (((hA a).mul hf).sub (hf.mul (hA a)))

/-- The iterated covariant derivatives of a smooth function are smooth. -/
theorem contDiffOn_covIter (hU : IsOpen U) (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) U)
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z => A z a) U) {f : Coord → 𝔸} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ l, ContDiffOn ℝ ∞ (covIter E₀ A l f) U
  | [] => hf
  | a :: l => contDiffOn_covDeriv hU hE hA (contDiffOn_covIter hU hE hA hf l) a

/-- Functions equal on an open set have equal covariant derivatives there. -/
theorem covDeriv_congr (hU : IsOpen U) {f g : Coord → 𝔸} (h : EqOn f g U) (a : Fin 4) :
    EqOn (covDeriv E₀ A a f) (covDeriv E₀ A a g) U := fun z hz => by
  simp only [covDeriv, frameDeriv_congr hU h a hz, h hz]

/-- The covariant derivative of a sum. -/
theorem covDeriv_add {f g : Coord → 𝔸} {z : Coord} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (a : Fin 4) :
    covDeriv E₀ A a (fun w => f w + g w) z = covDeriv E₀ A a f z + covDeriv E₀ A a g z := by
  simp only [covDeriv, frameDeriv_add hf hg, mul_add, add_mul]
  abel

/-- The covariant derivative of a finite sum. -/
theorem covDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → Coord → 𝔸} {z : Coord}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (a : Fin 4) :
    covDeriv E₀ A a (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, covDeriv E₀ A a (f i) z := by
  simp only [covDeriv, frameDeriv_sum s hf, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The covariant derivative of a multiple by a function. -/
theorem covDeriv_smul {c : Coord → ℝ} {f : Coord → 𝔸} {z : Coord} (hc : DifferentiableAt ℝ c z)
    (hf : DifferentiableAt ℝ f z) (a : Fin 4) :
    covDeriv E₀ A a (fun w => c w • f w) z =
      frameDeriv E₀ a c z • f z + c z • covDeriv E₀ A a f z := by
  simp only [covDeriv]
  rw [show frameDeriv E₀ a (fun w => c w • f w) z = _ from
    frameDeriv_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hc hf a]
  simp only [ContinuousLinearMap.lsmul_apply, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
  abel

/-- The covariant derivative is a derivation of the product. -/
theorem covDeriv_mul {f g : Coord → 𝔸} {z : Coord} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (a : Fin 4) :
    covDeriv E₀ A a (fun w => f w * g w) z =
      covDeriv E₀ A a f z * g z + f z * covDeriv E₀ A a g z := by
  simp only [covDeriv]
  rw [show frameDeriv E₀ a (fun w => f w * g w) z = _ from
    frameDeriv_bilinear (ContinuousLinearMap.mul ℝ 𝔸) hf hg a]
  simp only [ContinuousLinearMap.mul_apply', add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
  abel

/-- **An invariant pairing differentiates covariantly.** -/
theorem frameDeriv_pairing (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ) {f g : Coord → 𝔸} {z : Coord} {a : Fin 4}
    (hB : ∀ x y, B (A z a * x - x * A z a) y = -B x (A z a * y - y * A z a))
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    frameDeriv E₀ a (fun w => B (f w) (g w)) z =
      B (covDeriv E₀ A a f z) (g z) + B (f z) (covDeriv E₀ A a g z) := by
  rw [frameDeriv_bilinear B hf hg]
  simp only [covDeriv, map_add, add_apply, hB]
  ring

end KapustinWitten.StatementNotions

end
