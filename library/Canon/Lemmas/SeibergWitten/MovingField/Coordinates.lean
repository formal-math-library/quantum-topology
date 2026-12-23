/-
Paths of connections and spinors in flat coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.SpinorParts
import Canon.Lemmas.SeibergWitten.ZeroLine.Solution

/-!
# Paths in flat coordinates

Where a three-manifold has flat coordinates, a path of connections and spinors on it is a connection
and two functions on a part of `ℂ × ℂ`: the first coordinate consists of the time and the coordinate
along the line of the region. If the path solves the Seiberg-Witten equations, these are a solution
on `ℂ × ℂ`.

## Main definitions

* `SeibergWitten.MovingField.coordinateForm`: the connection.
* `SeibergWitten.MovingField.coordinatePart`: the parts of the spinor.

## Main results

* `SeibergWitten.MovingField.connectionCurvature_coordinateForm`: the curvature.
* `SeibergWitten.MovingField.covariantDeriv_coordinatePart`: the covariant derivative.
* `SeibergWitten.MovingField.isSolutionOn_coordinates`: **the equations in flat coordinates**.
* `SeibergWitten.MovingField.norm_sq_coordinatePart_add`: the length of the spinor.
-/

open Complex EmbeddedContact Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.SpinorFlow SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingField

section Definitions

variable {Y : Type*}

/-- The connection of the path `z` of pairs in the flat coordinates `f`, on the line bundle of the
parts of the spinor. -/
def coordinateForm (v m : Fin 3 → ℝ) (f : ℝ × ℂ → Y) (z : ℝ → MonopoleFloer.Field Y) (p : ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] ℝ :=
  let a := (z p.1.re).1 (f (p.1.im, p.2))
  (a ⬝ᵥ v / 2) • imCLM.comp (.fst ℝ ℂ ℂ) + (a ⬝ᵥ m / 2) • reCLM.comp (.snd ℝ ℂ ℂ) +
    (a ⬝ᵥ (v ⨯₃ m) / 2) • imCLM.comp (.snd ℝ ℂ ℂ)

/-- The part of the spinor of the path `z` along the unit spinor `w`, divided by `√(2 κ)`. -/
def coordinatePart (κ : ℝ) (n : Fin 3 → ℝ) (w : ℍ[ℝ]) (f : ℝ × ℂ → Y)
    (z : ℝ → MonopoleFloer.Field Y) (p : ℂ × ℂ) : ℂ :=
  spinorInner n ((z p.1.re).2 (f (p.1.im, p.2))) w / √(2 * κ)

end Definitions

section Derivatives

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ → Y → V}
  (hf : IsFlatRegion e v m D f)
  (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun q : ℝ × Y => g q.1 q.2)
  {p : ℂ × ℂ} (hp : (p.1.im, p.2) ∈ D)
include hf hg hp

/-- Paths of functions are functions on `ℂ × ℂ` in the coordinates. -/
theorem contDiffAt_coordinates :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => g p.1.re (f (p.1.im, p.2))) p := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun p : ℂ × ℂ => (p.1.re, f (p.1.im, p.2))) p := by
    refine (reCLM.contDiff.comp contDiff_fst).contDiffAt.contMDiffAt.prodMk ?_
    exact (hf.contMDiffAt hp).comp p
      ((imCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt.contMDiffAt
  exact (hg.contMDiffAt.comp p h1).contDiffAt

/-- The derivative in the time. -/
theorem deriv_coordinates : deriv (fun t => g t (f (p.1.im, p.2))) p.1.re =
    fderiv ℝ (fun p : ℂ × ℂ => g p.1.re (f (p.1.im, p.2))) p (1, 0) := by
  have h1 : HasDerivAt (fun t : ℝ => ((t + p.1.im * I, p.2) : ℂ × ℂ)) (1, 0) p.1.re :=
    (ofRealCLM.hasDerivAt.add_const _).prodMk (hasDerivAt_const _ _)
  have h2 := ((contDiffAt_coordinates hf hg hp).differentiableAt (by simp)).hasFDerivAt
  have h3 := (h2.comp_hasDerivAt_of_eq p.1.re h1 (Prod.ext (re_add_im p.1).symm rfl)).deriv
  simpa [Function.comp_def] using h3

/-- The derivatives along the frame. -/
theorem frameDeriv_coordinates {L : ℂ × ℂ →L[ℝ] V}
    (hL : L = fderiv ℝ (fun p : ℂ × ℂ => g p.1.re (f (p.1.im, p.2))) p) (k : Fin 3) :
    frameDeriv e k (g p.1.re) (f (p.1.im, p.2)) =
      v k • L (I, 0) + m k • L (0, 1) + (v ⨯₃ m) k • L (0, I) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => ((p.1.re + q.1 * I, q.2) : ℂ × ℂ))
      (((ofRealCLM.comp (.fst ℝ ℝ ℂ)).smulRight I).prod (.snd ℝ ℝ ℂ)) (p.1.im, p.2) :=
    (((ofRealCLM.comp (.fst ℝ ℝ ℂ)).smulRight I).hasFDerivAt.const_add (p.1.re : ℂ)).prodMk
      hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => g p.1.re (f (p.1.im, p.2))) (fderiv ℝ (fun p : ℂ × ℂ =>
      g p.1.re (f (p.1.im, p.2))) p) (p.1.re + p.1.im * I, p.2) := by
    rw [re_add_im]
    exact ((contDiffAt_coordinates hf hg hp).differentiableAt (by simp)).hasFDerivAt
  have h3 := (h2.comp (p.1.im, p.2) h1).fderiv
  have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (g p.1.re) :=
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  rw [hf.frameDeriv_apply hp (h4.mdifferentiableAt (by simp))]
  have h5 : (fun q : ℝ × ℂ => g p.1.re (f q)) = (fun p : ℂ × ℂ => g p.1.re (f (p.1.im, p.2))) ∘
      fun q : ℝ × ℂ => ((p.1.re + q.1 * I, q.2) : ℂ × ℂ) := by
    funext q
    simp
  rw [h5, h3, ← hL, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  refine congrArg L (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp

end Derivatives

section Fields

variable {Y : Type*} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y} {z : ℝ → MonopoleFloer.Field Y}
  {κ : ℝ} {p : ℂ × ℂ}

/-- The connection in the coordinates, as a linear expression in that on the slices. -/
private def formMap (v m : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (a ⬝ᵥ v / 2) • imCLM.comp (.fst ℝ ℂ ℂ) +
        (a ⬝ᵥ m / 2) • reCLM.comp (.snd ℝ ℂ ℂ) + (a ⬝ᵥ (v ⨯₃ m) / 2) • imCLM.comp (.snd ℝ ℂ ℂ)
      map_add' := fun a b => by
        simp only [add_dotProduct]
        module
      map_smul' := fun c a => by
        simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply]
        module }

/-- The values of the connection. -/
theorem coordinateForm_apply (x : ℂ × ℂ) : coordinateForm v m f z p x =
    (z p.1.re).1 (f (p.1.im, p.2)) ⬝ᵥ (x.1.im • v + x.2.re • m + x.2.im • (v ⨯₃ m)) / 2 := by
  simp [coordinateForm, dotProduct_add, dotProduct_smul]
  ring

/-- The parts of the spinor are linear expressions in it. -/
private theorem coordinatePart_eq : coordinatePart κ n w f z = fun p =>
    spinorForm w n ((z p.1.re).2 (f (p.1.im, p.2))) * (√(2 * κ) : ℂ)⁻¹ := funext fun p => by
  rw [spinorForm_apply, ← div_eq_mul_inv]
  rfl

/-- **The length of the spinor** in flat coordinates. -/
theorem norm_sq_coordinatePart_add (hw : IsFlatFrame v n 1 (imQ m) w) (hκ : 0 < κ) (p : ℂ × ℂ) :
    ‖coordinatePart κ n w f z p‖ ^ 2 + ‖coordinatePart κ n (-(imQ m * w)) f z p‖ ^ 2 =
      ‖(z p.1.re).2 (f (p.1.im, p.2))‖ ^ 2 / (2 * κ) := by
  have h1 : ‖(√(2 * κ) : ℂ)‖ ^ 2 = 2 * κ := by
    rw [norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  rw [coordinatePart, coordinatePart, norm_div, norm_div, div_pow, div_pow, h1, ← add_div,
    ← hw.norm_sq_eq_add]

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f)
  (hz : IsSmoothFamily z) (hp : (p.1.im, p.2) ∈ D)
include hf hz hp

/-- The connection is smooth. -/
theorem contDiffAt_coordinateForm : ContDiffAt ℝ ∞ (coordinateForm v m f z) p :=
  (formMap v m).contDiff.contDiffAt.comp p
    (contDiffAt_coordinates (g := fun t => (z t).1) hf hz.1 hp)

/-- The parts of the spinor are smooth. -/
theorem contDiffAt_coordinatePart : ContDiffAt ℝ ∞ (coordinatePart κ n w f z) p := by
  rw [coordinatePart_eq]
  exact ((spinorForm w n).contDiff.contDiffAt.comp p
    (contDiffAt_coordinates (g := fun t => (z t).2) hf hz.2 hp)).mul contDiffAt_const

/-- **The curvature** in flat coordinates. -/
theorem connectionCurvature_coordinateForm (x y : ℂ × ℂ) :
    connectionCurvature (coordinateForm v m f z) p x y =
      (fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).1 (f (p.1.im, p.2))) p x ⬝ᵥ
          (y.1.im • v + y.2.re • m + y.2.im • (v ⨯₃ m)) -
        fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).1 (f (p.1.im, p.2))) p y ⬝ᵥ
          (x.1.im • v + x.2.re • m + x.2.im • (v ⨯₃ m))) / 2 := by
  have h1 := ((contDiffAt_coordinates (g := fun t => (z t).1) hf hz.1 hp).differentiableAt
    (by simp)).hasFDerivAt
  have h2 : fderiv ℝ (coordinateForm v m f z) p = _ := ((formMap v m).hasFDerivAt.comp p h1).fderiv
  rw [connectionCurvature, h2]
  simp [formMap, dotProduct_add, dotProduct_smul]
  ring

/-- **The covariant derivative** of a part of the spinor. -/
theorem covariantDeriv_coordinatePart (hn : n ⬝ᵥ n = 1) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (x : ℂ × ℂ) :
    covariantDeriv A (coordinatePart κ n w f z) p x =
      spinorInner n (fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).2 (f (p.1.im, p.2))) p x -
        A p x • ((z p.1.re).2 (f (p.1.im, p.2)) * imQ n)) w / √(2 * κ) := by
  have h1 := ((contDiffAt_coordinates (g := fun t => (z t).2) hf hz.2 hp).differentiableAt
    (by simp)).hasFDerivAt
  have h2 := (((spinorForm w n).hasFDerivAt.comp p h1).mul_const (√(2 * κ) : ℂ)⁻¹).fderiv
  have h3 : (√(2 * κ) : ℂ)⁻¹ • (spinorForm w n (fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).2
      (f (p.1.im, p.2))) p x)) = _ := smul_eq_mul _ _
  simp only [Function.comp_def] at h2
  rw [covariantDeriv, coordinatePart_eq, h2, ← spinorForm_apply, map_sub, map_smul,
    spinorForm_apply w (_ * imQ n), (spinorInner_mul_imQ hn _ w).1, ← spinorForm_apply]
  refine (congrArg (· + _) h3).trans ?_
  rw [real_smul, div_eq_mul_inv]
  ring

end Fields

/-- The components of a curl in the frame. -/
private theorem dotProduct_frame {v m : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hm : m ⬝ᵥ m = 1)
    (h0 : v ⬝ᵥ m = 0) (x y z : Fin 3 → ℝ) :
    (v ⨯₃ x + m ⨯₃ y + (v ⨯₃ m) ⨯₃ z) ⬝ᵥ v = y ⬝ᵥ (v ⨯₃ m) - z ⬝ᵥ m ∧
    (v ⨯₃ x + m ⨯₃ y + (v ⨯₃ m) ⨯₃ z) ⬝ᵥ m = z ⬝ᵥ v - x ⬝ᵥ (v ⨯₃ m) ∧
    (v ⨯₃ x + m ⨯₃ y + (v ⨯₃ m) ⨯₃ z) ⬝ᵥ (v ⨯₃ m) = x ⬝ᵥ m - y ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Matrix.cons_val] at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(z 0 * m 0) - z 1 * m 1 - z 2 * m 2) * hv +
      (z 0 * v 0 + z 1 * v 1 + z 2 * v 2) * h0
  · linear_combination (z 0 * v 0 + z 1 * v 1 + z 2 * v 2) * hm -
      (z 0 * m 0 + z 1 * m 1 + z 2 * m 2) * h0
  · linear_combination (x 0 * m 0 + x 1 * m 1 + x 2 * m 2) * hv -
      (y 0 * v 0 + y 1 * v 1 + y 2 * v 2) * hm +
      (y 0 * m 0 + y 1 * m 1 + y 2 * m 2 - x 0 * v 0 - x 1 * v 1 - x 2 * v 2) * h0

section Equations

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {D : Set (ℝ × ℂ)}
  {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f)
  (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ q ∈ D, direction he u (f q) = n)
include hf hu hn

/-- The Dirac operator is that of flat space. -/
private theorem dirac_eq {q : ℝ × ℂ} (hq : q ∈ D) (a : Fin 3 → ℝ) (ψ x y z : ℍ[ℝ]) :
    dirac he u (f q) a ψ (fun i => v i • x + m i • y + (v ⨯₃ m) i • z) =
      imQ v * (x - (a ⬝ᵥ v / 2) • (ψ * imQ n)) + imQ m * (y - (a ⬝ᵥ m / 2) • (ψ * imQ n)) +
        imQ v * (imQ m * (z - (a ⬝ᵥ (v ⨯₃ m) / 2) • (ψ * imQ n))) := by
  have h1 (k : Fin 3) : frameDeriv e k (fun y => imQ (direction he u y)) (f q) = 0 := by
    refine (frameDeriv_clm_apply e k imQCLM (hu.mdifferentiableAt (by simp))).trans ?_
    rw [hf.frameDeriv_direction hq hu hn, map_zero]
  have h2 (k : Fin 3) : spinCoeff he k (f q) = 0 := by
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, hf.structureFunction_eq_zero hq]
  have h3 (i : Fin 3) : a i = a ⬝ᵥ v * v i + a ⬝ᵥ m * m i + a ⬝ᵥ (v ⨯₃ m) * (v ⨯₃ m) i := by
    have h4 : ∑ j, a j * (v i * v j + m i * m j + (v ⨯₃ m) i * (v ⨯₃ m) j) = a i := by
      simp [hf.sum_mul_eq]
    rw [← h4]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have h4 (i : Fin 3) : spinorDeriv he u (f q) a ψ (fun i => v i • x + m i • y + (v ⨯₃ m) i • z) i =
      v i • (x - (a ⬝ᵥ v / 2) • (ψ * imQ n)) + m i • (y - (a ⬝ᵥ m / 2) • (ψ * imQ n)) +
        (v ⨯₃ m) i • (z - (a ⬝ᵥ (v ⨯₃ m) / 2) • (ψ * imQ n)) := by
    have h5 := h3 i
    simp only [spinorDeriv, h1, h2, hn q hq]
    rw [h5]
    simp only [zero_mul, mul_zero, smul_zero, add_zero, sub_zero]
    module
  have h5 : imQ v * imQ m = imQ (v ⨯₃ m) := by
    rw [imQ_mul_imQ_eq, hf.dotProduct_eq_zero]
    simp
  have h6 (c : Fin 3 → ℝ) (ψ : ℍ[ℝ]) : ∑ i, imQ (Pi.single i 1) * (c i • ψ) = imQ c * ψ := by
    have h7 : imQ c = ∑ i, c i • imQ (Pi.single i 1) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [h7, Finset.sum_mul]
    simp only [smul_mul_assoc, mul_smul_comm]
  simp only [dirac, h4, clifford, mul_add, Finset.sum_add_distrib, h6]
  rw [← h5, mul_assoc]

/-- The curvature is that of flat space. -/
private theorem starCurvature_eq {q : ℝ × ℂ} (hq : q ∈ D) {b : Y → Fin 3 → ℝ} {x y z : Fin 3 → ℝ}
    (hb : ∀ i j, frameDeriv e i (fun y => b y j) (f q) =
      v i * x j + m i * y j + (v ⨯₃ m) i * z j) :
    starCurvature he u b (f q) = v ⨯₃ x + m ⨯₃ y + (v ⨯₃ m) ⨯₃ z := by
  funext k
  simp only [starCurvature, curvature, hf.structureFunction_eq_zero hq,
    hf.frameDeriv_direction hq hu hn, hb]
  fin_cases k <;> simp [cross_apply] <;> ring

variable {W : ℝ → Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
  (h : ∀ t, ∀ y ∈ f '' D, let x := gradient he u (fun _ => (W t, 0)) (z t)
    (timeDeriv 1 z t).1 y = -x.1 y ∧ (timeDeriv 1 z t).2 y = -x.2 y) {p : ℂ × ℂ}
  (hp : (p.1.im, p.2) ∈ D)
include hz h hp

/-- The Dirac equation in flat coordinates. -/
private theorem fderiv_spinor_eq {N : ℂ × ℂ → ℍ[ℝ]}
    (hN : ∀ x, N x = fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).2 (f (p.1.im, p.2))) p x -
      coordinateForm v m f z p x • ((z p.1.re).2 (f (p.1.im, p.2)) * imQ n)) :
    N (1, 0) = imQ v * N (I, 0) + imQ m * N (0, 1) + imQ v * (imQ m * N (0, I)) := by
  set L := fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).2 (f (p.1.im, p.2))) p with hL
  have h1 : deriv (fun s => (z s).2 (f (p.1.im, p.2))) p.1.re = dirac he u (f (p.1.im, p.2))
      ((z p.1.re).1 (f (p.1.im, p.2))) ((z p.1.re).2 (f (p.1.im, p.2))) fun i =>
        frameDeriv e i (z p.1.re).2 (f (p.1.im, p.2)) := by
    have h2 := (h p.1.re _ ⟨_, hp, rfl⟩).2
    simp only [timeDeriv, iteratedDeriv_one] at h2
    rw [h2]
    simp [MonopoleFloer.gradient, diracOperator]
  have h2 (i : Fin 3) : frameDeriv e i (z p.1.re).2 (f (p.1.im, p.2)) =
      v i • L (I, 0) + m i • L (0, 1) + (v ⨯₃ m) i • L (0, I) :=
    frameDeriv_coordinates (g := fun t => (z t).2) hf hz.2 hp hL i
  rw [deriv_coordinates (g := fun t => (z t).2) hf hz.2 hp] at h1
  simp only [h2] at h1
  rw [dirac_eq hf hu hn hp] at h1
  simp only [hN, coordinateForm_apply]
  simpa using h1

/-- The equation for the curvature in flat coordinates. -/
private theorem fderiv_form_eq {L : ℂ × ℂ →L[ℝ] Fin 3 → ℝ}
    (hL : L = fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).1 (f (p.1.im, p.2))) p) (c : Fin 3 → ℝ) :
    L (1, 0) ⬝ᵥ c + (v ⨯₃ L (I, 0) + m ⨯₃ L (0, 1) + (v ⨯₃ m) ⨯₃ L (0, I)) ⬝ᵥ c =
      -(spinorInner n (imQ c * (z p.1.re).2 (f (p.1.im, p.2)))
        ((z p.1.re).2 (f (p.1.im, p.2)))).im - W p.1.re (f (p.1.im, p.2)) ⬝ᵥ c := by
  have h1 : starCurvature he u (z p.1.re).1 (f (p.1.im, p.2)) =
      v ⨯₃ L (I, 0) + m ⨯₃ L (0, 1) + (v ⨯₃ m) ⨯₃ L (0, I) := by
    refine starCurvature_eq hf hu hn hp fun i j => ?_
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (z p.1.re).1 (f (p.1.im, p.2)) :=
      (hz.1.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    refine (frameDeriv_clm_apply e i (.proj j) h2).trans ?_
    rw [frameDeriv_coordinates (g := fun t => (z t).1) hf hz.1 hp hL i]
    rfl
  have h2 := (h p.1.re _ ⟨_, hp, rfl⟩).1
  simp only [timeDeriv, iteratedDeriv_one] at h2
  rw [deriv_coordinates (g := fun t => (z t).1) hf hz.1 hp, ← hL] at h2
  have h3 (φ : ℍ[ℝ]) : (spinorInner n (imQ c * φ) φ).im =
      -∑ k, 2 * (quadratic n φ (Pi.single k 1)).im * c k := by
    simp [quadratic, spinorInner, clifford, spinorSMul, Fin.sum_univ_three, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK]
    ring
  have h4 (k : Fin 3) : (-(MonopoleFloer.gradient he u (fun _ => (W p.1.re, 0)) (z p.1.re)).1
      (f (p.1.im, p.2))) k = -(starCurvature he u (z p.1.re).1 (f (p.1.im, p.2)) k - 2 *
        (quadratic n ((z p.1.re).2 (f (p.1.im, p.2))) (Pi.single k 1)).im +
          W p.1.re (f (p.1.im, p.2)) k) := by
    rw [← hn _ hp]
    rfl
  rw [← h1, h2, h3]
  simp only [dotProduct, h4, Fin.sum_univ_three]
  ring

variable {w : ℍ[ℝ]} (hw : IsFlatFrame v n 1 (imQ m) w) {κ : ℝ}
include hw

/-- The Dirac equation for the parts of the spinor. -/
private theorem dbarAlong_coordinatePart :
    dbarAlong (coordinateForm v m f z) (coordinatePart κ n w f z) (1, 0) p =
      delAlong (coordinateForm v m f z) (coordinatePart κ n (-(imQ m * w)) f z) (0, 1) p ∧
    dbarAlong (coordinateForm v m f z) (coordinatePart κ n w f z) (0, 1) p =
      -delAlong (coordinateForm v m f z) (coordinatePart κ n (-(imQ m * w)) f z) (1, 0) p := by
  let N (x : ℂ × ℂ) : ℍ[ℝ] := fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).2 (f (p.1.im, p.2))) p x -
    coordinateForm v m f z p x • ((z p.1.re).2 (f (p.1.im, p.2)) * imQ n)
  have h1 : N (1, 0) = _ := fderiv_spinor_eq hf hu hn hz h hp fun x => rfl
  have h2 (w' : ℍ[ℝ]) (x : ℂ × ℂ) : covariantDeriv (coordinateForm v m f z)
      (coordinatePart κ n w' f z) p x = spinorInner n (N x) w' / √(2 * κ) :=
    covariantDeriv_coordinatePart hf hz hp hw.spinorDirection _ x
  have h3 : I • ((1, 0) : ℂ × ℂ) = (I, 0) ∧ I • ((0, 1) : ℂ × ℂ) = (0, I) := by simp
  simp only [dbarAlong, delAlong, h3, h2, h1, spinorInner_add_left, hw.spinorInner_imQ_mul]
  constructor <;> ring

/-- The equations for the curvature in terms of the parts of the spinor. -/
private theorem connectionCurvature_eq (hκ : 0 < κ) {α β : ℂ} (hα : α = coordinatePart κ n w f z p)
    (hβ : β = coordinatePart κ n (-(imQ m * w)) f z p) {F : ℂ × ℂ → ℂ × ℂ → ℝ}
    (hF : F = connectionCurvature (coordinateForm v m f z) p) :
    (F (1, 0) (I, 0) + F (0, 1) (0, I) =
      κ * (‖α‖ ^ 2 - ‖β‖ ^ 2) - W p.1.re (f (p.1.im, p.2)) ⬝ᵥ v / 2) ∧
    (F (1, 0) (0, 1) - F (I, 0) (0, I) =
      -(2 * κ * (conj α * β).im) - W p.1.re (f (p.1.im, p.2)) ⬝ᵥ m / 2) ∧
    F (1, 0) (0, I) + F (I, 0) (0, 1) =
      2 * κ * (conj α * β).re - W p.1.re (f (p.1.im, p.2)) ⬝ᵥ (v ⨯₃ m) / 2 := by
  have h0 : imQ (v ⨯₃ m) = imQ v * imQ m := by
    rw [imQ_mul_imQ_eq, hf.dotProduct_eq_zero]
    simp
  have h1 (w' : ℍ[ℝ]) : spinorInner n ((z p.1.re).2 (f (p.1.im, p.2))) w' =
      √(2 * κ) * coordinatePart κ n w' f z p :=
    (mul_div_cancel₀ _ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity)))).symm
  have h2 : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have h3 := fderiv_form_eq hf hu hn hz h hp rfl
  have h4 := h3 v
  have h5 := h3 m
  have h6 := h3 (v ⨯₃ m)
  obtain ⟨h7, h8, h9⟩ := dotProduct_frame hf.dotProduct_line hf.dotProduct_plane
    hf.dotProduct_eq_zero (fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).1 (f (p.1.im, p.2))) p (I, 0))
    (fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).1 (f (p.1.im, p.2))) p (0, 1))
    (fderiv ℝ (fun p : ℂ × ℂ => (z p.1.re).1 (f (p.1.im, p.2))) p (0, I))
  rw [h7, hw.spinorInner_eq_add] at h4
  rw [h8, hw.spinorInner_eq_add] at h5
  rw [h9, hw.spinorInner_eq_add, h0, mul_assoc] at h6
  simp only [hw.spinorInner_imQ_mul, h1, ← hα, ← hβ] at h4 h5 h6
  generalize √(2 * κ) = c at h2 h4 h5 h6
  simp only [hF, connectionCurvature_coordinateForm hf hz hp]
  refine ⟨?_, ?_, ?_⟩
  · rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp at h4 ⊢
    linear_combination h4 / 2 + (α.re ^ 2 + α.im ^ 2 - β.re ^ 2 - β.im ^ 2) / 2 * h2
  · simp at h5 ⊢
    linear_combination h5 / 2 - (α.re * β.im - α.im * β.re) * h2
  · simp at h6 ⊢
    linear_combination h6 / 2 + (α.re * β.re + α.im * β.im) * h2

end Equations

/-- **The equations in flat coordinates.** -/
theorem isSolutionOn_coordinates {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y}
    {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f) (hw : IsFlatFrame v n 1 (imQ m) w)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ q ∈ D, direction he u (f q) = n) {W : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (h : ∀ t, ∀ y ∈ f '' D, let x := gradient he u (fun _ => (W t, 0)) (z t)
      (timeDeriv 1 z t).1 y = -x.1 y ∧ (timeDeriv 1 z t).2 y = -x.2 y) {κ : ℝ} (hκ : 0 < κ) :
    IsSolutionOn κ (fun p => W p.1.re (f (p.1.im, p.2)) ⬝ᵥ v / (2 * κ))
      (fun p => -(I / 2) * ((W p.1.re (f (p.1.im, p.2)) ⬝ᵥ m : ℝ) +
        (W p.1.re (f (p.1.im, p.2)) ⬝ᵥ (v ⨯₃ m) : ℝ) * I) / (2 * κ : ℝ))
      {p | (p.1.im, p.2) ∈ D} (coordinateForm v m f z) (coordinatePart κ n w f z)
      (coordinatePart κ n (-(imQ m * w)) f z) where
  contDiffOn_form _ hp := (contDiffAt_coordinateForm hf hz hp).contDiffWithinAt
  contDiffOn_first _ hp := (contDiffAt_coordinatePart hf hz hp).contDiffWithinAt
  contDiffOn_second _ hp := (contDiffAt_coordinatePart hf hz hp).contDiffWithinAt
  dbarAlong_fst _ hp := (dbarAlong_coordinatePart hf hu hn hz h hp hw).1
  dbarAlong_snd _ hp := (dbarAlong_coordinatePart hf hu hn hz h hp hw).2
  curvature_eq p hp := by
    obtain ⟨-, h1, h2⟩ := connectionCurvature_eq hf hu hn hz h hp hw hκ rfl rfl rfl
    have h3 (x y : ℂ) : 2 * κ * I * (x - -(I / 2) * y / (2 * κ : ℝ)) = I * (2 * κ * x) - y / 2 := by
      have : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
      push_cast
      field_simp
      linear_combination y * I_sq
    rw [h3, ← ofReal_sub, ← ofReal_add, h1, h2]
    apply Complex.ext <;> simp
  trace_eq p hp := by
    obtain ⟨h1, -⟩ := connectionCurvature_eq hf hu hn hz h hp hw hκ rfl rfl rfl
    rw [h1]
    field_simp

end SeibergWitten.MovingField
