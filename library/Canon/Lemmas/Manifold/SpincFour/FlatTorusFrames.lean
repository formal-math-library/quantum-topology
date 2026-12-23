/-
The product spin-c structure of the flat four-torus read in two frames.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorusCalculus
import Canon.Lemmas.Manifold.SpincFour.FlatTorusGauge
import Canon.Lemmas.Manifold.SpincFour.FlatTorusStructure
import Canon.Manifold.DifferentialForm
import Canon.Manifold.SpincFour.Structure

/-!
# The structure with a twisted second frame

The product structure of `ℝ⁴ / ℤ⁴` in the standard frame and in the frame of `S⁺` twisted by
`diag(χ, 1)`, where `χ` winds once round the first coordinate, with the derivatives that a
connection on it needs.  No connection enters here.

## Main definition

* `Manifold.SpincStructureFour.twoFrameTorus`: the structure with the two frames.
-/

open Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix Real

noncomputable section

namespace Manifold.SpincStructureFour

/-- The one-form `dx_k` on four-space. -/
def coordForm (k : Fin 4) : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
    (EuclideanSpace.proj k)

/-- The value of `dx_k`. -/
theorem coordForm_apply (k : Fin 4) (v : EuclideanSpace ℝ (Fin 4)) : coordForm k ![v] = v k :=
  rfl

/-- The matrices from the standard frame to the two frames. -/
def frameTwist (b : Bool) (x : FlatTorus 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![if b then FlatTorus.winding 0 x else 1, 1]

/-- The twists are unitary. -/
theorem frameTwist_mem_unitaryGroup (b : Bool) (x : FlatTorus 4) :
    frameTwist b x ∈ unitaryGroup (Fin 2) ℂ := by
  have h : (starRingEnd ℂ) (FlatTorus.winding 0 x) * FlatTorus.winding 0 x = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, FlatTorus.norm_winding]
    simp
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [frameTwist, Matrix.mul_apply, h]

/-- The twists are smooth. -/
theorem contMDiff_frameTwist (b : Bool) (r s : Fin 2) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => frameTwist b x r s) := by
  fin_cases r <;> fin_cases s <;> cases b <;> simp [frameTwist] <;>
    first | exact contMDiff_const | exact FlatTorus.contMDiff_winding 0

/-- The adjoint twists are smooth. -/
theorem contMDiff_conj_frameTwist (b : Bool) (r s : Fin 2) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => (frameTwist b x)ᴴ r s) := by
  simpa [Function.comp_def] using
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp (contMDiff_frameTwist b s r)

/-- A product of smooth complex functions is smooth. -/
theorem contMDiff_complex_mul {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f g : N → ℂ} (hf : ContMDiff J 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff J 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => f x * g x) :=
  (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2).contMDiff.comp
    (hf.prodMk_space hg)

/-- Clifford multiplication of the product structure in the two frames. -/
def twistedClifford (b : Bool) (x : FlatTorus 4) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (LinearMap.mulRight ℝ (frameTwist b x)).comp flatMatrix

/-- The twisted Clifford matrices are unitary up to the factor `|v|²`. -/
theorem conjTranspose_twistedClifford_mul (b : Bool) (x : FlatTorus 4)
    (v : EuclideanSpace ℝ (Fin 4)) :
    (twistedClifford b x v)ᴴ * twistedClifford b x v = ((inner ℝ v v : ℝ) : ℂ) • 1 := by
  have h := (mem_unitaryGroup_iff').1 (frameTwist_mem_unitaryGroup b x)
  rw [star_eq_conjTranspose] at h
  change (flatMatrix v * frameTwist b x)ᴴ * (flatMatrix v * frameTwist b x) = _
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (flatMatrix v),
    conjTranspose_flatMatrix_mul]
  simp [h]

/-- The product spin-c structure of the flat torus read in the standard frame `false` and in the
twisted frame `true`. -/
def twoFrameTorus : SpincStructureFour (FlatTorus.metric 4) (FlatTorus.orientation 4) where
  Index := Bool
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := false
  mem_baseSet_at _ := mem_univ _
  coordPlus i j x := (frameTwist i x)ᴴ * frameTwist j x
  coordMinus _ _ _ := 1
  coordPlus_mem_unitaryGroup i j x _ :=
    mul_mem (Unitary.star_mem (frameTwist_mem_unitaryGroup i x)) (frameTwist_mem_unitaryGroup j x)
  coordMinus_mem_unitaryGroup _ _ _ _ := one_mem _
  coordPlus_mul i j k x _ := by
    have h := (mem_unitaryGroup_iff).1 (frameTwist_mem_unitaryGroup j x)
    rw [star_eq_conjTranspose] at h
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (frameTwist j x), h, Matrix.one_mul]
  coordMinus_mul _ _ _ _ _ := one_mul 1
  contMDiffOn_coordPlus i j r s := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((contMDiff_complex_mul (contMDiff_conj_frameTwist i r 0)
      (contMDiff_frameTwist j 0 s)).add (contMDiff_complex_mul (contMDiff_conj_frameTwist i r 1)
        (contMDiff_frameTwist j 1 s))).contMDiffOn
  contMDiffOn_coordMinus _ _ _ _ := contMDiffOn_const
  clifford i x := twistedClifford i x
  contMDiffOn_clifford i r s := by
    have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
        (fun p : TangentBundle (𝓡 4) (FlatTorus 4) => p.proj) := Bundle.contMDiff_proj _
    refine ((contMDiff_complex_mul (contMDiff_flatMatrix r 0)
      ((contMDiff_frameTwist i 0 s).comp hp)).add (contMDiff_complex_mul (contMDiff_flatMatrix r 1)
        ((contMDiff_frameTwist i 1 s).comp hp))).contMDiffOn.congr fun p _ => ?_
    show (flatMatrix (p.2 : EuclideanSpace ℝ (Fin 4)) * frameTwist i p.proj) r s = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  clifford_coordChange i j x _ v := by
    have h := (mem_unitaryGroup_iff).1 (frameTwist_mem_unitaryGroup i x)
    rw [star_eq_conjTranspose] at h
    show flatMatrix (v : EuclideanSpace ℝ (Fin 4)) * frameTwist i x *
      ((frameTwist i x)ᴴ * frameTwist j x) = 1 * (flatMatrix (v : EuclideanSpace ℝ (Fin 4)) *
        frameTwist j x)
    rw [Matrix.one_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (frameTwist i x), h, Matrix.one_mul]
  conjTranspose_clifford_mul i x _ v := conjTranspose_twistedClifford_mul i x v
  clifford_orientation i x _ b hb ho := by
    have h := flatTorus.clifford_orientation () x (mem_univ _) b hb ho
    have hu := (mem_unitaryGroup_iff).1 (frameTwist_mem_unitaryGroup i x)
    have hu' := (mem_unitaryGroup_iff').1 (frameTwist_mem_unitaryGroup i x)
    rw [star_eq_conjTranspose] at hu hu'
    show (flatMatrix (b 0 : EuclideanSpace ℝ (Fin 4)) * frameTwist i x)ᴴ *
      (flatMatrix (b 1 : EuclideanSpace ℝ (Fin 4)) * frameTwist i x) *
      (flatMatrix (b 2 : EuclideanSpace ℝ (Fin 4)) * frameTwist i x)ᴴ *
      (flatMatrix (b 3 : EuclideanSpace ℝ (Fin 4)) * frameTwist i x) = -1
    simp only [conjTranspose_mul]
    calc _ = (frameTwist i x)ᴴ * ((flatMatrix (b 0))ᴴ * flatMatrix (b 1) *
          (frameTwist i x * (frameTwist i x)ᴴ) * (flatMatrix (b 2))ᴴ * flatMatrix (b 3)) *
          frameTwist i x := by simp only [Matrix.mul_assoc]
      _ = (frameTwist i x)ᴴ * (-1) * frameTwist i x := by
          rw [hu, Matrix.mul_one]
          exact congrArg (fun X => (frameTwist i x)ᴴ * X * frameTwist i x) h
      _ = -1 := by simp [hu']

/-- The transition determinant from the twisted frame to the standard one is `χ`. -/
theorem det_coordPlus_false_true (x : FlatTorus 4) :
    (twoFrameTorus.coordPlus false true x).det = FlatTorus.winding 0 x := by
  simp [twoFrameTorus, frameTwist]

/-- The form of the connection with form `α` in the twisted frame, read in each frame. -/
def twoFrameForm (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) (b : Bool) :
    EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ :=
  if b then α else α - (2 * π) • coordForm 0

/-- The transition determinant between two of the frames. -/
theorem det_coordPlus_twoFrameTorus (a b : Bool) (y : FlatTorus 4) :
    (twoFrameTorus.coordPlus a b y).det =
      (starRingEnd ℂ) (if a then FlatTorus.winding 0 y else 1) *
        (if b then FlatTorus.winding 0 y else 1) := by
  cases a <;> cases b <;> simp [twoFrameTorus, frameTwist]

/-- The forms in the two frames differ by the logarithmic derivative of the transition. -/
theorem mfderiv_det_coordPlus_twoFrameTorus (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
    (i j : Bool) (x : FlatTorus 4) (v : EuclideanSpace ℝ (Fin 4)) :
    (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (twoFrameTorus.coordPlus i j y).det) x v : ℂ) =
      I * ((twoFrameForm α j ![v] - twoFrameForm α i ![v] : ℝ) : ℂ) *
        (twoFrameTorus.coordPlus i j x).det := by
  have hv := FlatTorus.mfderiv_winding (d := 4) 0 x v
  have hu := (FlatTorus.contMDiff_winding (d := 4) 0 x).mdifferentiableAt (by norm_num)
  cases i <;> cases j
  · rw [show (fun y => (twoFrameTorus.coordPlus false false y).det) = fun _ => (1 : ℂ) from
      funext fun y => by rw [det_coordPlus_twoFrameTorus]; simp, det_coordPlus_twoFrameTorus,
      mfderiv_const]
    simp [twoFrameForm]
    rfl
  · rw [show (fun y => (twoFrameTorus.coordPlus false true y).det) = FlatTorus.winding 0 from
      funext fun y => by rw [det_coordPlus_twoFrameTorus]; simp, det_coordPlus_twoFrameTorus]
    refine hv.trans ?_
    simp [twoFrameForm, coordForm_apply]
    ring_nf
    rfl
  · rw [show (fun y => (twoFrameTorus.coordPlus true false y).det) =
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ FlatTorus.winding 0 from
      funext fun y => by rw [det_coordPlus_twoFrameTorus]; simp, det_coordPlus_twoFrameTorus,
      mfderiv_comp x ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.mdifferentiableAt) hu,
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).hasMFDerivAt.mfderiv]
    refine (congrArg (starRingEnd ℂ) hv).trans ?_
    simp [twoFrameForm, coordForm_apply, map_ofNat]
    left
    ring_nf
  · have hone : ∀ y : FlatTorus 4,
        (starRingEnd ℂ) (FlatTorus.winding 0 y) * FlatTorus.winding 0 y = 1 := fun y => by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, FlatTorus.norm_winding]
      simp
    rw [show (fun y => (twoFrameTorus.coordPlus true true y).det) = fun _ => (1 : ℂ) from
      funext fun y => by rw [det_coordPlus_twoFrameTorus]; simp [hone],
      det_coordPlus_twoFrameTorus, mfderiv_const]
    simp [twoFrameForm, hone]
    rfl

/-- The matrices of the spin connection in the twisted frame. -/
def twistedSpinPlus (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := flatSpinForm (α - (2 * π) • coordForm 0) v +
    Matrix.diagonal ![2 * (π : ℂ) * I * (v 0 : ℂ), 0]
  map_add' v w := by
    rw [map_add]
    ext r s
    fin_cases r <;> fin_cases s <;> simp; ring
  map_smul' c v := by
    rw [map_smul]
    ext r s
    fin_cases r <;> fin_cases s <;> simp; ring

/-- The derivative of the twisted Clifford multiplication by a smooth field. -/
theorem mfderiv_twisted_clifford {Y : FlatTorus 4 → EuclideanSpace ℝ (Fin 4)} {x : FlatTorus 4}
    (hY : MDifferentiableAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Y x)
    (v : EuclideanSpace ℝ (Fin 4)) (a b : Fin 2) :
    (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (flatMatrix (Y y) * frameTwist true y) a b) x v : ℂ) =
      (flatMatrix (mfderiv (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Y x v) * frameTwist true x +
        flatMatrix (Y x) * frameTwist true x *
          Matrix.diagonal ![2 * (π : ℂ) * I * (v 0 : ℂ), 0]) a b := by
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℂ a b).comp flatMatrix)
  have hL : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => flatMatrix (Y y) a b) x :=
    L.differentiableAt.mdifferentiableAt.comp x hY
  have hd := mfderiv_flatMatrix_comp hY v a b
  have hw := (FlatTorus.contMDiff_winding (d := 4) 0 x).mdifferentiableAt (by norm_num)
  have hv := FlatTorus.mfderiv_winding (d := 4) 0 x v
  fin_cases b
  · have he : (fun y => (flatMatrix (Y y) * frameTwist true y) a 0) =
        fun y => flatMatrix (Y y) a 0 * FlatTorus.winding 0 y := by
      funext y; simp [Matrix.mul_apply, frameTwist]
    simp only [Fin.zero_eta] at hd hL ⊢
    rw [he]
    have h := congrArg (fun T : TangentSpace (𝓡 4) x →L[ℝ] ℂ => T v)
      (hL.hasMFDerivAt.mul' hw.hasMFDerivAt).mfderiv
    refine h.trans ?_
    change flatMatrix (Y x) a 0 *
        (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (FlatTorus.winding 0) x v) +
      (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => flatMatrix (Y y) a 0) x v) *
        FlatTorus.winding 0 x = _
    erw [hd, hv]
    simp [Matrix.mul_apply, frameTwist]
    ring
  · have he : (fun y => (flatMatrix (Y y) * frameTwist true y) a 1) =
        fun y => flatMatrix (Y y) a 1 := by
      funext y; simp [Matrix.mul_apply, frameTwist]
    simp only [Fin.mk_one] at hd hL ⊢
    rw [he]
    refine hd.trans ?_
    simp [Matrix.mul_apply, frameTwist]
    rfl

end Manifold.SpincStructureFour
