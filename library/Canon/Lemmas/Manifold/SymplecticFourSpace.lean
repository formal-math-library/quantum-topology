import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Lemmas.LinearAlgebra.OrthonormalGramDet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The symplectic vector space `ℝ⁴` and three fields of endomorphisms on it

On `ℝ⁴ = EuclideanSpace ℝ (Fin 4)` with the 2-form `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` this file records the
linear algebra and calculus needed to test notions of Kähler, almost Kähler and tame structures
in real dimension four, where compatibility with the form and integrability are not automatic.

## Main definitions

* `Manifold.FourSpace.pairing`, `Manifold.FourSpace.form`, `Manifold.FourSpace.twoForm`: the
  pairing `v₀w₁ - v₁w₀ + v₂w₃ - v₃w₂` as a bilinear map, as a field of bilinear forms on the
  tangent spaces and as an alternating 2-form.
* `Manifold.FourSpace.symplecticForm`: the symplectic manifold `(ℝ⁴, dx₀ ∧ dx₁ + dx₂ ∧ dx₃)`.
* `Manifold.FourSpace.complexStructure`: multiplication by `i` on `ℝ⁴ = ℂ²`.
* `Manifold.FourSpace.tameStructure`: a constant endomorphism squaring to `-1` on which the
  pairing is positive but not invariant.
* `Manifold.FourSpace.shearStructure`: a smooth field of endomorphisms squaring to `-1`, leaving
  the pairing invariant and positive, whose Nijenhuis tensor does not vanish.

## Main results

* `VectorField.mlieBracket_model_space`: on a normed space `mlieBracket` is `lieBracket`.
* `VectorField.mlieBracket_nijenhuis_const`: a constant endomorphism squaring to `-1` has zero
  Nijenhuis tensor.
* `Manifold.FourSpace.det_pairing`: the pairing has determinant `1` in an orthonormal basis.
* `Manifold.FourSpace.pairing_tameStructure_ne`: the pairing is not `tameStructure`-invariant.
* `Manifold.FourSpace.mlieBracket_nijenhuis_shearStructure_ne`: the Nijenhuis tensor of
  `shearStructure` on the coordinate fields `∂₀`, `∂₂` is nonzero at the origin.
-/

open Set VectorField
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FourSpace

/-- The pairing `v₀w₁ - v₁w₀ + v₂w₃ - v₃w₂` on `ℝ⁴`. -/
def pairing : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 1) -
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 0) +
    (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 3) -
    (EuclideanSpace.proj 3).smulRight (EuclideanSpace.proj 2)

/-- The pairing of `v` and `w` is `v₀w₁ - v₁w₀ + v₂w₃ - v₃w₂`. -/
theorem pairing_apply (v w : EuclideanSpace ℝ (Fin 4)) :
    pairing v w = v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2 := by
  simp [pairing]

/-- The matrix of the pairing in an orthonormal basis of `ℝ⁴` has determinant `1`. -/
theorem det_pairing :
    Matrix.det (Matrix.of fun i j =>
      pairing (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 4)) i)
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 4)) j)) = 1 := by
  refine (OrthonormalBasis.det_bilin_eq (EuclideanSpace.basisFun (Fin 4) ℝ)
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 4))) pairing.toLinearMap₁₂).trans ?_
  have hm : (Matrix.of fun i j : Fin 4 => pairing.toLinearMap₁₂
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pairing_apply]
  rw [hm]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The 2-form `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` on `ℝ⁴`. -/
def twoForm : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
      ((EuclideanSpace.proj 0).smulRight
        (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
          (EuclideanSpace.proj 1))) +
    ContinuousAlternatingMap.alternatizeUncurryFin
      ((EuclideanSpace.proj 2).smulRight
        (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
          (EuclideanSpace.proj 3)))

/-- The 2-form `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` takes a pair of vectors to their pairing. -/
theorem twoForm_apply (v w : EuclideanSpace ℝ (Fin 4)) : twoForm ![v, w] = pairing v w := by
  simp [twoForm, pairing_apply, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_succ, Fin.removeNth_apply]
  ring

/-- The pairing is nondegenerate: a vector whose pairing with every vector is zero is zero. -/
theorem eq_zero_of_pairing_eq_zero (v : EuclideanSpace ℝ (Fin 4)) (h : ∀ w, pairing v w = 0) :
    v = 0 := by
  have h0 := h (EuclideanSpace.single 0 1)
  have h1 := h (EuclideanSpace.single 1 1)
  have h2 := h (EuclideanSpace.single 2 1)
  have h3 := h (EuclideanSpace.single 3 1)
  simp [pairing_apply] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

/-- The pairing as a field of bilinear forms on the tangent spaces of `ℝ⁴`. -/
def form (z : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z →L[ℝ] ℝ := pairing

/-- `(ℝ⁴, dx₀ ∧ dx₁ + dx₂ ∧ dx₃)` as a symplectic manifold. -/
def symplecticForm : SymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) where
  toFun _ := twoForm
  contDiffWithinAt x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
        (fun _ => twoForm) x = fun _ => twoForm := by
      funext y
      ext v
      simp [Manifold.localTwoForm, chartAt_self_eq]
      rfl
    rw [h]
    exact contDiffWithinAt_const
  closed x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
        (fun _ => twoForm) x = fun _ => twoForm := by
      funext y
      ext v
      simp [Manifold.localTwoForm, chartAt_self_eq]
      rfl
    rw [h]
    simp only [extDerivWithin, fderivWithin_const_apply]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  nondegenerate _ (v : EuclideanSpace ℝ (Fin 4)) hv :=
    eq_zero_of_pairing_eq_zero v fun w => (twoForm_apply v w).symm.trans (hv w)

/-- The symplectic form of `ℝ⁴` takes a pair of tangent vectors at a point to their pairing. -/
theorem symplecticForm_apply (x v w : EuclideanSpace ℝ (Fin 4)) :
    symplecticForm.toFun x ![v, w] = form x v w :=
  twoForm_apply v w

/-- The complex structure `(v₀, v₁, v₂, v₃) ↦ (-v₁, v₀, -v₃, v₂)` of `ℝ⁴ = ℂ²`. -/
def complexStructure : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 (1 : ℝ)) -
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 3 (1 : ℝ)) -
    (EuclideanSpace.proj 3).smulRight (EuclideanSpace.single 2 (1 : ℝ))

/-- The complex structure takes `(v₀, v₁, v₂, v₃)` to `(-v₁, v₀, -v₃, v₂)`. -/
theorem complexStructure_apply (v : EuclideanSpace ℝ (Fin 4)) :
    complexStructure v = !₂[-v 1, v 0, -v 3, v 2] := by
  ext i
  fin_cases i <;> simp [complexStructure]

/-- The complex structure squares to `-1`. -/
theorem complexStructure_sq (v : EuclideanSpace ℝ (Fin 4)) :
    complexStructure (complexStructure v) = -v := by
  ext i
  fin_cases i <;> simp [complexStructure_apply]

/-- The pairing is invariant under the complex structure. -/
theorem pairing_complexStructure (v w : EuclideanSpace ℝ (Fin 4)) :
    pairing (complexStructure v) (complexStructure w) = pairing v w := by
  simp [pairing_apply, complexStructure_apply]
  ring

/-- The sum of the squares of the coordinates of a nonzero vector of `ℝ⁴` is positive. -/
theorem sum_sq_pos {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  by_contra hn
  have h0 : v 0 ^ 2 = 0 := by
    linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h1 : v 1 ^ 2 = 0 := by
    linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h2 : v 2 ^ 2 = 0 := by
    linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h3 : v 3 ^ 2 = 0 := by
    linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  refine hv ?_
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3

/-- The pairing of a nonzero vector with its image under the complex structure is positive. -/
theorem pairing_complexStructure_pos {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    0 < pairing v (complexStructure v) := by
  have h : pairing v (complexStructure v) = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    simp [pairing_apply, complexStructure_apply]
    ring
  rw [h]
  exact sum_sq_pos hv

/-- The endomorphism `(v₀, v₁, v₂, v₃) ↦ (-v₁, v₀, -v₁ - v₃, -v₀ + v₂)` of `ℝ⁴`: it squares to
`-1` and the pairing is positive on `(v, J v)`, but the pairing is not invariant under it. -/
def tameStructure : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  complexStructure - (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 2 (1 : ℝ)) -
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 3 (1 : ℝ))

/-- The endomorphism `tameStructure` takes `(v₀, v₁, v₂, v₃)` to `(-v₁, v₀, -v₁ - v₃, -v₀ + v₂)`. -/
theorem tameStructure_apply (v : EuclideanSpace ℝ (Fin 4)) :
    tameStructure v = !₂[-v 1, v 0, -v 1 - v 3, -v 0 + v 2] := by
  ext i
  fin_cases i <;> simp [tameStructure, complexStructure_apply] <;> ring

/-- The endomorphism `tameStructure` squares to `-1`. -/
theorem tameStructure_sq (v : EuclideanSpace ℝ (Fin 4)) :
    tameStructure (tameStructure v) = -v := by
  ext i
  fin_cases i <;> simp [tameStructure_apply]
  ring

/-- The pairing of a nonzero vector with its image under `tameStructure` is positive. -/
theorem pairing_tameStructure_pos {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    0 < pairing v (tameStructure v) := by
  have h : pairing v (tameStructure v) =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 * v 2 + v 1 * v 3 := by
    simp [pairing_apply, tameStructure_apply]
    ring
  rw [h]
  nlinarith [sum_sq_pos hv, sq_nonneg (v 0 - v 2), sq_nonneg (v 1 + v 3)]

/-- The pairing is not invariant under `tameStructure`: the images of the basis vectors `e₀` and
`e₃` do not have the pairing of `e₀` and `e₃`. -/
theorem pairing_tameStructure_ne :
    pairing (tameStructure (EuclideanSpace.single 0 1))
        (tameStructure (EuclideanSpace.single 3 1)) ≠
      pairing (EuclideanSpace.single 0 1) (EuclideanSpace.single 3 1) := by
  simp [pairing_apply, tameStructure_apply]

/-- The field of endomorphisms `J_x (v₀, v₁, v₂, v₃) = (t v₀ - v₁, (1 + t²) v₀ - t v₁, -v₃, v₂)`
of `ℝ⁴`, `t = x₂`: the conjugate of `complexStructure` by the shear `(v₀, v₁) ↦ (v₀, v₁ + t v₀)`. -/
def shearStructure (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  complexStructure +
    x 2 • ((EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 (1 : ℝ)) -
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 (1 : ℝ))) +
    x 2 ^ 2 • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 (1 : ℝ))

/-- With `t = x₂`, the endomorphism `shearStructure x` takes a vector `(v₀, v₁, v₂, v₃)` to the
vector `(t v₀ - v₁, (1 + t²) v₀ - t v₁, -v₃, v₂)`. -/
theorem shearStructure_apply (x v : EuclideanSpace ℝ (Fin 4)) :
    shearStructure x v =
      !₂[x 2 * v 0 - v 1, (1 + x 2 ^ 2) * v 0 - x 2 * v 1, -v 3, v 2] := by
  ext i
  fin_cases i <;> simp [shearStructure, complexStructure_apply] <;> ring

/-- Every endomorphism `shearStructure x` squares to `-1`. -/
theorem shearStructure_sq (x v : EuclideanSpace ℝ (Fin 4)) :
    shearStructure x (shearStructure x v) = -v := by
  ext i
  fin_cases i <;> simp [shearStructure_apply] <;> ring

/-- The pairing is invariant under every endomorphism `shearStructure x`. -/
theorem pairing_shearStructure (x v w : EuclideanSpace ℝ (Fin 4)) :
    pairing (shearStructure x v) (shearStructure x w) = pairing v w := by
  simp [pairing_apply, shearStructure_apply]
  ring

/-- The pairing of a nonzero vector with its image under `shearStructure x` is positive. -/
theorem pairing_shearStructure_pos (x : EuclideanSpace ℝ (Fin 4))
    {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) : 0 < pairing v (shearStructure x v) := by
  have h : pairing v (shearStructure x v) =
      v 0 ^ 2 + (x 2 * v 0 - v 1) ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    simp [pairing_apply, shearStructure_apply]
    ring
  rw [h]
  by_contra hn
  have h0 : v 0 ^ 2 = 0 := by
    linarith [sq_nonneg (v 0), sq_nonneg (x 2 * v 0 - v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h1 : (x 2 * v 0 - v 1) ^ 2 = 0 := by
    linarith [sq_nonneg (v 0), sq_nonneg (x 2 * v 0 - v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h2 : v 2 ^ 2 = 0 := by
    linarith [sq_nonneg (v 0), sq_nonneg (x 2 * v 0 - v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h3 : v 3 ^ 2 = 0 := by
    linarith [sq_nonneg (v 0), sq_nonneg (x 2 * v 0 - v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h0' : v 0 = 0 := by simpa using h0
  have h1' : v 1 = 0 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
    rw [h0'] at this
    linarith
  have hs := sum_sq_pos hv
  rw [h0', h1', h2, h3] at hs
  simp at hs

/-- The field of endomorphisms `shearStructure` is smooth. -/
theorem contDiff_shearStructure : ContDiff ℝ ∞ shearStructure := by
  have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 2 :=
    (EuclideanSpace.proj (2 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
  exact (contDiff_const.add (h2.smul contDiff_const)).add ((h2.pow 2).smul contDiff_const)

/-- In the direction `u`, the derivative at the origin of the map `x ↦ shearStructure x v` is the
vector `u₂ (v₀ e₀ - v₁ e₁)`. -/
theorem fderiv_shearStructure_zero (v u : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fun y => shearStructure y v) 0 u =
      u 2 • (v 0 • EuclideanSpace.single 0 (1 : ℝ) - v 1 • EuclideanSpace.single 1 (1 : ℝ)) := by
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 2)
      (EuclideanSpace.proj (2 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (2 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have h := ((hasFDerivAt_const (complexStructure v) (0 : EuclideanSpace ℝ (Fin 4))).add
    (h2.smul_const (v 0 • EuclideanSpace.single 0 (1 : ℝ) -
      v 1 • EuclideanSpace.single 1 (1 : ℝ)))).add
    ((h2.pow 2).smul_const (v 0 • EuclideanSpace.single 1 (1 : ℝ)))
  have he : (fun y : EuclideanSpace ℝ (Fin 4) => shearStructure y v) = fun y =>
      complexStructure v + y 2 • (v 0 • EuclideanSpace.single 0 (1 : ℝ) -
        v 1 • EuclideanSpace.single 1 (1 : ℝ)) +
        y 2 ^ 2 • v 0 • EuclideanSpace.single 1 (1 : ℝ) := by
    funext y
    simp [shearStructure]
  have h' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) =>
      complexStructure v + y 2 • (v 0 • EuclideanSpace.single 0 (1 : ℝ) -
        v 1 • EuclideanSpace.single 1 (1 : ℝ)) + y 2 ^ 2 • v 0 • EuclideanSpace.single 1 (1 : ℝ))
      _ 0 := h
  rw [he, h'.fderiv]
  simp

end Manifold.FourSpace

/-- On a normed space, the Lie bracket of vector fields of the manifold structure is the Lie
bracket of the vector space. -/
theorem VectorField.mlieBracket_model_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V W : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) :
    mlieBracket 𝓘(ℝ, E) V W x = lieBracket ℝ (fun y => (V y : E)) (fun y => (W y : E)) x := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  exact congrFun lieBracketWithin_univ x

/-- A constant endomorphism of a normed space that squares to `-1` has vanishing Nijenhuis
tensor. -/
theorem VectorField.lieBracket_nijenhuis_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) {X Y : E → E} {x : E}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    lieBracket ℝ (fun y => J (X y)) (fun y => J (Y y)) x -
      J (lieBracket ℝ (fun y => J (X y)) Y x) -
      J (lieBracket ℝ X (fun y => J (Y y)) x) - lieBracket ℝ X Y x = 0 := by
  have h (Z : E → E) (hZ : DifferentiableAt ℝ Z x) :
      fderiv ℝ (fun y => J (Z y)) x = J.comp (fderiv ℝ Z x) :=
    (J.hasFDerivAt.comp x hZ.hasFDerivAt).fderiv
  simp only [lieBracket_eq, h X hX, h Y hY, ContinuousLinearMap.comp_apply, map_sub, hJ]
  abel

/-- A constant field of endomorphisms of the tangent spaces of a normed space that squares to
`-1` has vanishing Nijenhuis tensor. -/
theorem VectorField.mlieBracket_nijenhuis_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (J : Π x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (J₀ : E →L[ℝ] E)
    (hJ : ∀ x, J x = J₀) (hsq : ∀ v, J₀ (J₀ v) = -v)
    (X Y : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E)
    (hX : DifferentiableAt ℝ (fun y => (X y : E)) x)
    (hY : DifferentiableAt ℝ (fun y => (Y y : E)) x) :
    mlieBracket 𝓘(ℝ, E) (fun y => J y (X y)) (fun y => J y (Y y)) x -
      J x (mlieBracket 𝓘(ℝ, E) (fun y => J y (X y)) Y x) -
      J x (mlieBracket 𝓘(ℝ, E) X (fun y => J y (Y y)) x) - mlieBracket 𝓘(ℝ, E) X Y x = 0 := by
  obtain rfl : J = fun _ => J₀ := funext hJ
  simp only [mlieBracket_model_space]
  exact lieBracket_nijenhuis_const J₀ hsq hX hY

namespace Manifold.FourSpace

/-- The Nijenhuis tensor of `shearStructure`, written with the Lie bracket of the vector space, does
not vanish at the origin on the constant fields `e₀` and `e₂`. -/
theorem lieBracket_nijenhuis_shearStructure_ne :
    lieBracket ℝ (fun y => shearStructure y (EuclideanSpace.single 0 1))
        (fun y => shearStructure y (EuclideanSpace.single 2 1)) 0 -
      shearStructure 0 (lieBracket ℝ (fun y => shearStructure y (EuclideanSpace.single 0 1))
        (fun _ => EuclideanSpace.single 2 1) 0) -
      shearStructure 0 (lieBracket ℝ (fun _ => EuclideanSpace.single 0 1)
        (fun y => shearStructure y (EuclideanSpace.single 2 1)) 0) -
      lieBracket ℝ (fun _ : EuclideanSpace ℝ (Fin 4) => EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
        (fun _ => EuclideanSpace.single 2 1) 0 ≠ 0 := by
  intro h
  simp only [lieBracket_eq, fderiv_shearStructure_zero, fderiv_fun_const,
    Pi.zero_apply, zero_apply] at h
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) h
  simp [shearStructure_apply] at h1

/-- The field `shearStructure` is not integrable: its Nijenhuis tensor does not vanish at the
origin on the coordinate fields `∂₀`, `∂₂`. -/
theorem mlieBracket_nijenhuis_shearStructure_ne
    (J : Π x : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)
    (hJ : ∀ x, J x = shearStructure x)
    (X Y : Π x : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)
    (hX : ∀ x, X x = EuclideanSpace.single 0 1) (hY : ∀ x, Y x = EuclideanSpace.single 2 1) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y => J y (X y)) (fun y => J y (Y y)) 0 -
      J 0 (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y => J y (X y)) Y 0) -
      J 0 (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) X (fun y => J y (Y y)) 0) -
      mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) X Y 0 ≠ 0 := by
  obtain rfl : J = fun x => shearStructure x := funext hJ
  simp only [mlieBracket_model_space]
  obtain rfl : X = fun _ => EuclideanSpace.single 0 1 := funext hX
  obtain rfl : Y = fun _ => EuclideanSpace.single 2 1 := funext hY
  exact lieBracket_nijenhuis_shearStructure_ne

end Manifold.FourSpace

end
