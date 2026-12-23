import Canon.Lemmas.Manifold.Nilmanifold.CubeIntegral
import Canon.Lemmas.Manifold.Nilmanifold.Frame
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The degree of a map of the Heisenberg nilmanifold

Let `Φ` be a smooth map of `ℝ³` that covers a map of the Heisenberg nilmanifold to itself, and let
`a₁ b₂ - a₂ b₁` be the determinant of the map it induces on the torus at the base.  The integral of
the Jacobian determinant of `Φ` over the unit cube, the degree of the map, is the square of this
determinant: the Jacobian determinant is the square plus derivatives, along the left-invariant
frame, of functions on the nilmanifold.  So no map of the nilmanifold to itself has negative degree.

## Main definitions

* `Manifold.Nilmanifold.invariants`: the smooth functions on `ℝ³` that come from the nilmanifold.

## Main results

* `Manifold.Nilmanifold.cubeIntegral_derivX`, `Manifold.Nilmanifold.cubeIntegral_derivY`,
  `Manifold.Nilmanifold.cubeIntegral_derivZ`: the derivatives of such functions along the frame have
  integral zero over the unit cube.
* `Manifold.Nilmanifold.cubeIntegral_det`: the integral of the Jacobian determinant.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Nilmanifold

/-- The Jacobian determinant of three elements `u`, `v`, `w` of an algebra with respect to three
derivations `X`, `Y`, `Z` with `[X, Y] = Z` and `Z` central is a constant plus derivatives.  Here
`u₀` and `v₀` are elements whose derivatives are the constants `a₁`, `a₂`, `0` and `b₁`, `b₂`, `0`,
and the constant is the square of `a₁ b₂ - a₂ b₁`. -/
theorem det_eq_add_divergence {R : Type*} [CommRing R] [Algebra ℝ R] (X Y Z : Derivation ℝ R R)
    (hXY : ∀ r, X (Y r) = Y (X r) + Z r) (hXZ : ∀ r, X (Z r) = Z (X r))
    (hYZ : ∀ r, Y (Z r) = Z (Y r)) (a₁ a₂ b₁ b₂ : ℝ) {u₀ v₀ : R}
    (hXu : X u₀ = algebraMap ℝ R a₁) (hYu : Y u₀ = algebraMap ℝ R a₂) (hZu : Z u₀ = 0)
    (hXv : X v₀ = algebraMap ℝ R b₁) (hYv : Y v₀ = algebraMap ℝ R b₂) (hZv : Z v₀ = 0)
    (u v w : R) :
    X u * (Y v * Z w - Z v * Y w) - Y u * (X v * Z w - Z v * X w) +
        Z u * (X v * Y w - Y v * X w) =
      algebraMap ℝ R (a₁ * b₂ - a₂ * b₁) ^ 2 +
        X ((u - u₀) * (Y v * (Z w - u₀ * Z v) - Z v * (Y w - u₀ * Y v)) -
          algebraMap ℝ R a₂ * ((v - v₀) * (Z w - u₀ * Z v)) +
          algebraMap ℝ R (a₁ * b₂ - a₂ * b₁) *
            ((Y w - u₀ * Y v) - algebraMap ℝ R a₂ * (v - v₀))) +
        Y ((u - u₀) * (Z v * (X w - u₀ * X v) - X v * (Z w - u₀ * Z v)) +
          algebraMap ℝ R a₁ * ((v - v₀) * (Z w - u₀ * Z v)) +
          algebraMap ℝ R (a₁ * b₂ - a₂ * b₁) *
            (algebraMap ℝ R a₁ * (v - v₀) - (X w - u₀ * X v))) +
        Z ((u - u₀) * (X v * (Y w - u₀ * Y v) - Y v * (X w - u₀ * X v)) -
          (v - v₀) * (algebraMap ℝ R a₁ * (Y w - u₀ * Y v) -
            algebraMap ℝ R a₂ * (X w - u₀ * X v))) := by
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_algebraMap, hXu, hYu,
    hZu, hXv, hYv, hZv, hXY, hXZ, hYZ, map_mul]
  ring

/-- Euclidean space of dimension three. -/
private abbrev V : Type := EuclideanSpace ℝ (Fin 3)

/-- The determinant of an endomorphism of `ℝ³`, from its values on the frame `X`, `Y`, `Z` at a
point. -/
theorem det_eq_frame (L : V →L[ℝ] V) (p : V) :
    L.det = L (fieldX p) 0 * (L (fieldY p) 1 * L (fieldZ p) 2 - L (fieldZ p) 1 * L (fieldY p) 2) -
      L (fieldY p) 0 * (L (fieldX p) 1 * L (fieldZ p) 2 - L (fieldZ p) 1 * L (fieldX p) 2) +
      L (fieldZ p) 0 * (L (fieldX p) 1 * L (fieldY p) 2 - L (fieldY p) 1 * L (fieldX p) 2) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, fieldX, fieldY, fieldZ]
  ring

/-- The algebra of the smooth functions on `ℝ³` which are invariant under the left translations by
`(1, 0, 0)` and `(0, 1, 0)`, that is, of the smooth functions on the nilmanifold. -/
def invariants : Subalgebra ℝ C^∞⟮𝓘(ℝ, V), V; ℝ⟯ where
  carrier := {F | ∀ p, F (translate 1 0 0 p) = F p ∧ F (translate 0 1 0 p) = F p}
  mul_mem' {F G} hF hG p := by
    change F _ * G _ = F _ * G _ ∧ F _ * G _ = F _ * G _
    rw [(hF p).1, (hG p).1, (hF p).2, (hG p).2]
    exact ⟨rfl, rfl⟩
  add_mem' {F G} hF hG p := by
    change F _ + G _ = F _ + G _ ∧ F _ + G _ = F _ + G _
    rw [(hF p).1, (hG p).1, (hF p).2, (hG p).2]
    exact ⟨rfl, rfl⟩
  algebraMap_mem' c p := ⟨rfl, rfl⟩

/-- A derivation of the algebra of smooth functions on `ℝ³` is left-invariant if it commutes with
the left translations of the Heisenberg group. -/
def IsLeftInvariant (D : Derivation ℝ C^∞⟮𝓘(ℝ, V), V; ℝ⟯ C^∞⟮𝓘(ℝ, V), V; ℝ⟯) : Prop :=
  ∀ ⦃a b c : ℝ⦄ ⦃f g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯⦄, (∀ q, f (translate a b c q) = g q) →
    ∀ p, D f (translate a b c p) = D g p

/-- The derivative along a field which the left translations carry to itself is left-invariant. -/
theorem isLeftInvariant_alongField {ξ : V → V} (hξ : ContDiff ℝ ∞ ξ)
    (h : ∀ a b c p, translateDeriv a (ξ p) = ξ (translate a b c p)) :
    IsLeftInvariant (alongField ξ hξ) := fun a b c _ _ hfg p =>
  alongField_apply_of_comp_eq hξ (hasFDerivAt_translate a b c p).differentiableAt
    ((congrArg (fun L : V →L[ℝ] V => L (ξ p)) (hasFDerivAt_translate a b c p).fderiv).trans
      (h a b c p)) hfg

/-- The derivative along `X` is left-invariant. -/
theorem isLeftInvariant_derivX : IsLeftInvariant derivX :=
  isLeftInvariant_alongField _ fun a b c p => by simp [translateDeriv, fieldX]

/-- The derivative along `Y` is left-invariant. -/
theorem isLeftInvariant_derivY : IsLeftInvariant derivY :=
  isLeftInvariant_alongField _ fun a b c p => by
    ext i
    fin_cases i <;> simp [translateDeriv, translate, fieldY]

/-- The derivative along `Z` is left-invariant. -/
theorem isLeftInvariant_derivZ : IsLeftInvariant derivZ :=
  isLeftInvariant_alongField _ fun a b c p => by simp [translateDeriv, fieldZ]

/-- A left-invariant derivative of a smooth function on the nilmanifold is one again. -/
theorem IsLeftInvariant.mem_invariants
    {D : Derivation ℝ C^∞⟮𝓘(ℝ, V), V; ℝ⟯ C^∞⟮𝓘(ℝ, V), V; ℝ⟯} (hD : IsLeftInvariant D)
    {F : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} (hF : F ∈ invariants) : D F ∈ invariants := fun p =>
  ⟨hD (fun q => (hF q).1) p, hD (fun q => (hF q).2) p⟩

/-- A smooth function on the nilmanifold has period one in `y`. -/
theorem apply_add_one_second {F : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} (hF : F ∈ invariants) (x y z : ℝ) :
    F !₂[x, y + 1, z] = F !₂[x, y, z] := by
  have h := (hF !₂[x, y, z]).2
  simpa [translate] using h

/-- The invariance of a smooth function on the nilmanifold under the left translation by
`(1, 0, 0)`. -/
theorem apply_add_one_first {F : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} (hF : F ∈ invariants) (x y z : ℝ) :
    F !₂[x + 1, y, z + y] = F !₂[x, y, z] := by
  have h := (hF !₂[x, y, z]).1
  simpa [translate] using h

/-- A smooth function on the nilmanifold has period one in `z`. -/
theorem apply_add_one_third {F : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} (hF : F ∈ invariants) (x y z : ℝ) :
    F !₂[x, y, z + 1] = F !₂[x, y, z] := by
  have h1 := apply_add_one_first hF (x - 1) y (z - y)
  have h2 := apply_add_one_second hF (x - 1) y (z - y)
  have h3 := apply_add_one_first hF (x - 1) (y + 1) (z - y)
  have h4 := apply_add_one_second hF x y (z + 1)
  rw [sub_add_cancel, sub_add_cancel] at h1
  rw [sub_add_cancel, show z - y + (y + 1) = z + 1 by ring] at h3
  rw [← h4, h3, h2, h1]

/-- The integral over the unit cube of the derivative of a function on the nilmanifold along `X`. -/
theorem cubeIntegral_derivX {F : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} (hF : F ∈ invariants) :
    cubeIntegral (derivX F) = 0 :=
  cubeIntegral_single_zero (F.contMDiff.contDiff.of_le (by simp)) (apply_add_one_first hF)
    (apply_add_one_third hF)

/-- The integral over the unit cube of the derivative of a function on the nilmanifold along `Z`. -/
theorem cubeIntegral_derivZ {F : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} (hF : F ∈ invariants) :
    cubeIntegral (derivZ F) = 0 :=
  cubeIntegral_single_two (F.contMDiff.contDiff.of_le (by simp)) (apply_add_one_third hF)

/-- The integral over the unit cube of the derivative of a function on the nilmanifold along `Y`. -/
theorem cubeIntegral_derivY {F : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} (hF : F ∈ invariants) :
    cubeIntegral (derivY F) = 0 := by
  have hF1 : ContDiff ℝ 1 F := F.contMDiff.contDiff.of_le (by simp)
  have hproj : ContDiff ℝ 1 fun p : V => p 0 := (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff
  have h1 : ∀ p : V, fderiv ℝ (fun p : V => p 0 * F p) p (EuclideanSpace.single 2 1) =
      p 0 * fderiv ℝ F p (EuclideanSpace.single 2 1) := by
    intro p
    have h2 : HasFDerivAt (fun p : V => p 0) (EuclideanSpace.proj 0 : V →L[ℝ] ℝ) p :=
      (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).hasFDerivAt
    have h3 : fderiv ℝ (fun p : V => p 0 * F p) p = _ :=
      (h2.mul (hF1.differentiable one_ne_zero p).hasFDerivAt).fderiv
    rw [h3]
    simp
  have h2 : ⇑(derivY F) = fun p : V => fderiv ℝ F p (EuclideanSpace.single 1 1) +
      fderiv ℝ (fun p : V => p 0 * F p) p (EuclideanSpace.single 2 1) := by
    funext p
    rw [h1]
    simp [derivY, alongField_apply, fieldY]
  rw [h2, cubeIntegral_add ((hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (((hproj.mul hF1).continuous_fderiv one_ne_zero).clm_apply continuous_const),
    cubeIntegral_single_one hF1 (apply_add_one_second hF),
    cubeIntegral_single_two (hproj.mul hF1) fun x y z => by
      simp [apply_add_one_third hF x y z], add_zero]

/-- The coordinates of a smooth map to `ℝ³`, as smooth functions. -/
def coordinate {Φ : V → V} (hΦ : ContDiff ℝ ∞ Φ) (i : Fin 3) : C^∞⟮𝓘(ℝ, V), V; ℝ⟯ :=
  ⟨fun p => Φ p i, ((EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.comp hΦ).contMDiff⟩

/-- The derivative of a coordinate of a smooth map along a field. -/
theorem alongField_coordinate {ξ : V → V} (hξ : ContDiff ℝ ∞ ξ) {Φ : V → V} (hΦ : ContDiff ℝ ∞ Φ)
    (i : Fin 3) (p : V) : alongField ξ hξ (coordinate hΦ i) p = fderiv ℝ Φ p (ξ p) i := by
  have h : HasFDerivAt (fun p => Φ p i) _ p :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp p
      (hΦ.differentiable (by simp) p).hasFDerivAt
  change fderiv ℝ (fun p => Φ p i) p (ξ p) = _
  rw [h.fderiv]
  rfl

/-- The values of the frame on the coordinate functions of `ℝ³`. -/
theorem deriv_coordinate_id :
    derivX (coordinate contDiff_id 0) = 1 ∧ derivX (coordinate contDiff_id 1) = 0 ∧
    derivY (coordinate contDiff_id 0) = 0 ∧ derivY (coordinate contDiff_id 1) = 1 ∧
    derivZ (coordinate contDiff_id 0) = 0 ∧ derivZ (coordinate contDiff_id 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext p <;>
    refine (alongField_coordinate _ contDiff_id _ p).trans ?_ <;>
    simp [fieldX, fieldY, fieldZ]

/-- The integral over the unit cube of the Jacobian determinant of three functions `u`, `v`, `w`
on `ℝ³` which the left translations by `(1, 0, 0)` and `(0, 1, 0)` change as the coordinates are
changed by the left translations by `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)`. -/
theorem cubeIntegral_jacobian {u v w : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (hu₁ : ∀ p, u (translate 1 0 0 p) = u p + a₁) (hu₂ : ∀ p, u (translate 0 1 0 p) = u p + a₂)
    (hv₁ : ∀ p, v (translate 1 0 0 p) = v p + b₁) (hv₂ : ∀ p, v (translate 0 1 0 p) = v p + b₂)
    (hw₁ : ∀ p, w (translate 1 0 0 p) = w p + c₁ + a₁ * v p)
    (hw₂ : ∀ p, w (translate 0 1 0 p) = w p + c₂ + a₂ * v p) :
    cubeIntegral (derivX u * (derivY v * derivZ w - derivZ v * derivY w) -
      derivY u * (derivX v * derivZ w - derivZ v * derivX w) +
      derivZ u * (derivX v * derivY w - derivY v * derivX w) : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) =
        (a₁ * b₂ - a₂ * b₁) ^ 2 := by
  let K := algebraMap ℝ C^∞⟮𝓘(ℝ, V), V; ℝ⟯
  have hK : ∀ c p, K c p = c := fun c p => rfl
  obtain ⟨hXx, hXy, hYx, hYy, hZx, hZy⟩ := deriv_coordinate_id
  have hx₁ : ∀ p, coordinate contDiff_id 0 (translate 1 0 0 p) = coordinate contDiff_id 0 p + 1 :=
    fun p => rfl
  have hx₂ : ∀ p, coordinate contDiff_id 0 (translate 0 1 0 p) = coordinate contDiff_id 0 p :=
    fun p => add_zero _
  have hy₁ : ∀ p, coordinate contDiff_id 1 (translate 1 0 0 p) = coordinate contDiff_id 1 p :=
    fun p => add_zero _
  have hy₂ : ∀ p, coordinate contDiff_id 1 (translate 0 1 0 p) = coordinate contDiff_id 1 p + 1 :=
    fun p => rfl
  generalize coordinate contDiff_id 0 = x at *
  generalize coordinate contDiff_id 1 = y at *
  have hf : u - (K a₁ * x + K a₂ * y) ∈ invariants := fun p => by
    constructor
    · change u _ - (K a₁ _ * x _ + K a₂ _ * y _) = u _ - (K a₁ _ * x _ + K a₂ _ * y _)
      rw [hu₁, hx₁, hy₁, hK, hK, hK, hK]
      ring
    · change u _ - (K a₁ _ * x _ + K a₂ _ * y _) = u _ - (K a₁ _ * x _ + K a₂ _ * y _)
      rw [hu₂, hx₂, hy₂, hK, hK, hK, hK]
      ring
  have hg : v - (K b₁ * x + K b₂ * y) ∈ invariants := fun p => by
    constructor
    · change v _ - (K b₁ _ * x _ + K b₂ _ * y _) = v _ - (K b₁ _ * x _ + K b₂ _ * y _)
      rw [hv₁, hx₁, hy₁, hK, hK, hK, hK]
      ring
    · change v _ - (K b₁ _ * x _ + K b₂ _ * y _) = v _ - (K b₁ _ * x _ + K b₂ _ * y _)
      rw [hv₂, hx₂, hy₂, hK, hK, hK, hK]
      ring
  have hv : ∀ {D} (hD : IsLeftInvariant D), D v ∈ invariants := fun {D} hD p => by
    refine ⟨(hD (g := v + K b₁) hv₁ p).trans ?_, (hD (g := v + K b₂) hv₂ p).trans ?_⟩ <;>
      rw [map_add, Derivation.map_algebraMap, add_zero]
  have hw : ∀ {D} (hD : IsLeftInvariant D),
      D w - (K a₁ * x + K a₂ * y) * D v ∈ invariants := fun {D} hD p => by
    have h₁ := hD (g := w + K c₁ + K a₁ * v) hw₁ p
    have h₂ := hD (g := w + K c₂ + K a₂ * v) hw₂ p
    rw [map_add, map_add, Derivation.map_algebraMap, add_zero, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, add_zero] at h₁ h₂
    constructor
    · change D w _ - (K a₁ _ * x _ + K a₂ _ * y _) * D v _ =
        D w _ - (K a₁ _ * x _ + K a₂ _ * y _) * D v _
      rw [h₁, (hv hD p).1, hx₁, hy₁, hK, hK, hK, hK]
      change D w p + a₁ * D v p - _ = _
      ring
    · change D w _ - (K a₁ _ * x _ + K a₂ _ * y _) * D v _ =
        D w _ - (K a₁ _ * x _ + K a₂ _ * y _) * D v _
      rw [h₂, (hv hD p).2, hx₂, hy₂, hK, hK, hK, hK]
      change D w p + a₂ * D v p - _ = _
      ring
  have hX := isLeftInvariant_derivX
  have hY := isLeftInvariant_derivY
  have hZ := isLeftInvariant_derivZ
  have hmem : ∀ c, K c ∈ invariants := fun c => invariants.algebraMap_mem c
  have hadd : ∀ F G : C^∞⟮𝓘(ℝ, V), V; ℝ⟯, cubeIntegral (F + G : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) =
      cubeIntegral F + cubeIntegral G := fun F G =>
    cubeIntegral_add F.contMDiff.continuous G.contMDiff.continuous
  have hD : ∀ {D : Derivation ℝ C^∞⟮𝓘(ℝ, V), V; ℝ⟯ C^∞⟮𝓘(ℝ, V), V; ℝ⟯} (c d : ℝ),
      D (K c * x + K d * y) = K c * D x + K d * D y := fun {D} c d => by
    rw [map_add, Derivation.leibniz, Derivation.leibniz, Derivation.map_algebraMap,
      Derivation.map_algebraMap, smul_zero, smul_zero, add_zero, add_zero]
    rfl
  rw [det_eq_add_divergence derivX derivY derivZ derivX_derivY derivX_derivZ derivY_derivZ
    a₁ a₂ b₁ b₂ (u₀ := K a₁ * x + K a₂ * y) (v₀ := K b₁ * x + K b₂ * y)
    (by rw [hD, hXx, hXy, mul_one, mul_zero, add_zero])
    (by rw [hD, hYx, hYy, mul_one, mul_zero, zero_add])
    (by rw [hD, hZx, hZy, mul_zero, mul_zero, add_zero])
    (by rw [hD, hXx, hXy, mul_one, mul_zero, add_zero])
    (by rw [hD, hYx, hYy, mul_one, mul_zero, zero_add])
    (by rw [hD, hZx, hZy, mul_zero, mul_zero, add_zero]), hadd, hadd, hadd,
    cubeIntegral_derivX, cubeIntegral_derivY, cubeIntegral_derivZ, add_zero, add_zero, add_zero]
  · rw [← map_pow]
    exact cubeIntegral_const _
  · exact sub_mem (mul_mem hf (sub_mem (mul_mem (hv hX) (hw hY)) (mul_mem (hv hY) (hw hX))))
      (mul_mem hg (sub_mem (mul_mem (hmem _) (hw hY)) (mul_mem (hmem _) (hw hX))))
  · exact add_mem (add_mem (mul_mem hf (sub_mem (mul_mem (hv hZ) (hw hX))
      (mul_mem (hv hX) (hw hZ)))) (mul_mem (hmem _) (mul_mem hg (hw hZ))))
      (mul_mem (hmem _) (sub_mem (mul_mem (hmem _) hg) (hw hX)))
  · exact add_mem (sub_mem (mul_mem hf (sub_mem (mul_mem (hv hY) (hw hZ))
      (mul_mem (hv hZ) (hw hY)))) (mul_mem (hmem _) (mul_mem hg (hw hZ))))
      (mul_mem (hmem _) (sub_mem (hw hY) (mul_mem (hmem _) hg)))

/-- **The degree of a map of the nilmanifold.**  Let `Φ` be a smooth map of `ℝ³` that carries the
left translations by `(1, 0, 0)` and `(0, 1, 0)` to the left translations by `(a₁, b₁, c₁)` and
`(a₂, b₂, c₂)`.  Then the integral of its Jacobian determinant over the unit cube is the square of
the determinant `a₁ b₂ - a₂ b₁`. -/
theorem cubeIntegral_det {Φ : V → V} (hΦ : ContDiff ℝ ∞ Φ) {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h₁ : ∀ p, Φ (translate 1 0 0 p) = translate a₁ b₁ c₁ (Φ p))
    (h₂ : ∀ p, Φ (translate 0 1 0 p) = translate a₂ b₂ c₂ (Φ p)) :
    cubeIntegral (fun p => (fderiv ℝ Φ p).det) = (a₁ * b₂ - a₂ * b₁) ^ 2 := by
  rw [← cubeIntegral_jacobian (u := coordinate hΦ 0) (v := coordinate hΦ 1) (w := coordinate hΦ 2)
    (fun p => congrArg (fun q : V => q 0) (h₁ p)) (fun p => congrArg (fun q : V => q 0) (h₂ p))
    (fun p => congrArg (fun q : V => q 1) (h₁ p)) (fun p => congrArg (fun q : V => q 1) (h₂ p))
    (fun p => congrArg (fun q : V => q 2) (h₁ p)) (fun p => congrArg (fun q : V => q 2) (h₂ p))]
  congr 1
  funext p
  have hX : ∀ i, derivX (coordinate hΦ i) p = fderiv ℝ Φ p (fieldX p) i :=
    fun i => alongField_coordinate _ hΦ i p
  have hY : ∀ i, derivY (coordinate hΦ i) p = fderiv ℝ Φ p (fieldY p) i :=
    fun i => alongField_coordinate _ hΦ i p
  have hZ : ∀ i, derivZ (coordinate hΦ i) p = fderiv ℝ Φ p (fieldZ p) i :=
    fun i => alongField_coordinate _ hΦ i p
  rw [det_eq_frame _ p, ← hX, ← hX, ← hX, ← hY, ← hY, ← hY, ← hZ, ← hZ, ← hZ]
  rfl

end Manifold.Nilmanifold
