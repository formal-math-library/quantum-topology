/-
The determinant of the linearised equation for the meeting that appears at a wall.
-/
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The determinant at a wall

A complex linear equation `A (z, τ) = 0` has at `τ = 0` a solution `w` with `p w = 1`.  If `τ` is
replaced by `c * Re (p z) + i k` with a new real unknown `k`, and the phase of `z` is fixed by the
real equation `Im (p z) = 0`, the real determinant of the resulting system has the sign of `-c`.

In the wall-crossing of a twist `z` is the part of a meeting that is normal to the abelian
representations, `τ` is the time of the twist, and `c` is the slope of the frozen time.

## Main result

* `ComparisonTheorems.Walker.exists_det_eq_neg_mul`
-/

open Complex

namespace ComparisonTheorems.Walker

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- The determinant of an endomorphism of `X × ℝ` that is block triangular, with `0 × ℝ` not
preserved. -/
theorem det_eq_mul_of_upper {M : X →ₗ[ℝ] X} {T : X × ℝ →ₗ[ℝ] X × ℝ} {b : X} {d : ℝ}
    (hT : ∀ x t, T (x, t) = (M x + t • b, d * t)) : T.det = M.det * d := by
  classical
  let v := Module.Free.chooseBasis ℝ X
  let u := Module.Basis.singleton Unit ℝ
  have h : LinearMap.toMatrix (v.prod u) (v.prod u) T =
      Matrix.fromBlocks (LinearMap.toMatrix v v M) (Matrix.of fun i _ => v.repr b i) 0
        (Matrix.of fun _ _ => d) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, hT, u]
  rw [← LinearMap.det_toMatrix (v.prod u), h, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, Matrix.det_unique]
  rfl

/-- The determinant of an endomorphism of `X × ℝ` that is block triangular, with `X × 0` not
preserved. -/
theorem det_eq_mul_of_lower {M : X →ₗ[ℝ] X} {T : X × ℝ →ₗ[ℝ] X × ℝ} {l : X →ₗ[ℝ] ℝ} {d : ℝ}
    (hT : ∀ x t, T (x, t) = (M x, l x + d * t)) : T.det = M.det * d := by
  classical
  let v := Module.Free.chooseBasis ℝ X
  let u := Module.Basis.singleton Unit ℝ
  have h : LinearMap.toMatrix (v.prod u) (v.prod u) T =
      Matrix.fromBlocks (LinearMap.toMatrix v v M) 0 (Matrix.of fun _ j => l (v j))
        (Matrix.of fun _ _ => d) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, hT, u]
  rw [← LinearMap.det_toMatrix (v.prod u), h, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, Matrix.det_unique]
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Module ℝ V]
  [IsScalarTower ℝ ℂ V]

/-- The real coordinates `((z, Im τ), Re τ)` of a point `(z, τ)` of `V × ℂ`. -/
def phaseCoordinates : ((V × ℝ) × ℝ) ≃ₗ[ℝ] V × ℂ where
  toFun x := (x.1.1, x.2 + x.1.2 * I)
  invFun y := ((y.1, y.2.im), y.2.re)
  map_add' x y := by
    refine Prod.ext rfl ?_
    simp only [Prod.fst_add, Prod.snd_add, ofReal_add]
    ring
  map_smul' r x := by
    refine Prod.ext rfl ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_mul, RingHom.id_apply, real_smul]
    ring
  left_inv x := by simp
  right_inv y := by simp [re_add_im]

/-- **The determinant at a wall**: if the complex system `A (z, τ) = 0`, `p z = 0` has only the
trivial solution and `A (w, 0) = 0`, `p w = 1`, the determinant of the real system in which `τ` is
`c * Re (p z) + i k` and only the imaginary part of `p z` is prescribed is `-c` times a positive
number that does not depend on `c`. -/
theorem exists_det_eq_neg_mul {A : V × ℂ →ₗ[ℂ] V} {p : V →ₗ[ℂ] ℂ} {w : V} (hw : A (w, 0) = 0)
    (hp : p w = 1) (hinj : ∀ z τ, A (z, τ) = 0 → p z = 0 → z = 0 ∧ τ = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ (c : ℝ) (M : V × ℝ →ₗ[ℝ] V × ℝ),
      (∀ z k, M (z, k) = (A (z, c * (p z).re + k * I), (p z).im)) → M.det = -c * r := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  let L : V × ℂ →ₗ[ℂ] V × ℂ := A.prod (p ∘ₗ LinearMap.fst ℂ V ℂ)
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun x hx =>
    Prod.ext_iff.2 (hinj x.1 x.2 (congrArg Prod.fst hx) (congrArg Prod.snd hx))
  let E : (V × ℂ) ≃ₗ[ℂ] V × ℂ := LinearEquiv.ofInjectiveEndo L hL
  have hE : ∀ x, E x = L x := fun x => rfl
  have hE0 : E.symm (0, 1) = (w, 0) := by
    rw [LinearEquiv.symm_apply_eq, hE]
    exact (Prod.ext hw hp).symm
  refine ⟨normSq L.det, normSq_pos.2 (LinearEquiv.isUnit_det' E).ne_zero, fun c M hM => ?_⟩
  let φ := phaseCoordinates (V := V)
  -- the complex system in real coordinates
  let T : (V × ℝ) × ℝ →ₗ[ℝ] (V × ℝ) × ℝ :=
    φ.symm.toLinearMap ∘ₗ L.restrictScalars ℝ ∘ₗ φ.symm.symm.toLinearMap
  have hT : T.det = normSq L.det := by
    rw [LinearMap.det_conj, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  -- the substitution of the frozen time
  let l : V × ℝ →ₗ[ℝ] ℝ := c • (reLm ∘ₗ p.restrictScalars ℝ ∘ₗ LinearMap.fst ℝ V ℝ)
  let U : (V × ℝ) × ℝ →ₗ[ℝ] (V × ℝ) × ℝ :=
    (LinearMap.fst ℝ (V × ℝ) ℝ).prod (l ∘ₗ LinearMap.fst ℝ (V × ℝ) ℝ + LinearMap.snd ℝ (V × ℝ) ℝ)
  have hU : U.det = 1 := by
    rw [det_eq_mul_of_lower (M := LinearMap.id) (l := l) (d := 1) fun x t => by simp [U]]
    simp
  -- the equation that defines the frozen time
  let m : V × ℝ →ₗ[ℝ] ℝ := reLm ∘ₗ (LinearMap.snd ℂ V ℂ).restrictScalars ℝ ∘ₗ
    E.symm.toLinearMap.restrictScalars ℝ ∘ₗ φ.toLinearMap ∘ₗ LinearMap.inl ℝ (V × ℝ) ℝ
  let N : (V × ℝ) × ℝ →ₗ[ℝ] (V × ℝ) × ℝ :=
    (LinearMap.fst ℝ (V × ℝ) ℝ).prod
      (-m ∘ₗ LinearMap.fst ℝ (V × ℝ) ℝ + c • LinearMap.snd ℝ (V × ℝ) ℝ)
  have hN : N.det = c := by
    rw [det_eq_mul_of_lower (M := LinearMap.id) (l := -m) (d := c) fun x t => by simp [N]]
    simp
  have key : ∀ x t, (N ∘ₗ T ∘ₗ U) (x, t) = (M x + t • (A (0, 1), 0), -1 * t) := by
    rintro ⟨z, k⟩ t
    set τ : ℂ := ((c * (p z).re + t : ℝ) : ℂ) + k * I with hτ
    have h1 : T (U ((z, k), t)) = ((A (z, τ), (p z).im), (p z).re) := rfl
    have h2 : m (A (z, τ), (p z).im) = c * (p z).re + t := by
      have h3 : φ ((A (z, τ), (p z).im), 0) = E (z, τ) - ((p z).re : ℂ) • (0, 1) := by
        refine Prod.ext ?_ ?_
        · simp [φ, phaseCoordinates, hE, L]
        · simp only [φ, phaseCoordinates, hE, L]
          simp [Complex.ext_iff]
      have h4 : m (A (z, τ), (p z).im) = (E.symm (φ ((A (z, τ), (p z).im), 0))).2.re := rfl
      rw [h4, h3, map_sub, map_smul, E.symm_apply_apply, hE0]
      simp [hτ]
    have h5 : N ((A (z, τ), (p z).im), (p z).re) =
        ((A (z, τ), (p z).im), -m (A (z, τ), (p z).im) + c * (p z).re) := rfl
    have h6 : (z, τ) = (z, (c * (p z).re + k * I : ℂ)) + (t : ℂ) • (0, 1) := by
      refine Prod.ext (by simp) ?_
      simp [hτ]
      ring
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h5, h2, h6, map_add, map_smul, hM]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact congrArg (A (z, c * (p z).re + k * I) + ·) (algebraMap_smul ℂ t (A (0, 1)))
    · simp
    · simp
  have h := det_eq_mul_of_upper key
  rw [LinearMap.det_comp, LinearMap.det_comp, hN, hT, hU] at h
  linarith

end ComparisonTheorems.Walker
