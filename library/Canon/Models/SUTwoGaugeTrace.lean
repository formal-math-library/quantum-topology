import Canon.Topology.Knot.Polynomial.Jones
import Mathlib.LinearAlgebra.CrossProduct

open Matrix

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace SUTwoGaugeTrace

/-- `ℝ³`, the carrier of the real Lie algebra `su(2)`, with the cross product as bracket.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
def SU2Lie : Type := Fin 3 → ℝ

/-- The additive group of `ℝ³`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
instance : AddCommGroup SU2Lie := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))

/-- The real vector space `ℝ³`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
instance : Module ℝ SU2Lie := inferInstanceAs (Module ℝ (Fin 3 → ℝ))

/-- The cross product as Lie bracket.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
instance : LieRing SU2Lie := Cross.lieRing

/-- The cross product is real-bilinear, so `(ℝ³, ×)` is a real Lie algebra.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
instance : LieAlgebra ℝ SU2Lie :=
  { (inferInstance : Module ℝ SU2Lie) with
    lie_smul := fun t x y ↦ (crossProduct (R := ℝ) x).map_smul t y }

/-- The bracket of `SU2Lie` is the cross product.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem lie_eq (x y : SU2Lie) : ⁅x, y⁆ = (crossProduct (x : Fin 3 → ℝ) y : Fin 3 → ℝ) := rfl

/-- The matrix `-(i/2) Σ_a u_a σ_a = [[-i u₂/2, -(u₁ + i u₀)/2], [(u₁ - i u₀)/2, i u₂/2]]` of
`u ∈ ℝ³`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
def mat (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨0, -u 2 / 2⟩, ⟨-u 1 / 2, -u 0 / 2⟩; ⟨u 1 / 2, -u 0 / 2⟩, ⟨0, u 2 / 2⟩]

/-- `mat` is additive.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem mat_add (u v : Fin 3 → ℝ) : mat (u + v) = mat u + mat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat] <;> ring

/-- `mat` is real-homogeneous.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem mat_smul (r : ℝ) (u : Fin 3 → ℝ) : mat (r • u) = (r : ℂ) • mat u := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat] <;> ring

/-- `mat (u × v) = mat u mat v - mat v mat u`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem mat_cross (u v : Fin 3 → ℝ) :
    mat (crossProduct u v) = mat u * mat v - mat v * mat u := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [mat, cross_apply] <;> ring

/-- The matrices `mat u` are skew-Hermitian.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem conjTranspose_mat (u : Fin 3 → ℝ) : (mat u)ᴴ = -mat u := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat] <;> ring

/-- The matrices `mat u` are traceless.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem trace_mat (u : Fin 3 → ℝ) : (mat u).trace = 0 := by
  apply Complex.ext <;> simp [Matrix.trace_fin_two, mat]
  ring

/-- `Re tr(mat u mat v) = -(u·v)/2`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem trace_mat_mul (u v : Fin 3 → ℝ) : (mat u * mat v).trace.re = -(u ⬝ᵥ v) / 2 := by
  simp [Matrix.trace_fin_two, mat, dotProduct, Fin.sum_univ_three]
  ring

/-- Every traceless skew-Hermitian `2 × 2` matrix is `mat u` for some `u`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem exists_mat_eq (A : Matrix (Fin 2) (Fin 2) ℂ) (hH : Aᴴ = -A) (hT : A.trace = 0) :
    ∃ u, mat u = A := by
  have h00 := congrArg Complex.re (congrFun (congrFun hH 0) 0)
  have h10r := congrArg Complex.re (congrFun (congrFun hH 1) 0)
  have h10i := congrArg Complex.im (congrFun (congrFun hH 1) 0)
  have hTr := congrArg Complex.re hT
  have hTi := congrArg Complex.im hT
  simp [Matrix.trace_fin_two] at h00 h10r h10i hTr hTi
  refine ⟨![-2 * (A 0 1).im, -2 * (A 0 1).re, -2 * (A 0 0).im], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat] <;> linarith

/-- The operator `-(i/2) u·σ` on `ℂ²`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
def clm (u : Fin 3 → ℝ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (mat u))

/-- The matrix of `clm u` is `mat u`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem toMatrix'_clm (u : Fin 3 → ℝ) :
    LinearMap.toMatrix' (clm u : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) = mat u := by
  rw [clm, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin']

/-- The matrix of a product of operators on `ℂ²` is the product of the matrices.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem toMatrix'_mul (X Y : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :
    LinearMap.toMatrix' ((X * Y : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) =
      LinearMap.toMatrix' (X : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) *
        LinearMap.toMatrix' (Y : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) := by
  rw [ContinuousLinearMap.mul_def]
  exact LinearMap.toMatrix'_comp _ _

/-- The matrix of a real multiple.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem toMatrix'_real_smul (r : ℝ) (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :
    LinearMap.toMatrix' (r • f) = (r : ℂ) • LinearMap.toMatrix' f := by
  ext i j
  simp [LinearMap.toMatrix'_apply, Complex.real_smul]

/-- The defining representation of `su(2) = (ℝ³, ×)` on `ℂ²`: `e_a ↦ -(i/2) σ_a`, a morphism of
real Lie algebras into the commutator Lie algebra of `End_ℂ(ℂ²)`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
def rep : SU2Lie →ₗ⁅ℝ⁆ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) where
  toFun u := clm u
  map_add' u v := ContinuousLinearMap.coe_injective (LinearMap.toMatrix'.injective (by
    rw [ContinuousLinearMap.toLinearMap_add, map_add]
    erw [toMatrix'_clm, toMatrix'_clm, toMatrix'_clm]
    exact mat_add u v))
  map_smul' r u := ContinuousLinearMap.coe_injective (LinearMap.toMatrix'.injective (by
    rw [ContinuousLinearMap.toLinearMap_smul, toMatrix'_real_smul]
    erw [toMatrix'_clm, toMatrix'_clm]
    exact mat_smul r u))
  map_lie' {u v} := ContinuousLinearMap.coe_injective (LinearMap.toMatrix'.injective (by
    rw [Ring.lie_def, ContinuousLinearMap.toLinearMap_sub, map_sub, toMatrix'_mul,
      toMatrix'_mul]
    erw [toMatrix'_clm, toMatrix'_clm, toMatrix'_clm]
    exact mat_cross u v))

/-- The matrix of `rep u` is `mat u`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem toMatrix'_rep (u : SU2Lie) :
    LinearMap.toMatrix' (rep u : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) = mat u :=
  toMatrix'_clm u

/-- `Tr(u, v) = Re tr(ρ u ρ v) = -(u·v)/2`, as a real bilinear form on `ℝ³`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
def form : LinearMap.BilinForm ℝ SU2Lie :=
  LinearMap.mk₂ ℝ (fun u v : SU2Lie ↦ -((u : Fin 3 → ℝ) ⬝ᵥ v) / 2)
    (fun u₁ u₂ v ↦ by
      have h := add_dotProduct (u₁ : Fin 3 → ℝ) u₂ v
      erw [h]; ring)
    (fun r u v ↦ by
      have h := smul_dotProduct r (u : Fin 3 → ℝ) v
      erw [h, smul_eq_mul, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by
      have h := dotProduct_add (u : Fin 3 → ℝ) v₁ v₂
      erw [h]; ring)
    (fun r u v ↦ by
      have h := dotProduct_smul r (u : Fin 3 → ℝ) v
      erw [h, smul_eq_mul, smul_eq_mul]; ring)

/-- `u ↦ mat u` as a morphism of real Lie algebras into `gl(2, ℂ)`. -/
def repMat : SU2Lie →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ where
  toFun u := mat u
  map_add' u v := mat_add u v
  map_smul' r u := (mat_smul r u).trans (by ext; simp [Complex.real_smul])
  map_lie' {u v} := mat_cross u v

/-- The generators `√2 e_a` of `su(2) = (ℝ³, ×)`, that is `-(i/√2) σ_a`. -/
def generators : Module.Basis (Fin 3) ℝ SU2Lie :=
  (Pi.basisFun ℝ (Fin 3)).map
    (LinearEquiv.smulOfNeZero ℝ (Fin 3 → ℝ) (Real.sqrt 2) (by positivity))

/-- The `a`-th generator is `√2 e_a`. -/
theorem generators_apply (a : Fin 3) :
    (generators a : Fin 3 → ℝ) = Real.sqrt 2 • Pi.single a 1 := by
  show Real.sqrt 2 • Pi.basisFun ℝ (Fin 3) a = _
  rw [Pi.basisFun_apply]
  rfl

/-- The matrix of the `a`-th generator is `√2 mat e_a`. -/
theorem repMat_generators (a : Fin 3) :
    repMat (generators a) = (Real.sqrt 2 : ℂ) • mat (Pi.single a 1) :=
  (congrArg mat (generators_apply a)).trans (mat_smul _ _)

/-- The trace `Tr` of the defining representation of `su(2) = (ℝ³, ×)`, with the generators
`√2 e_a = -(i/√2) σ_a`, orthonormal up to sign: `Tr(T_a T_b) = -δ_ab`.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
def gaugeTrace : ChernSimons.GaugeTrace SU2Lie (Fin 3) where
  form := form
  basis := generators
  exists_realisation := by
    refine ⟨2, repMat, ?_, fun x y ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      replace hg : ∑ i, g i • (Real.sqrt 2 : ℂ) • mat (Pi.single i 1) = 0 :=
        (Finset.sum_congr rfl fun i _ ↦ congrArg (g i • ·) (repMat_generators i).symm).trans hg
      have h00 := congrFun (congrFun hg 0) 0
      have h01 := congrFun (congrFun hg 0) 1
      have h10 := congrFun (congrFun hg 1) 0
      simp [Fin.sum_univ_three, mat, Complex.ext_iff, Pi.single_apply] at h00 h01 h10
      have hs : Real.sqrt 2 ≠ 0 := by positivity
      intro i
      fin_cases i <;> simp [Complex.ext_iff, h00] <;> constructor <;>
        exact mul_right_cancel₀ hs (by linarith [h00.1, h00.2, h01.1, h01.2, h10.1, h10.2])
    · refine Complex.ext ?_ ?_
      · exact (trace_mat_mul x y).symm
      · show (0 : ℝ) = (mat x * mat y).trace.im
        simp [Matrix.trace_fin_two, mat]
        ring
  isOrthonormal := by
    have h : ∀ a b, form (generators a) (generators b) = if a = b then -1 else 0 := by
      intro a b
      have key : -((Real.sqrt 2 • Pi.single a (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ
          (Real.sqrt 2 • Pi.single b 1 : Fin 3 → ℝ)) / 2 = if a = b then -1 else 0 := by
        rw [smul_dotProduct, dotProduct_smul, single_dotProduct, one_mul, smul_smul,
          Real.mul_self_sqrt (by norm_num), Pi.single_apply]
        split_ifs <;> simp
      exact (congrArg₂ (fun u v : Fin 3 → ℝ ↦ -(u ⬝ᵥ v) / 2) (generators_apply a)
        (generators_apply b)).trans key
    exact ⟨fun a ↦ Or.inr ((h a a).trans (if_pos rfl)), fun a b hab ↦ (h a b).trans (if_neg hab)⟩

/-- `(gaugeTrace, rep)` is a model of `IsSU2Fundamental`: `rep` is injective with image the traceless
skew-Hermitian matrices, and `gaugeTrace` is its trace form.
Catalogue: none; auxiliary to qt-con-wilson-line-expectation-value-in-chern-simons-theory. -/
theorem isSU2Fundamental : ChernSimons.IsSU2Fundamental gaugeTrace rep where
  injective u v h := by
    have h' : mat u = mat v := by rw [← toMatrix'_rep, ← toMatrix'_rep, h]
    have h1 := congrArg Complex.re (congrFun (congrFun h' 0) 1)
    have h0 := congrArg Complex.im (congrFun (congrFun h' 0) 1)
    have h2 := congrArg Complex.im (congrFun (congrFun h' 0) 0)
    simp [mat] at h1 h0 h2
    funext i
    fin_cases i <;> simp <;> linarith
  range_iff X := by
    refine ⟨?_, fun ⟨hH, hT⟩ ↦ ?_⟩
    · rintro ⟨u, rfl⟩
      rw [toMatrix'_rep]
      exact ⟨conjTranspose_mat u, trace_mat u⟩
    · obtain ⟨u, hu⟩ := exists_mat_eq _ hH hT
      refine ⟨show SU2Lie from u, ContinuousLinearMap.coe_injective
        (LinearMap.toMatrix'.injective ?_)⟩
      erw [toMatrix'_rep]
      exact hu
  form_eq x y := by
    rw [toMatrix'_mul, toMatrix'_rep, toMatrix'_rep]
    exact (trace_mat_mul x y).symm

end SUTwoGaugeTrace
