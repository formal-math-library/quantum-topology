/-
First-order operators with constant coefficients on Euclidean spaces.
-/
import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Canon.Lemmas.Manifold.DifferentialOperator.Trivial
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# First-order operators with constant coefficients

On the smooth functions on a Euclidean space `E` with values in `F`, the sections of a trivial
bundle, constant coefficients `c i` from `F` to `F'` define an operator `∑ c i ∂_i`.

## Main results

* `constOperator b c`: this operator, for the directions of an orthonormal basis `b`, and
  `isPrincipalSymbol_constOperator_iff`: its principal symbol.
* `quaternionOperator r`: the operator `r (i ∂_1 + j ∂_2 + k ∂_3)` on functions with values in the
  quaternions, and `symbol_quaternionOperator`: its principal symbol.
-/

noncomputable section

namespace Published3.Riemannian.ConstantOperator

open Bundle Manifold
open scoped ContDiff

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The smooth functions on `E` with values in `F`, as sections of the trivial bundle. -/
abbrev Fun (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : Type _ :=
  contMDiffSections 𝓘(ℝ, E) ℝ F (Bundle.Trivial E F)

theorem contDiff_fun (s : Fun E F) : ContDiff ℝ ∞ (s.1 : E → F) :=
  contMDiff_iff_contDiff.1 (mem_contMDiffSections_trivial_iff.1 s.2)

/-- The metric of a Euclidean space. -/
def flat (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
  { riemannianMetricVectorSpace E with
    contMDiff := (riemannianMetricVectorSpace E).contMDiff.of_le le_top }

/-- The operator `∑ c i ∂_i` with constant coefficients, for the directions of a basis. -/
def constOperator (b : OrthonormalBasis ι ℝ E) (c : ι → F →L[ℝ] F') : Fun E F →ₗ[ℝ] Fun E F' where
  toFun s := ⟨fun x => ∑ i, c i (fderiv ℝ (s.1 : E → F) x (b i)),
    mem_contMDiffSections_trivial_iff.2 (ContDiff.contMDiff (.sum fun i _ => (c i).contDiff.comp
      (((contDiff_fun s).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)))⟩
  map_add' s t := Subtype.ext (funext fun x => by
    change ∑ i, c i (fderiv ℝ ((s.1 : E → F) + (t.1 : E → F)) x (b i)) = _
    rw [fderiv_add ((contDiff_fun s).differentiable (by simp) x)
      ((contDiff_fun t).differentiable (by simp) x)]
    simp [Finset.sum_add_distrib])
  map_smul' r s := Subtype.ext (funext fun x => by
    change ∑ i, c i (fderiv ℝ (r • (s.1 : E → F)) x (b i)) = _
    rw [fderiv_const_smul ((contDiff_fun s).differentiable (by simp) x)]
    simp [Finset.smul_sum])

theorem constOperator_smulFun (b : OrthonormalBasis ι ℝ E) (c : ι → F →L[ℝ] F')
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯) (s : Fun E F) (x : E) :
    (constOperator b c (contMDiffSections.smulFun f s)).1 x =
      ∑ i, fderiv ℝ (f : E → ℝ) x (b i) • c i (s.1 x) + f x • (constOperator b c s).1 x := by
  have hf := (contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp) x
  have hs := (contDiff_fun s).differentiable (by simp) x
  change ∑ i, c i (fderiv ℝ (fun y => f y • (s.1 : E → F) y) x (b i)) =
    _ + f x • ∑ i, c i (fderiv ℝ (s.1 : E → F) x (b i))
  rw [fderiv_fun_smul hf hs, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [add_comm]

theorem isDifferentialOperator_constOperator (b : OrthonormalBasis ι ℝ E) (c : ι → F →L[ℝ] F') :
    IsDifferentialOperator 1 (constOperator b c) := by
  intro f g
  refine LinearMap.ext fun s => Subtype.ext (funext fun x => ?_)
  have key (t : Fun E F) : (commutatorFun (constOperator b c) f t).1 x =
      ∑ i, fderiv ℝ (f : E → ℝ) x (b i) • c i (t.1 x) := by
    change (constOperator b c (contMDiffSections.smulFun f t)).1 x - f x • _ = _
    rw [constOperator_smulFun, add_sub_cancel_right]
  change (commutatorFun (constOperator b c) f (contMDiffSections.smulFun g s)).1 x -
    g x • (commutatorFun (constOperator b c) f s).1 x = 0
  rw [key, key, Finset.smul_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by simp [smul_comm (g x)]

theorem mvfderiv_eq (f : E → ℝ) (x : E) :
    (mvfderiv 𝓘(ℝ, E) f x : E →L[ℝ] ℝ) = fderiv ℝ f x := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
  rfl

/-- The affine function that vanishes at `x` and has the differential `ξ`. -/
def affine (ξ : E →L[ℝ] ℝ) (x : E) : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun y => ξ (y - x), (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff⟩

theorem fderiv_affine (ξ : E →L[ℝ] ℝ) (x : E) : fderiv ℝ (affine ξ x : E → ℝ) x = ξ := by
  change fderiv ℝ (fun y => ξ (y - x)) x = ξ
  simp only [map_sub]
  rw [fderiv_sub_const, ξ.fderiv]

/-- The principal symbol of `∑ c i ∂_i` at the cotangent vector `ξ` is `∑ ξ i c i`, and there is no
other. -/
theorem isPrincipalSymbol_constOperator_iff (b : OrthonormalBasis ι ℝ E) (c : ι → F →L[ℝ] F')
    (σ : ∀ x : E, (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →
      (Bundle.Trivial E F x →ₗ[ℝ] Bundle.Trivial E F' x)) :
    IsPrincipalSymbol 1 (constOperator b c) σ ↔
      ∀ (x : E) (ξ : E →L[ℝ] ℝ) (s : F), σ x ξ s = ∑ i, ξ (b i) • c i s := by
  constructor
  · intro h x ξ s
    have h1 := h x (affine ξ x) (by simp [affine])
      ⟨fun _ => s, mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩
    have h2 : mvfderiv 𝓘(ℝ, E) (affine ξ x) x = ξ := (mvfderiv_eq _ x).trans (fderiv_affine ξ x)
    rw [pow_one, constOperator_smulFun, fderiv_affine, h2] at h1
    simpa [affine] using h1.symm
  · intro h x f hf s
    rw [pow_one, constOperator_smulFun, hf, zero_smul, add_zero]
    rw [Nat.factorial_one, Nat.cast_one, one_smul]
    exact ((congrArg (fun ξ => σ x ξ (s.1 x)) (mvfderiv_eq (f : E → ℝ) x)).trans (h x _ _)).symm

/-- An operator with constant coefficients has a principal symbol. -/
theorem exists_isPrincipalSymbol (b : OrthonormalBasis ι ℝ E) (c : ι → F →L[ℝ] F') :
    ∃ σ, IsPrincipalSymbol 1 (constOperator b c) σ :=
  ⟨fun _ ξ => ∑ i, (ξ : E →L[ℝ] ℝ) (b i) • (c i : F →ₗ[ℝ] F'),
    (isPrincipalSymbol_constOperator_iff b c _).2 fun _ _ _ => LinearMap.sum_apply _ _ _⟩

/-- The imaginary quaternion with the coordinates `v`. -/
def imag (v : Fin 3 → ℝ) : Quaternion ℝ := ⟨0, v 0, v 1, v 2⟩

theorem imag_mul (v w : Fin 3 → ℝ) :
    imag v * imag w + imag w * imag v = ((-2 * (v ⬝ᵥ w) : ℝ) : Quaternion ℝ) := by
  have h (v : Fin 3 → ℝ) : (imag v).re = 0 ∧ (imag v).imI = v 0 ∧ (imag v).imJ = v 1 ∧
      (imag v).imK = v 2 := ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [h, dotProduct, Fin.sum_univ_three] <;> ring

/-- The multiplication by an imaginary quaternion is skew. -/
theorem inner_imag_mul (v : Fin 3 → ℝ) (s t : Quaternion ℝ) :
    inner ℝ (imag v * s) t = -inner ℝ s (imag v * t) := by
  have h : (imag v).re = 0 ∧ (imag v).imI = v 0 ∧ (imag v).imJ = v 1 ∧ (imag v).imK = v 2 :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, h]
  ring

/-- The operator `r (i ∂_1 + j ∂_2 + k ∂_3)` on functions on three-space with values in the
quaternions. -/
def quaternionOperator (r : ℝ) : Fun (EuclideanSpace ℝ (Fin 3)) (Quaternion ℝ) →ₗ[ℝ]
    Fun (EuclideanSpace ℝ (Fin 3)) (Quaternion ℝ) :=
  constOperator (EuclideanSpace.basisFun (Fin 3) ℝ) fun m =>
    r • ContinuousLinearMap.mul ℝ _ (imag (Pi.single m 1))

/-- The principal symbol of `r (i ∂_1 + j ∂_2 + k ∂_3)` at the cotangent vector of the vector `v` is
the multiplication by `r v`, where `v` stands for an imaginary quaternion. -/
theorem symbol_quaternionOperator {r : ℝ} {σ : ∀ x : EuclideanSpace ℝ (Fin 3),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ) →
        (Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Quaternion ℝ) x →ₗ[ℝ]
          Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) (Quaternion ℝ) x)}
    (h : IsPrincipalSymbol 1 (quaternionOperator r) σ) (x v : EuclideanSpace ℝ (Fin 3))
    (s : Quaternion ℝ) : σ x ((flat _).inner x v) s = r • (imag v * s) := by
  refine ((isPrincipalSymbol_constOperator_iff _ _ σ).1 h x _ s).trans ?_
  have h1 (i : Fin 3) : (flat _).inner x v (EuclideanSpace.basisFun (Fin 3) ℝ i) = v i := by
    change inner ℝ v (EuclideanSpace.basisFun (Fin 3) ℝ i) = v i
    simp [EuclideanSpace.inner_single_right]
  have h2 (w : Fin 3 → ℝ) : (imag w).re = 0 ∧ (imag w).imI = w 0 ∧ (imag w).imJ = w 1 ∧
      (imag w).imK = w 2 := ⟨rfl, rfl, rfl, rfl⟩
  have h3 : imag v = ∑ i, v i • imag (Pi.single i 1) := by
    rw [Fin.sum_univ_three]
    ext <;> simp [h2]
  rw [h3, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => (congrArg (· • _) (h1 i)).trans ?_
  change v i • r • (imag (Pi.single i 1) * s) = _
  rw [smul_comm, smul_mul_assoc]

end Published3.Riemannian.ConstantOperator

end
