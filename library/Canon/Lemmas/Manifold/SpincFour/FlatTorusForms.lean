/-
Constant forms and orthonormal bases on the flat four-torus.
-/
import Canon.Lemmas.Manifold.HodgeStarFour
import Canon.Lemmas.Manifold.SpincFour.FlatTorus
import Canon.Lemmas.Manifold.SpincFour.FlatTorusGauge
import Canon.Lemmas.Riemannian.FrameContraction
import Canon.Manifold.SelfDual

/-!
# Two-forms on the flat four-torus

The double sum `∑ β(e k, e l) (-γ(e k)ᴴ γ(e l))` of a two-form over an orthonormal basis does not
depend on the basis, and for the product spin-c structure of the flat torus it sees the self-dual
part alone.  The form `e 0 ∧ e 1 + e 2 ∧ e 3` is self-dual.

## Main definitions

* `Manifold.SpincStructureFour.stdBasis`: the coordinate basis of four-space.
* `Manifold.SpincStructureFour.coordPair a b`: the constant form `e a ∧ e b`.
* `Manifold.SpincStructureFour.selfDualForm`: `e 0 ∧ e 1 + e 2 ∧ e 3` on the torus.
-/

open Bundle Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

section Sum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι κ : Type*} [Fintype ι]
  [Fintype κ]

/-- The double sum by which a two-form acts through a linear family of matrices does not depend
on the orthonormal basis. -/
theorem sum_cliffordProduct_eq (γ : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (β : V [⋀^Fin 2]→L[ℝ] ℝ)
    (e : OrthonormalBasis ι ℝ V) (f : OrthonormalBasis κ ℝ V) :
    ∑ k, ∑ l, (β ![e k, e l] : ℂ) • -((γ (e k))ᴴ * γ (e l)) =
      ∑ k, ∑ l, (β ![f k, f l] : ℂ) • -((γ (f k))ᴴ * γ (f l)) := by
  have hl : ∀ v w w', β ![v, w + w'] = β ![v, w] + β ![v, w'] := fun v w w' =>
    (β.curryLeft v).toMultilinearMap.cons_add ![] w w'
  have hs : ∀ (c : ℝ) v w, β ![v, c • w] = c * β ![v, w] := fun c v w =>
    (β.curryLeft v).toMultilinearMap.cons_smul ![] c w
  have hl' : ∀ v v' w, β ![v + v', w] = β ![v, w] + β ![v', w] := fun v v' w =>
    β.toMultilinearMap.cons_add ![w] v v'
  have hs' : ∀ (c : ℝ) v w, β ![c • v, w] = c * β ![v, w] := fun c v w =>
    β.toMultilinearMap.cons_smul ![w] c v
  let inner₂ : V → V →
      V →ₗ[ℝ] V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    fun v v' => LinearMap.mk₂ ℝ (fun w w' => (β ![v, w] : ℂ) • -((γ v')ᴴ * γ w'))
      (fun w w₂ w' => by rw [hl, Complex.ofReal_add, add_smul])
      (fun c w w' => by rw [hs, Complex.ofReal_mul, mul_smul, Complex.coe_smul])
      (fun w w' w₂ => by rw [map_add, mul_add, neg_add, smul_add])
      (fun c w w' => by rw [map_smul, mul_smul_comm, ← smul_neg, smul_comm])
  let outer : V →ₗ[ℝ] V →ₗ[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.mk₂ ℝ (fun v v' => ∑ l, inner₂ v v' (e l) (e l))
      (fun v v₂ v' => by
        simp only [inner₂, LinearMap.mk₂_apply, hl', Complex.ofReal_add, add_smul,
          Finset.sum_add_distrib])
      (fun c v v' => by
        simp only [inner₂, LinearMap.mk₂_apply, hs', mul_smul,
          Complex.coe_smul, Finset.smul_sum])
      (fun v v' v₂ => by
        simp only [inner₂, LinearMap.mk₂_apply, map_add, conjTranspose_add, add_mul, neg_add,
          smul_add, Finset.sum_add_distrib])
      (fun c v v' => by
        simp only [inner₂, LinearMap.mk₂_apply, map_smul, conjTranspose_smul, star_trivial,
          smul_mul, ← smul_neg, Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _)
  calc ∑ k, ∑ l, (β ![e k, e l] : ℂ) • -((γ (e k))ᴴ * γ (e l)) = ∑ k, outer (e k) (e k) := rfl
    _ = ∑ k, outer (f k) (f k) := InnerProductSpace.sum_apply₂_orthonormalBasis_eq outer e f
    _ = ∑ k, ∑ l, inner₂ (f k) (f k) (f l) (f l) := Finset.sum_congr rfl fun k _ =>
      InnerProductSpace.sum_apply₂_orthonormalBasis_eq (inner₂ (f k) (f k)) e f
    _ = _ := rfl

end Sum

/-- The standard basis of a tangent space of the torus. -/
def stdBasis : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- The standard basis is made of the coordinate vectors. -/
theorem stdBasis_apply (k : Fin 4) : stdBasis k = EuclideanSpace.single k (1 : ℝ) := by
  simp [stdBasis]

/-- The standard basis is orthonormal for the flat metric. -/
theorem metric_stdBasis (q : FlatTorus 4) (k l : Fin 4) :
    (FlatTorus.metric 4).inner q (stdBasis k) (stdBasis l) = if k = l then 1 else 0 := by
  rw [FlatTorus.metric_inner]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite k l

/-- The double sum of a two-form on the torus sees `β₀₁ + β₂₃`, `β₀₂ + β₃₁` and `β₀₃ + β₁₂`
alone, whatever the orthonormal basis. -/
theorem sum_flatTorus_cliffordProduct (β : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin 4))) :
    (1 / 2 : ℂ) • ∑ k, ∑ l, (β ![e k, e l] : ℂ) • -((flatMatrix (e k))ᴴ * flatMatrix (e l)) =
      !![-((β ![stdBasis 0, stdBasis 1] + β ![stdBasis 2, stdBasis 3] : ℝ) : ℂ) * I,
        -((β ![stdBasis 0, stdBasis 2] + β ![stdBasis 3, stdBasis 1] : ℝ) : ℂ) +
          ((β ![stdBasis 0, stdBasis 3] + β ![stdBasis 1, stdBasis 2] : ℝ) : ℂ) * I;
        ((β ![stdBasis 0, stdBasis 2] + β ![stdBasis 3, stdBasis 1] : ℝ) : ℂ) +
          ((β ![stdBasis 0, stdBasis 3] + β ![stdBasis 1, stdBasis 2] : ℝ) : ℂ) * I,
        ((β ![stdBasis 0, stdBasis 1] + β ![stdBasis 2, stdBasis 3] : ℝ) : ℂ) * I] := by
  have hd : ∀ v, β ![v, v] = 0 := fun v =>
    β.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl Fin.zero_ne_one
  have h01 := β.apply_pair_swap (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have h02 := β.apply_pair_swap (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
  have h03 := β.apply_pair_swap (EuclideanSpace.single 0 1) (EuclideanSpace.single 3 1)
  have h12 := β.apply_pair_swap (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  have h31 := β.apply_pair_swap (EuclideanSpace.single 3 1) (EuclideanSpace.single 1 1)
  have h23 := β.apply_pair_swap (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1)
  rw [sum_cliffordProduct_eq flatMatrix β e (EuclideanSpace.basisFun (Fin 4) ℝ)]
  ext a c
  change ((1 / 2 : ℂ) • ∑ k : Fin 4, ∑ l : Fin 4, (β ![stdBasis k, stdBasis l] : ℂ) •
    -((flatMatrix (stdBasis k))ᴴ * flatMatrix (stdBasis l))) a c = _
  fin_cases a <;> fin_cases c <;>
    simp [Fin.sum_univ_four, hd, h01, h02, h03, h12, h31, h23, stdBasis_apply, flatMatrix_apply,
      Matrix.mul_apply, Complex.ext_iff] <;>
    first | (constructor <;> ring) | ring

/-- The same sum over Mathlib's standard orthonormal basis of the tangent space of the flat
metric. -/
theorem sum_flatTorus_stdOrthonormalBasis (q : FlatTorus 4)
    (β : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) :
    letI : RiemannianBundle (fun x : FlatTorus 4 => TangentSpace (𝓡 4) x) :=
      ⟨(FlatTorus.metric 4).toRiemannianMetric⟩
    haveI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
    let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) q)
    (1 / 2 : ℂ) • ∑ k, ∑ l, ((show TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ from β) ![e k, e l] : ℂ) •
        -((flatTorus.clifford () q (e k))ᴴ * flatTorus.clifford () q (e l)) =
      !![-((β ![stdBasis 0, stdBasis 1] + β ![stdBasis 2, stdBasis 3] : ℝ) : ℂ) * I,
        -((β ![stdBasis 0, stdBasis 2] + β ![stdBasis 3, stdBasis 1] : ℝ) : ℂ) +
          ((β ![stdBasis 0, stdBasis 3] + β ![stdBasis 1, stdBasis 2] : ℝ) : ℂ) * I;
        ((β ![stdBasis 0, stdBasis 2] + β ![stdBasis 3, stdBasis 1] : ℝ) : ℂ) +
          ((β ![stdBasis 0, stdBasis 3] + β ![stdBasis 1, stdBasis 2] : ℝ) : ℂ) * I,
        ((β ![stdBasis 0, stdBasis 1] + β ![stdBasis 2, stdBasis 3] : ℝ) : ℂ) * I] := by
  let _ : RiemannianBundle (fun x : FlatTorus 4 => TangentSpace (𝓡 4) x) :=
    ⟨(FlatTorus.metric 4).toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  let b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) := stdBasis
  have hb : Orthonormal ℝ b := orthonormal_iff_ite.2 fun k l => metric_stdBasis q k l
  have h := sum_cliffordProduct_eq (flatTorus.clifford () q)
    (show TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ from β) (stdOrthonormalBasis ℝ _)
    (b.toOrthonormalBasis hb)
  rw [Basis.coe_toOrthonormalBasis] at h
  exact (congrArg ((1 / 2 : ℂ) • ·) h).trans
    (sum_flatTorus_cliffordProduct β (EuclideanSpace.basisFun (Fin 4) ℝ))

/-- The constant two-form `e a ∧ e b`. -/
def coordPair (a b : Fin 4) : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ :=
  let A : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    (Matrix.detRowAlternating (R := ℝ) (n := Fin 2)).compLinearMap
      (LinearMap.pi fun c : Fin 2 =>
        (EuclideanSpace.proj (![a, b] c) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).toLinearMap)
  { A with
    cont := by
      change Continuous fun m : Fin 2 → EuclideanSpace ℝ (Fin 4) =>
        Matrix.det (Matrix.of fun r c : Fin 2 => m r (![a, b] c))
      exact Continuous.matrix_det (continuous_pi fun r => continuous_pi fun c =>
        (EuclideanSpace.proj (𝕜 := ℝ) (![a, b] c)).continuous.comp (continuous_apply r)) }

/-- The value of `e a ∧ e b`. -/
theorem coordPair_apply (a b : Fin 4) (v w : EuclideanSpace ℝ (Fin 4)) :
    coordPair a b ![v, w] = v a * w b - v b * w a := by
  change Matrix.det (Matrix.of fun (r c : Fin 2) => (![v, w] r) (![a, b] c)) = _
  rw [Matrix.det_fin_two]
  simp

/-- The constant self-dual form `e 0 ∧ e 1 + e 2 ∧ e 3`. -/
def selfDualForm : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ :=
  fun _ => coordPair 0 1 + coordPair 2 3

/-- The standard basis is positively oriented at every point of the torus. -/
theorem orientation_stdBasis (q : FlatTorus 4) :
    (stdBasis.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).orientation =
      (FlatTorus.orientation 4).toFun q :=
  Basis.orientation_reindex _ _

/-- The form `e 0 ∧ e 1 + e 2 ∧ e 3` takes equal values on two pairs when its coordinates say
so. -/
theorem selfDualForm_values (i j k l : Fin 4)
    (h : (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3) ∨ (i = 0 ∧ j = 2 ∧ k = 3 ∧ l = 1) ∨
      (i = 0 ∧ j = 3 ∧ k = 1 ∧ l = 2)) :
    (coordPair 0 1 + coordPair 2 3) ![stdBasis i, stdBasis j] =
      (coordPair 0 1 + coordPair 2 3) ![stdBasis k, stdBasis l] := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp [coordPair_apply, stdBasis_apply]

/-- The form `e 0 ∧ e 1 + e 2 ∧ e 3` is self-dual. -/
theorem isSelfDual_selfDualForm :
    IsSelfDual (FlatTorus.metric 4) (FlatTorus.orientation 4) selfDualForm := by
  funext q
  refine (hodgeStar_two_form_eq_self_iff (FlatTorus.metric 4) (FlatTorus.orientation 4)
    finrank_euclideanSpace_fin stdBasis (metric_stdBasis q) (orientation_stdBasis q)
    selfDualForm).2
    ⟨selfDualForm_values 0 1 2 3 (by simp), selfDualForm_values 0 2 3 1 (by simp),
      selfDualForm_values 0 3 1 2 (by simp)⟩

/-- The spinor with constant value `c`. -/
def constSpinor (c : Fin 2 → ℂ) : flatTorus.plusSections :=
  ⟨fun _ => c, const_mem_plusSections c⟩

/-- A constant form is closed. -/
theorem extDeriv_constForm (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) (q : FlatTorus 4) :
    Manifold.extDeriv (𝓡 4) (fun _ : FlatTorus 4 => α) q = 0 := by
  have h : FlatTorus.pullback (Manifold.extDeriv (𝓡 4) fun _ : FlatTorus 4 => α) = 0 := by
    refine (FlatTorus.pullback_extDeriv (d := 4) (k := 1) (fun _ => α)).trans ?_
    funext z
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun _ => α) z) = 0
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  exact congrFun (FlatTorus.pullback_injective (h.trans FlatTorus.pullback_zero.symm)) q

/-- The one-form `Im exp (2 π i x₀) dx₁` on the torus. -/
def sineForm : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 1]→L[ℝ] ℝ := fun q =>
  (FlatTorus.winding 0 q).im •
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
      (EuclideanSpace.proj (1 : Fin 4))

/-- The form `Im exp (2 π i x₀) dx₁` read on four-space. -/
theorem pullback_sineForm : FlatTorus.pullback sineForm = fun z =>
    Real.sin (2 * Real.pi * z 0) •
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
        (EuclideanSpace.proj (1 : Fin 4)) := by
  funext z
  show (FlatTorus.winding 0 (FlatTorus.proj z)).im • _ = _
  rw [FlatTorus.winding_proj]
  congr 1
  rw [← Complex.exp_ofReal_mul_I_im]
  push_cast
  rfl

/-- The form `Im exp (2 π i x₀) dx₁` is smooth. -/
theorem isSmoothForm_sineForm : IsSmoothForm (𝓡 4) sineForm := by
  refine (FlatTorus.isSmoothForm_iff _).2 ?_
  rw [pullback_sineForm]
  exact (Real.contDiff_sin.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff)).smul contDiff_const

/-- At the origin the exterior derivative of `sin (2 π x₀) dx₁` is `2 π e 0 ∧ e 1`. -/
theorem extDeriv_sineForm (i j : Fin 4) :
    Manifold.extDeriv (𝓡 4) sineForm (FlatTorus.proj 0) ![stdBasis i, stdBasis j] =
      2 * Real.pi * coordPair 0 1 ![stdBasis i, stdBasis j] := by
  have h := congrFun (FlatTorus.pullback_extDeriv sineForm) 0
  change FlatTorus.pullback (Manifold.extDeriv (𝓡 4) sineForm) 0 ![stdBasis i, stdBasis j] = _
  rw [h, pullback_sineForm, _root_.extDeriv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, coordPair_apply]
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) => Real.sin (2 * Real.pi * z 0))
      ((2 * Real.pi) • (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) 0 := by
    have := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := 0)).const_mul
      (2 * Real.pi)).sin
    simpa using this
  rw [(hd.smul_const _).fderiv]
  simp [Fin.removeNth, Fin.succAbove]
  ring

end Manifold.SpincStructureFour
