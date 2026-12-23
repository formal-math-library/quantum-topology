/-
The angular operator of the system of a model along a straight knot.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.System
import Canon.Lemmas.Analysis.NahmPole.WeightedEstimate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The angular operator

On functions of `(x¹, x², y)` let `L` be the system and `σ = ∑ x_b a_b` the symbol of the radius.
Then `σᵀ L u = (x · ∇) u + u + T u`, where `T` only differentiates along the spheres.  It is
symmetric for the weight `R⁻¹`, commutes with radial functions and with dilations, and in the
adjoint system it appears with the opposite sign.

## Main definitions

* `KapustinWitten.KnotEstimate.System.opThree`, `System.opThreeAdj`: the system on `(x¹, x², y)`.
* `KapustinWitten.KnotEstimate.System.radialAdj`: `σᵀ`.
* `KapustinWitten.KnotEstimate.System.angular`: the operator `T`.

## Main results

* `KapustinWitten.KnotEstimate.System.radialAdj_opThree`: the splitting.
* `KapustinWitten.KnotEstimate.System.integral_angular_symm`: the symmetry.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace KapustinWitten.KnotEstimate

/-- The distance to the origin. -/
def radius (x : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ b, x b ^ 2)

/-- On the half space it is positive. -/
theorem radius_pos {x : Fin 3 → ℝ} (hx : x ∈ upperThree) : 0 < radius x :=
  Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨2, Finset.mem_univ _, pow_pos hx 2⟩)

/-- Its square. -/
theorem radius_sq (x : Fin 3 → ℝ) : radius x ^ 2 = ∑ b, x b ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The height is at most the distance to the origin. -/
theorem height_le_radius (x : Fin 3 → ℝ) : x 2 ≤ radius x :=
  (le_abs_self _).trans (Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun b => x b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)))

/-- It is homogeneous of degree one. -/
theorem radius_smul {c : ℝ} (hc : 0 ≤ c) (x : Fin 3 → ℝ) : radius (c • x) = c * radius x := by
  simp only [radius, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Its derivative. -/
theorem hasFDerivAt_radius {x : Fin 3 → ℝ} (hx : x ∈ upperThree) :
    HasFDerivAt radius (∑ b : Fin 3, (x b / radius x) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b) x := by
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => ∑ b, y b ^ 2)
      (∑ b, (2 * x b) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b) x := by
    refine HasFDerivAt.fun_sum fun b _ => ?_
    simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b).hasFDerivAt.pow
      (x := x) 2
  have hne : (∑ b, x b ^ 2) ≠ 0 := by rw [← radius_sq]; exact pow_ne_zero 2 (radius_pos hx).ne'
  refine (h.sqrt hne).congr_fderiv ?_
  ext v
  simp only [radius, sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- A point is the combination of the basis with its coordinates. -/
theorem fderiv_self_eq_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (Fin 3 → ℝ) →L[ℝ] G) (x : Fin 3 → ℝ) : L x = ∑ b, x b • L (Pi.single b 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  simp [map_smul]

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable (S : System F)

/-- The symbols along `x¹, x², y`. -/
def spatial : Fin 3 → F →L[ℝ] F :=
  ![S.symbol 1, S.symbol 2, ContinuousLinearMap.id ℝ F]

/-- Their adjoints. -/
def spatialAdj : Fin 3 → F →L[ℝ] F :=
  ![-S.symbol 1, -S.symbol 2, ContinuousLinearMap.id ℝ F]

/-- The system on functions of `(x¹, x², y)`. -/
def opThree (u : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) : F :=
  (∑ b, S.spatial b (fderiv ℝ u x (Pi.single b 1))) + S.zero x (u x)

/-- Its formal adjoint. -/
def opThreeAdj (u : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) : F :=
  -(∑ b, S.spatialAdj b (fderiv ℝ u x (Pi.single b 1))) + S.zero x (u x)

/-- The adjoint symbol of the radius. -/
def radialAdj (x : Fin 3 → ℝ) : F →L[ℝ] F := ∑ b, x b • S.spatialAdj b

/-- The symbol of the radius. -/
def radialSymbol (x : Fin 3 → ℝ) : F →L[ℝ] F := ∑ b, x b • S.spatial b

/-- The coefficient of the angular operator along an axis. -/
def angularSymbol (b : Fin 3) (x : Fin 3 → ℝ) : F →L[ℝ] F :=
  S.radialAdj x ∘L S.spatial b - x b • ContinuousLinearMap.id ℝ F

/-- The angular operator. -/
def angular (u : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) : F :=
  (∑ b, S.angularSymbol b x (fderiv ℝ u x (Pi.single b 1))) + S.radialAdj x (S.zero x (u x)) - u x

/-- The symbols and their adjoints. -/
theorem inner_spatial (b : Fin 3) (p q : F) :
    ⟪S.spatial b p, q⟫ = ⟪p, S.spatialAdj b q⟫ := by
  fin_cases b <;> simp [spatial, spatialAdj, S.skew]

/-- The squares of the symbols and their order. -/
theorem symbol_symbol (j : Fin 3) (p : F) :
    S.symbol j (S.symbol j p) = -p ∧ ∀ i, i ≠ j → S.symbol i (S.symbol j p) =
      -S.symbol j (S.symbol i p) := by
  refine ⟨?_, fun i hij => ?_⟩
  · have h := S.clifford j j p
    rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at h
    exact smul_right_injective F (two_ne_zero (α := ℝ)) h
  · have h := S.clifford i j p
    rw [if_neg hij] at h
    exact eq_neg_of_add_eq_zero_left h

/-- The Clifford relations of the three symbols. -/
theorem spatialAdj_spatial (a b : Fin 3) (p : F) :
    S.spatialAdj a (S.spatial b p) + S.spatialAdj b (S.spatial a p) =
      if a = b then (2 : ℝ) • p else 0 := by
  have h1 := (S.symbol_symbol 1 p).1
  have h2 := (S.symbol_symbol 2 p).1
  have h3 := (S.symbol_symbol 2 p).2 1 (by decide)
  fin_cases a <;> fin_cases b <;> simp [spatial, spatialAdj, h1, h2, h3, two_smul]

/-- The same with the factors exchanged. -/
theorem spatial_spatialAdj (a b : Fin 3) (p : F) :
    S.spatial a (S.spatialAdj b p) + S.spatial b (S.spatialAdj a p) =
      if a = b then (2 : ℝ) • p else 0 := by
  have h1 := (S.symbol_symbol 1 p).1
  have h2 := (S.symbol_symbol 2 p).1
  have h3 := (S.symbol_symbol 2 p).2 1 (by decide)
  fin_cases a <;> fin_cases b <;> simp [spatial, spatialAdj, h1, h2, h3, two_smul]

/-- The adjoint radial symbol after a symbol and back. -/
theorem radialAdj_spatial_add (x : Fin 3 → ℝ) (b : Fin 3) (p : F) :
    S.radialAdj x (S.spatial b p) + S.spatialAdj b (S.radialSymbol x p) = (2 * x b) • p := by
  simp only [radialAdj, radialSymbol, sum_apply, smul_apply, map_sum, map_smul,
    ← Finset.sum_add_distrib, ← smul_add, spatialAdj_spatial, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul]
  rw [mul_comm]

/-- The same in the other order. -/
theorem spatial_radialAdj_add (x : Fin 3 → ℝ) (b : Fin 3) (p : F) :
    S.spatial b (S.radialAdj x p) + S.radialSymbol x (S.spatialAdj b p) = (2 * x b) • p := by
  simp only [radialAdj, radialSymbol, sum_apply, smul_apply, map_sum, map_smul,
    ← Finset.sum_add_distrib, ← smul_add, spatial_spatialAdj, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul]
  rw [mul_comm]

/-- The radial symbols are adjoint. -/
theorem inner_radialAdj (x : Fin 3 → ℝ) (p q : F) :
    ⟪S.radialAdj x p, q⟫ = ⟪p, S.radialSymbol x q⟫ := by
  simp only [radialAdj, radialSymbol, sum_apply, smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_congr rfl fun b _ => by rw [real_inner_comm, ← inner_spatial, real_inner_comm]

/-- The radial symbol times its adjoint. -/
theorem radialSymbol_radialAdj (x : Fin 3 → ℝ) (p : F) :
    S.radialSymbol x (S.radialAdj x p) = (∑ b, x b ^ 2) • p := by
  have h : ∑ b, x b • (S.spatial b (S.radialAdj x p) + S.radialSymbol x (S.spatialAdj b p)) =
      ∑ b, x b • ((2 * x b) • p) := Finset.sum_congr rfl fun b _ => by rw [spatial_radialAdj_add]
  simp only [smul_add, Finset.sum_add_distrib] at h
  rw [show ∑ b, x b • S.spatial b (S.radialAdj x p) = S.radialSymbol x (S.radialAdj x p) by
    simp [radialSymbol, sum_apply],
    show ∑ b, x b • S.radialSymbol x (S.spatialAdj b p) = S.radialSymbol x (S.radialAdj x p) by
    simp [radialAdj, sum_apply, map_sum]] at h
  simp only [smul_smul, ← Finset.sum_smul] at h
  refine smul_right_injective F (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul ℝ (S.radialSymbol x (S.radialAdj x p)), h, smul_smul, Finset.mul_sum]
  exact congrArg (· • p) (Finset.sum_congr rfl fun b _ => by ring)

/-- The adjoint times the radial symbol. -/
theorem radialAdj_radialSymbol (x : Fin 3 → ℝ) (p : F) :
    S.radialAdj x (S.radialSymbol x p) = (∑ b, x b ^ 2) • p := by
  have h : ∑ b, x b • (S.radialAdj x (S.spatial b p) + S.spatialAdj b (S.radialSymbol x p)) =
      ∑ b, x b • ((2 * x b) • p) := Finset.sum_congr rfl fun b _ => by rw [radialAdj_spatial_add]
  simp only [smul_add, Finset.sum_add_distrib] at h
  rw [show ∑ b, x b • S.radialAdj x (S.spatial b p) = S.radialAdj x (S.radialSymbol x p) by
    simp [radialSymbol, sum_apply, map_sum],
    show ∑ b, x b • S.spatialAdj b (S.radialSymbol x p) = S.radialAdj x (S.radialSymbol x p) by
    simp [radialAdj, sum_apply]] at h
  simp only [smul_smul, ← Finset.sum_smul] at h
  refine smul_right_injective F (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul ℝ (S.radialAdj x (S.radialSymbol x p)), h, smul_smul, Finset.mul_sum]
  exact congrArg (· • p) (Finset.sum_congr rfl fun b _ => by ring)

/-- The adjoint radial symbol multiplies norms by the radius. -/
theorem norm_radialAdj (x : Fin 3 → ℝ) (p : F) : ‖S.radialAdj x p‖ = radius x * ‖p‖ := by
  have hn : (0 : ℝ) ≤ radius x * ‖p‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine (pow_left_inj₀ (norm_nonneg _) hn two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_radialAdj, radialSymbol_radialAdj, real_inner_smul_right,
    real_inner_self_eq_norm_sq, mul_pow, radius_sq]

/-- The angular coefficients are skew. -/
theorem inner_angularSymbol (b : Fin 3) (x : Fin 3 → ℝ) (p q : F) :
    ⟪S.angularSymbol b x p, q⟫ = -⟪p, S.angularSymbol b x q⟫ := by
  have h := congrArg (fun v => ⟪p, v⟫) (S.radialAdj_spatial_add x b q)
  simp only [inner_add_right, real_inner_smul_right] at h
  simp only [angularSymbol, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_radialAdj, inner_spatial]
  linarith

/-- The angular coefficients kill the radius. -/
theorem sum_angularSymbol (x : Fin 3 → ℝ) (p : F) :
    ∑ b, x b • S.angularSymbol b x p = 0 := by
  have h := S.radialAdj_radialSymbol x p
  simp only [radialSymbol, sum_apply, smul_apply, map_sum, map_smul] at h
  simp only [angularSymbol, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_sub, Finset.sum_sub_distrib, h, smul_smul, sq,
    ← Finset.sum_smul, sub_self]

/-- The angular coefficient along an axis is constant along it. -/
theorem angularSymbol_single (b : Fin 3) : S.angularSymbol b (Pi.single b 1) = 0 := by
  ext p
  have h := S.spatialAdj_spatial b b p
  rw [if_pos rfl, ← two_smul ℝ] at h
  have h' := smul_right_injective F (two_ne_zero (α := ℝ)) h
  simp [angularSymbol, radialAdj, Pi.single_apply, h']

/-- **The splitting.** -/
theorem radialAdj_opThree (u : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) :
    S.radialAdj x (S.opThree u x) = fderiv ℝ u x x + u x + S.angular u x := by
  simp only [opThree, angular, angularSymbol, map_add, map_sum, sub_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    Finset.sum_sub_distrib, fderiv_self_eq_sum (fderiv ℝ u x) x]
  abel

/-- The square of the norm of the system. -/
theorem radius_mul_norm_opThree (u : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) :
    radius x * ‖S.opThree u x‖ = ‖fderiv ℝ u x x + u x + S.angular u x‖ := by
  rw [← S.radialAdj_opThree, norm_radialAdj]

/-- Radial functions pass through the angular operator. -/
theorem angular_smul {ψ : (Fin 3 → ℝ) → ℝ} {u : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ} {c : ℝ}
    (hu : DifferentiableAt ℝ u x)
    (hψ : HasFDerivAt ψ (c • ∑ b, x b • ContinuousLinearMap.proj (R := ℝ) b) x) :
    S.angular (fun y => ψ y • u y) x = ψ x • S.angular u x := by
  have hd : fderiv ℝ (fun y => ψ y • u y) x =
      ψ x • fderiv ℝ u x + (c • ∑ b, x b • ContinuousLinearMap.proj (R := ℝ) b).smulRight (u x) :=
    (hψ.smul hu.hasFDerivAt).fderiv
  have h0 : ∑ b : Fin 3, (c * x b) • S.angularSymbol b x (u x) = 0 := by
    simp only [mul_smul, ← Finset.smul_sum, S.sum_angularSymbol, smul_zero]
  have e : ∀ b : Fin 3, (c • ∑ a, x a •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) (Pi.single b 1) = c * x b :=
    fun b => by simp [sum_apply, Pi.single_apply]
  simp only [angular, hd, add_apply, ContinuousLinearMap.smulRight_apply, e, map_add, smul_apply,
    map_smul, Finset.sum_add_distrib, h0, add_zero, ← Finset.smul_sum, smul_sub, smul_add]

/-- Differences. -/
theorem angular_sub {u v : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    S.angular (fun y => u y - v y) x = S.angular u x - S.angular v x := by
  simp only [angular, fderiv_fun_sub hu hv, sub_apply, map_sub, Finset.sum_sub_distrib]
  abel

/-- The angular operator is continuous on the half space for differentiable functions with
continuous derivative there. -/
theorem continuousOn_angular {u : (Fin 3 → ℝ) → F} (hu : ContDiffOn ℝ 1 u upperThree) :
    ContinuousOn (S.angular u) upperThree := by
  have hd : ∀ v, ContinuousOn (fun x => fderiv ℝ u x v) upperThree := fun v =>
    (hu.continuousOn_fderiv_of_isOpen isOpen_upperThree le_rfl).clm_apply continuousOn_const
  have hr : Continuous S.radialAdj := continuous_finsetSum _ fun b _ =>
    (continuous_apply b).smul continuous_const
  exact ((continuousOn_finsetSum _ fun b _ => ((hr.clm_comp continuous_const).sub
      ((continuous_apply b).smul continuous_const)).continuousOn.clm_apply (hd _)).add
    (hr.continuousOn.clm_apply (S.contDiffOn_zero.continuousOn.clm_apply hu.continuousOn))).sub
    hu.continuousOn

/-- The adjoint radial symbol after the term of order zero is symmetric. -/
theorem inner_radialAdj_zero {x : Fin 3 → ℝ} (hx : x ∈ upperThree) (p q : F) :
    ⟪S.radialAdj x (S.zero x p), q⟫ = ⟪p, S.radialAdj x (S.zero x q)⟫ := by
  have h := S.radial x hx p q
  simp only [radialAdj, spatialAdj, Fin.sum_univ_three, add_apply, smul_apply, neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ContinuousLinearMap.id_apply,
    smul_neg]
  convert h using 2 <;> abel

/-- **The angular operator is symmetric for the weight `R⁻¹`.** -/
theorem integral_angular_symm {u v : (Fin 3 → ℝ) → F}
    (hu : ContDiffOn ℝ 1 u upperThree) (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v)
    (hvs : tsupport v ⊆ upperThree) :
    ∫ x, (radius x)⁻¹ * ⟪S.angular u x, v x⟫ = ∫ x, (radius x)⁻¹ * ⟪u x, S.angular v x⟫ := by
  set t : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  set φ : Fin 3 → (Fin 3 → ℝ) → ℝ :=
    fun b x => (radius x)⁻¹ * ⟪S.angularSymbol b x (u x), v x⟫ with hφdef
  have hup : ∀ x ∈ upperThree, DifferentiableAt ℝ u x := fun x hx =>
    (hu.contDiffAt (isOpen_upperThree.mem_nhds hx)).differentiableAt one_ne_zero
  have hS : ∀ b, ContDiff ℝ ∞ (S.angularSymbol b) := fun b =>
    ((ContDiff.sum fun a _ => (contDiff_apply ℝ ℝ a).smul contDiff_const).clm_comp
      contDiff_const).sub ((contDiff_apply ℝ ℝ b).smul contDiff_const)
  have hφ : ∀ b, ContDiff ℝ 1 (φ b) := fun b =>
    NahmPole.contDiff_of_support (t := t) hvs (fun x hx => by
      have hsum : ∑ a, x a ^ 2 ≠ 0 := by
        rw [← radius_sq]; exact pow_ne_zero 2 (radius_pos hx).ne'
      exact (((ContDiff.sum fun a _ => (contDiff_apply ℝ ℝ a).pow 2).contDiffAt.sqrt hsum).inv
        (radius_pos hx).ne').mul ((((hS b).of_le (by simp)).contDiffAt.clm_apply
          (hu.contDiffAt (isOpen_upperThree.mem_nhds hx))).inner ℝ hv.contDiffAt))
      fun x hx => by simp [φ, hx]
  have h0 : ∀ x, v x = 0 → ∀ b, φ b x = 0 := fun x hx b => by simp [φ, hx]
  have hφs : ∀ b, HasCompactSupport (φ b) := fun b => hvc.mono fun x hx hv' => hx (h0 x hv' b)
  have hdiv : ∀ b, ∫ x, fderiv ℝ (φ b) x (Pi.single b 1) = 0 := fun b =>
    DiracSystem.integral_fderiv_apply_eq_zero (hφ b) (hφs b) _
  have key : ∀ x, ∑ b, fderiv ℝ (φ b) x (Pi.single b 1) =
      (radius x)⁻¹ * ⟪S.angular u x, v x⟫ - (radius x)⁻¹ * ⟪u x, S.angular v x⟫ := by
    intro x
    by_cases hx : x ∈ tsupport v
    · have hxu := hvs hx
      have hR : HasFDerivAt (fun y => (radius y)⁻¹) _ x :=
        (hasDerivAt_inv (radius_pos hxu).ne').comp_hasFDerivAt x (hasFDerivAt_radius hxu)
      have hd : ∀ b, fderiv ℝ (φ b) x (Pi.single b 1) =
          -(x b / radius x ^ 3) * ⟪S.angularSymbol b x (u x), v x⟫ +
          (radius x)⁻¹ * (⟪S.angularSymbol b x (fderiv ℝ u x (Pi.single b 1)), v x⟫ +
            ⟪S.angularSymbol b x (u x), fderiv ℝ v x (Pi.single b 1)⟫) := by
        intro b
        have h1 := (((hS b).differentiable (by simp) x).hasFDerivAt.clm_apply
          (hup x hxu).hasFDerivAt).inner ℝ (hv.differentiable one_ne_zero x).hasFDerivAt
        have hlin : fderiv ℝ (S.angularSymbol b) x (Pi.single b 1) = 0 := by
          let Lb : (Fin 3 → ℝ) →L[ℝ] F →L[ℝ] F :=
            (∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight
              (S.spatialAdj a ∘L S.spatial b)) -
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b).smulRight
                (ContinuousLinearMap.id ℝ F)
          have e : S.angularSymbol b = ⇑Lb := by
            funext y
            ext p
            simp [Lb, angularSymbol, radialAdj, sum_apply]
          rw [e, Lb.fderiv, ← congrFun e (Pi.single b 1), angularSymbol_single]
        rw [(hR.fun_mul h1).fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
          fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply,
          hlin, zero_apply, add_zero, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        field_simp
        ring
      have hz : ∑ b, x b * ⟪S.angularSymbol b x (u x), v x⟫ = 0 := by
        have := congrArg (fun w => ⟪w, v x⟫) (S.sum_angularSymbol x (u x))
        simpa [sum_inner, real_inner_smul_left] using this
      simp only [hd, angular, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        sum_inner, inner_sum, S.inner_angularSymbol, S.inner_radialAdj_zero hxu]
      simp only [Fin.sum_univ_three, S.inner_angularSymbol] at hz ⊢
      linear_combination -(radius x ^ 3)⁻¹ * hz
    · have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hφ0 : ∀ b, fderiv ℝ (φ b) x = 0 := fun b => fderiv_of_notMem_tsupport ℝ fun hb =>
        hx (closure_mono (fun y (hy : φ b y ≠ 0) hy' => hy (h0 y hy' b)) hb)
      simp [hφ0, angular, hv0, fderiv_of_notMem_tsupport ℝ hx]
  have hint : ∀ b, Integrable fun x => fderiv ℝ (φ b) x (Pi.single b 1) := fun b =>
    (((hφ b).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hφs b).fderiv_apply ℝ _)
  have hzero : ∀ x ∉ tsupport v, v x = 0 ∧ S.angular v x = 0 := fun x hx => by
    simp [angular, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  have hRc : ∀ x ∈ upperThree, ContinuousAt (fun y => (radius y)⁻¹) x := fun x hx =>
    ((hasFDerivAt_radius hx).continuousAt).inv₀ (radius_pos hx).ne'
  have i1 : Integrable fun x => (radius x)⁻¹ * ⟪S.angular u x, v x⟫ :=
    NahmPole.integrable_of_support (t := t) hvc hvs (fun x hx => (hRc x hx).mul
      (((S.continuousOn_angular hu).continuousAt (isOpen_upperThree.mem_nhds hx)).inner
        hv.continuous.continuousAt)) fun x hx => by simp [(hzero x hx).1]
  have i2 : Integrable fun x => (radius x)⁻¹ * ⟪u x, S.angular v x⟫ :=
    NahmPole.integrable_of_support (t := t) hvc hvs (fun x hx => (hRc x hx).mul
      ((hup x hx).continuousAt.inner
        ((S.continuousOn_angular hv.contDiffOn).continuousAt (isOpen_upperThree.mem_nhds hx))))
      fun x hx => by simp [(hzero x hx).2]
  have h := integral_finsetSum Finset.univ fun b (_ : b ∈ (Finset.univ : Finset (Fin 3))) => hint b
  simp only [key, hdiv, Finset.sum_const_zero] at h
  rw [integral_sub i1 i2, sub_eq_zero] at h
  exact h

end KapustinWitten.KnotEstimate.System

end
