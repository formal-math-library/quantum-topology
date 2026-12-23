import Canon.Manifold.HolomorphicSymplecticForm
import Canon.Lemmas.Manifold.HolomorphicSymplecticMatrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Tests for holomorphic symplectic forms

On `ℂ²` the determinant is a holomorphic symplectic form; the zero form is degenerate and the
determinant times the positive smooth function `1 + |z₁|²` is not holomorphic.  On `ℂ⁴` the form
`dz₁ ∧ dz₂ + exp (z₁) dz₃ ∧ dz₄` is holomorphic and nondegenerate and is not closed.  On `ℂ²` with
twice the identity as the preferred chart at `0`, the family that is the determinant in every
preferred chart is not holomorphic: forms are read in charts.  The standard form on `ℂⁿ × ℂⁿ` and
`exp (z₁) dz₁ ∧ dz₂` are symplectic, nonzero multiples of symplectic forms are symplectic, and in
finite dimension nondegeneracy is an invertible matrix in a basis; in dimension four that is a
nowhere vanishing square.
-/

namespace Manifold.HolomorphicSymplecticFormSanity

open scoped Manifold ContDiff Topology ComplexConjugate
open Complex (I)
open Set

noncomputable section

/-- The determinant on `ℂ²`. -/
def det2 : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℂ (ℂ × ℂ) ℂ (0 : Fin 1)
      (ContinuousLinearMap.snd ℂ ℂ ℂ)))

/-- The value of the determinant. -/
theorem det2_apply (u v : ℂ × ℂ) : det2 ![u, v] = u.1 * v.2 - v.1 * u.2 := by
  simp [det2, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth_apply]
  ring

/-- The value of the determinant on a pair given as a tuple. -/
theorem det2_tuple (w : Fin 2 → ℂ × ℂ) : det2 w = (w 0).1 * (w 1).2 - (w 1).1 * (w 0).2 := by
  rw [← det2_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The changes of coordinates of a vector space are trivial. -/
theorem tangentCoordChange_self_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y z : E) : tangentCoordChange 𝓘(ℂ, E) x y z = ContinuousLinearMap.id ℂ E := by
  rw [tangentCoordChange_def]
  simp [chartAt_self_eq]

/-- On a vector space a form in any chart is the form. -/
theorem twoFormInChart_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : E → E [⋀^Fin 2]→L[ℂ] ℂ) (x₀ : E) : twoFormInChart (X := E) x₀ σ = σ := by
  funext z
  ext v
  simp [twoFormInChart, chartAt_self_eq]

/-- The determinant is a holomorphic symplectic form on `ℂ²`. -/
theorem isHolomorphicSymplecticForm_det2 :
    IsHolomorphicSymplecticForm (X := ℂ × ℂ) fun _ : ℂ × ℂ => det2 := by
  refine ⟨⟨fun x₀ => ?_, fun x (v : ℂ × ℂ) hv => ?_⟩, fun x => ?_⟩
  · rw [twoFormInChart_self]
    exact contDiffOn_const
  · have h1 : det2 ![v, ((0 : ℂ), (1 : ℂ))] = 0 := hv _
    have h2 : det2 ![v, ((1 : ℂ), (0 : ℂ))] = 0 := hv _
    rw [det2_apply] at h1 h2
    simp at h1 h2
    exact Prod.ext h1 h2
  · rw [twoFormInChart_self]
    ext v
    simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- The zero form is degenerate. -/
theorem not_isNondegenerateHolomorphicTwoForm_zero :
    ¬ IsNondegenerateHolomorphicTwoForm (X := ℂ × ℂ)
      fun _ : ℂ × ℂ => (0 : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) := fun h => by
  have := h.2 (0 : ℂ × ℂ) ((1 : ℂ), (0 : ℂ)) fun _ => rfl
  exact one_ne_zero (congrArg Prod.fst this : (1 : ℂ) = 0)

/-- A positive smooth factor that is not holomorphic gives a form that is not holomorphic. -/
theorem not_isNondegenerateHolomorphicTwoForm_normSq :
    ¬ IsNondegenerateHolomorphicTwoForm (X := ℂ × ℂ)
      fun z : ℂ × ℂ => (1 + conj z.1 * z.1) • det2 := fun h => by
  have h1 := h.1 (0 : ℂ × ℂ)
  rw [twoFormInChart_self] at h1
  have h2 : ContDiff ℂ ω fun z : ℂ × ℂ => (1 + conj z.1 * z.1) • det2 := by
    simpa [chartAt_self_eq, contDiffOn_univ] using h1
  have h3 : DifferentiableAt ℂ (fun z : ℂ × ℂ => 1 + conj z.1 * z.1) ((1 : ℂ), 0) := by
    have h4 := ((ContinuousAlternatingMap.apply ℂ (ℂ × ℂ) ℂ
      ![((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ))]).differentiableAt.comp ((1 : ℂ), (0 : ℂ))
        (h2.differentiable (by simp) _))
    simpa [Function.comp_def, det2_apply] using h4
  have h5 : DifferentiableAt ℂ (fun w : ℂ => 1 + conj w * w) 1 :=
    h3.comp (1 : ℂ) (f := fun w : ℂ => (w, (0 : ℂ)))
      (differentiableAt_id.prodMk (differentiableAt_const 0))
  have hr : HasFDerivAt (fun w : ℂ => 1 + conj w * w)
      (((conj (1 : ℂ)) • ContinuousLinearMap.id ℝ ℂ +
        (1 : ℂ) • Complex.conjCLE.toContinuousLinearMap)) 1 :=
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := (1 : ℂ))).mul
      (hasFDerivAt_id (1 : ℂ))).const_add 1
  have hc := (h5.hasFDerivAt.restrictScalars ℝ).unique hr
  have e1 := DFunLike.congr_fun hc 1
  have eI := DFunLike.congr_fun hc I
  simp at e1 eI
  rw [e1] at eI
  norm_num at eI

/-- The form `dzᵢ ∧ dzⱼ` on `ℂ⁴`. -/
def wedge2 (i j : Fin 4) : (Fin 4 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin 4 → ℂ) ℂ (0 : Fin 1)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j)))

/-- The value of `dzᵢ ∧ dzⱼ`. -/
theorem wedge2_apply (i j : Fin 4) (u v : Fin 4 → ℂ) :
    wedge2 i j ![u, v] = u i * v j - v i * u j := by
  simp [wedge2, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth_apply]
  ring

/-- The form `dz₁ ∧ dz₂ + exp (z₁) dz₃ ∧ dz₄`. -/
def twistedForm (z : Fin 4 → ℂ) : (Fin 4 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  wedge2 0 1 + Complex.exp (z 0) • wedge2 2 3

/-- The twisted form is holomorphic and nondegenerate and is not symplectic, not being closed. -/
theorem twistedForm_nondegenerate_not_closed :
    IsNondegenerateHolomorphicTwoForm (X := Fin 4 → ℂ) twistedForm ∧
      ¬ IsHolomorphicSymplecticForm (X := Fin 4 → ℂ) twistedForm := by
  refine ⟨⟨fun x₀ => ?_, fun z (v : Fin 4 → ℂ) hv => ?_⟩, fun h => ?_⟩
  · rw [twoFormInChart_self]
    exact (contDiff_const.add
      ((Complex.contDiff_exp.comp (contDiff_apply ℂ ℂ 0)).smul contDiff_const)).contDiffOn
  · have hv' : ∀ w : Fin 4 → ℂ, twistedForm z ![v, w] = 0 := hv
    have h0 := hv' (Pi.single 1 1)
    have h1 := hv' (Pi.single 0 1)
    have h2 := hv' (Pi.single 3 1)
    have h3 := hv' (Pi.single 2 1)
    simp [twistedForm, wedge2_apply, Complex.exp_ne_zero] at h0 h1 h2 h3
    funext i
    fin_cases i <;> assumption
  · have h1 := h.2 (0 : Fin 4 → ℂ)
    rw [twoFormInChart_self] at h1
    have hd : HasFDerivAt twistedForm
        (((Complex.exp 0) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ)
          0)).smulRight (wedge2 2 3)) (0 : Fin 4 → ℂ) := by
      have hp : HasFDerivAt (fun f : Fin 4 → ℂ => f 0)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0) 0 :=
        hasFDerivAt_apply (0 : Fin 4) (0 : Fin 4 → ℂ)
      exact (hp.cexp.smul_const (wedge2 2 3)).const_add (wedge2 0 1)
    have h2 := DFunLike.congr_fun h1
      ![(Pi.single 0 1 : Fin 4 → ℂ), Pi.single 2 1, Pi.single 3 1]
    simp [chartAt_self_eq, _root_.extDeriv, hd.fderiv,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three,
      Fin.removeNth_apply, wedge2] at h2

/-- For any finite basis of the tangent space, a nondegenerate holomorphic two-form is a
holomorphic one whose matrix in the basis is invertible at every point. -/
theorem isNondegenerateHolomorphicTwoForm_matrix {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ω X] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ E)
    (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) :
    IsNondegenerateHolomorphicTwoForm σ ↔
      (∀ x₀ : X, ContDiffOn ℂ ω (twoFormInChart x₀ σ) (extChartAt 𝓘(ℂ, E) x₀).target) ∧
        ∀ x : X, (Matrix.of fun i j =>
          (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![b i, b j]).det ≠ 0 :=
  isNondegenerateHolomorphicTwoForm_iff_det b σ

/-- A two-form changes its sign with the exchange of its arguments. -/
theorem apply_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : E [⋀^Fin 2]→L[ℂ] ℂ) (u v : E) : s ![v, u] = -s ![u, v] := by
  have e : (![v, u] : Fin 2 → E) = ![u, v] ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> simp
  rw [e]
  exact s.toAlternatingMap.map_swap _ (by decide)

/-- A manifold with a nondegenerate two-form has even dimension. -/
theorem even_card_of_isNondegenerateHolomorphicTwoForm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ω X] [Nonempty X] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E)
    (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ)
    (h : IsNondegenerateHolomorphicTwoForm σ) : Even (Fintype.card ι) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  let M := Matrix.of fun i j => (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![b i, b j]
  have hM : M.det ≠ 0 := ((isNondegenerateHolomorphicTwoForm_matrix b σ).1 h).2 x
  have hT : M.transpose = -M := Matrix.ext fun i j => apply_swap _ _ _
  by_contra hodd
  have := congrArg Matrix.det hT
  rw [Matrix.det_transpose, Matrix.det_neg, (Nat.not_even_iff_odd.1 hodd).neg_one_pow] at this
  exact hM (by linear_combination this / 2)

/-- The determinant of a skew matrix of size four is the square of its Pfaffian. -/
theorem det_skew_four (a b c d e f : ℂ) :
    (Matrix.of ![![0, a, b, c], ![-a, 0, d, e], ![-b, -d, 0, f], ![-c, -e, -f, 0]]).det =
      (a * f - b * e + c * d) ^ 2 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The coordinate vectors of `ℂ⁴`. -/
def coord (i : Fin 4) : Fin 4 → ℂ := Pi.single i 1

/-- Half the top power `s ∧ s` of a two-form on `ℂ⁴`, at the coordinate vectors. -/
def halfSquare (s : (Fin 4 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ) : ℂ :=
  s ![coord 0, coord 1] * s ![coord 2, coord 3] - s ![coord 0, coord 2] * s ![coord 1, coord 3] +
    s ![coord 0, coord 3] * s ![coord 1, coord 2]

/-- In dimension four a holomorphic two-form is nondegenerate exactly when its square vanishes
nowhere. -/
theorem isNondegenerateHolomorphicTwoForm_iff_halfSquare {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin 4 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω X]
    (σ : (x : X) → TangentSpace 𝓘(ℂ, Fin 4 → ℂ) x [⋀^Fin 2]→L[ℂ] ℂ) :
    IsNondegenerateHolomorphicTwoForm σ ↔
      (∀ x₀ : X,
        ContDiffOn ℂ ω (twoFormInChart x₀ σ) (extChartAt 𝓘(ℂ, Fin 4 → ℂ) x₀).target) ∧
        ∀ x : X, halfSquare (σ x) ≠ 0 := by
  rw [isNondegenerateHolomorphicTwoForm_matrix (Pi.basisFun ℂ (Fin 4))]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  let s : (Fin 4 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ := σ x
  have h0 : ∀ u, s ![u, u] = 0 := fun u =>
    s.toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  have e : (Matrix.of fun i j => s ![Pi.basisFun ℂ (Fin 4) i, Pi.basisFun ℂ (Fin 4) j]) =
      Matrix.of ![![0, s ![coord 0, coord 1], s ![coord 0, coord 2], s ![coord 0, coord 3]],
        ![-s ![coord 0, coord 1], 0, s ![coord 1, coord 2], s ![coord 1, coord 3]],
        ![-s ![coord 0, coord 2], -s ![coord 1, coord 2], 0, s ![coord 2, coord 3]],
        ![-s ![coord 0, coord 3], -s ![coord 1, coord 3], -s ![coord 2, coord 3], 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coord, h0, ← apply_swap]
  change (Matrix.of fun i j => s ![Pi.basisFun ℂ (Fin 4) i, Pi.basisFun ℂ (Fin 4) j]).det ≠ 0 ↔
    halfSquare s ≠ 0
  rw [e, det_skew_four]
  simp [halfSquare]

/-- On `ℂ⁴` a constant two-form is symplectic exactly when its square is not zero. -/
theorem isHolomorphicSymplecticForm_const_iff (s : (Fin 4 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ) :
    IsHolomorphicSymplecticForm (X := Fin 4 → ℂ) (fun _ => s) ↔ halfSquare s ≠ 0 := by
  refine ⟨fun h => ((isNondegenerateHolomorphicTwoForm_iff_halfSquare _).1 h.1).2 0, fun h =>
    ⟨(isNondegenerateHolomorphicTwoForm_iff_halfSquare _).2 ⟨fun x₀ => ?_, fun _ => h⟩,
      fun x => ?_⟩⟩
  · rw [twoFormInChart_self]
    exact contDiffOn_const
  · rw [twoFormInChart_self]
    ext v
    simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- The form `dz₁ ∧ dz₂ + c dz₃ ∧ dz₄` is symplectic exactly for `c ≠ 0`; in particular the
nonzero form `dz₁ ∧ dz₂` is degenerate. -/
theorem isHolomorphicSymplecticForm_wedge2_iff (c : ℂ) :
    IsHolomorphicSymplecticForm (X := Fin 4 → ℂ) (fun _ => wedge2 0 1 + c • wedge2 2 3) ↔
      c ≠ 0 := by
  rw [isHolomorphicSymplecticForm_const_iff]
  simp [halfSquare, coord, wedge2_apply]

/-- The form `dz₁ ∧ dz₂` on `ℂ⁴` is not zero and is degenerate. -/
theorem not_isNondegenerateHolomorphicTwoForm_wedge2 :
    wedge2 0 1 ≠ 0 ∧
      ¬ IsNondegenerateHolomorphicTwoForm (X := Fin 4 → ℂ) fun _ => wedge2 0 1 := by
  refine ⟨fun e => ?_, fun h => ?_⟩
  · have := DFunLike.congr_fun e ![coord 0, coord 1]
    simp [coord, wedge2_apply] at this
  · have := ((isNondegenerateHolomorphicTwoForm_iff_halfSquare _).1 h).2 0
    simp [halfSquare, coord, wedge2_apply] at this

/-- The standard form `∑ dpᵢ ∧ dqᵢ` on `ℂⁿ × ℂⁿ`. -/
def standardForm (n : ℕ) : ((Fin n → ℂ) × (Fin n → ℂ)) [⋀^Fin 2]→L[ℂ] ℂ :=
  ∑ i : Fin n, ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).comp
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ))).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℂ ((Fin n → ℂ) × (Fin n → ℂ)) ℂ (0 : Fin 1)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).comp
          (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)))))

/-- The value of the standard form. -/
theorem standardForm_apply (n : ℕ) (u v : (Fin n → ℂ) × (Fin n → ℂ)) :
    standardForm n ![u, v] = ∑ i, (u.1 i * v.2 i - v.1 i * u.2 i) := by
  simp [standardForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth_apply, sub_eq_add_neg]

/-- The standard form is holomorphic symplectic on `ℂⁿ × ℂⁿ` for every `n`. -/
theorem isHolomorphicSymplecticForm_standardForm (n : ℕ) :
    IsHolomorphicSymplecticForm (X := (Fin n → ℂ) × (Fin n → ℂ)) fun _ => standardForm n := by
  refine ⟨⟨fun x₀ => ?_, fun x (v : (Fin n → ℂ) × (Fin n → ℂ)) hv => ?_⟩, fun x => ?_⟩
  · rw [twoFormInChart_self]
    exact contDiffOn_const
  · have hv' : ∀ w, standardForm n ![v, w] = 0 := hv
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := hv' ((0 : Fin n → ℂ), Pi.single i 1)
      simp [standardForm_apply, Pi.single_apply] at this
      exact this
    · have := hv' (Pi.single i 1, (0 : Fin n → ℂ))
      simp [standardForm_apply, Pi.single_apply] at this
      exact this
  · rw [twoFormInChart_self]
    ext v
    simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- The form `exp (z₁) dz₁ ∧ dz₂` is closed with a coefficient that varies: it is symplectic. -/
theorem isHolomorphicSymplecticForm_exp_det2 :
    IsHolomorphicSymplecticForm (X := ℂ × ℂ) fun z : ℂ × ℂ => Complex.exp z.1 • det2 := by
  refine ⟨⟨fun x₀ => ?_, fun z (v : ℂ × ℂ) hv => ?_⟩, fun z => ?_⟩
  · rw [twoFormInChart_self]
    exact ((Complex.contDiff_exp.comp contDiff_fst).smul contDiff_const).contDiffOn
  · have hv' : ∀ w, (Complex.exp z.1 • det2) ![v, w] = 0 := hv
    have h1 := hv' ((0 : ℂ), (1 : ℂ))
    have h2 := hv' ((1 : ℂ), (0 : ℂ))
    simp [det2_apply, Complex.exp_ne_zero] at h1 h2
    exact Prod.ext h1 h2
  · rw [twoFormInChart_self]
    have hp : HasFDerivAt (fun w : ℂ × ℂ => w.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
      hasFDerivAt_fst
    have hd := (hp.cexp).smul_const det2
    ext v
    simp [chartAt_self_eq, _root_.extDeriv, hd.fderiv,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three, det2_tuple,
      Fin.removeNth_apply, show (2 : Fin 3).succAbove 1 = 1 from rfl]
    ring

/-- Read in a chart, a multiple of a form is the multiple of the form. -/
theorem twoFormInChart_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) (c : ℂ) (x₀ : X) :
    twoFormInChart x₀ (fun x => c • σ x) = c • twoFormInChart x₀ σ := rfl

/-- A nonzero multiple of a holomorphic symplectic form is one. -/
theorem isHolomorphicSymplecticForm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) {c : ℂ} (hc : c ≠ 0) :
    IsHolomorphicSymplecticForm (fun x => c • σ x) ↔ IsHolomorphicSymplecticForm σ := by
  suffices key : ∀ (τ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) (a : ℂ), a ≠ 0 →
      IsHolomorphicSymplecticForm τ → IsHolomorphicSymplecticForm fun x => a • τ x by
    refine ⟨fun h => ?_, key σ c hc⟩
    simpa [smul_smul, inv_mul_cancel₀ hc] using key _ c⁻¹ (inv_ne_zero hc) h
  intro τ a ha h
  refine ⟨⟨fun x₀ => ?_, fun x v hv => h.1.2 x v fun w => ?_⟩, fun x => ?_⟩
  · rw [twoFormInChart_smul]
    exact (h.1.1 x₀).const_smul a
  · have := hv w
    simpa [ha] using this
  · rw [twoFormInChart_smul, extDeriv_smul, h.2 x, smul_zero]

section Scaled

/-- The plane, to carry twice the identity as its preferred chart at `0`. -/
def Scaled : Type := ℂ × ℂ

/-- The topology of the scaled plane. -/
local instance : TopologicalSpace Scaled := inferInstanceAs (TopologicalSpace (ℂ × ℂ))

/-- A vector as a point of the scaled plane. -/
def pt (z : ℂ × ℂ) : Scaled := z

/-- The vector of a point of the scaled plane. -/
def val (x : Scaled) : ℂ × ℂ := x

/-- The identity as a chart. -/
def idChart : OpenPartialHomeomorph Scaled (ℂ × ℂ) := OpenPartialHomeomorph.refl (ℂ × ℂ)

/-- Twice the identity as a chart. -/
def doubleChart : OpenPartialHomeomorph Scaled (ℂ × ℂ) :=
  (Homeomorph.smulOfNeZero (α := ℂ × ℂ) (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph

/-- The identity and twice the identity are the charts; at `0` the second is preferred. -/
local instance : ChartedSpace (ℂ × ℂ) Scaled where
  atlas := {idChart, doubleChart}
  chartAt x := if val x = 0 then doubleChart else idChart
  mem_chart_source x := by split_ifs <;> trivial
  chart_mem_atlas x := by split_ifs <;> simp

/-- The scaled plane is a complex manifold. -/
local instance : IsManifold 𝓘(ℂ, ℂ × ℂ) ω Scaled := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id
  · exact ((contDiff_id (𝕜 := ℂ)).const_smul (2 : ℂ)).contDiffOn
  · exact ((contDiff_id (𝕜 := ℂ)).const_smul (2 : ℂ)⁻¹).contDiffOn
  · exact (((contDiff_id (𝕜 := ℂ)).const_smul (2 : ℂ)⁻¹).const_smul (2 : ℂ)).contDiffOn

/-- The determinant in every preferred chart of the scaled plane is not a holomorphic form. -/
theorem not_isNondegenerateHolomorphicTwoForm_scaled :
    ¬ IsNondegenerateHolomorphicTwoForm (X := Scaled) fun _ => det2 := fun h => by
  have h1 : chartAt (ℂ × ℂ) (pt (1, 0)) = idChart :=
    if_neg fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℂ) = 0)
  have e : ∀ z : ℂ × ℂ, twoFormInChart (X := Scaled) (pt (1, 0)) (fun _ => det2) z
      ![((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ))] = if z = 0 then 4 else 1 := by
    intro z
    have hs : idChart.symm z = pt z := rfl
    have hi : idChart (pt z) = z := rfl
    by_cases hz : z = 0
    · subst hz
      have h0 : chartAt (ℂ × ℂ) (pt 0) = doubleChart := if_pos rfl
      have hc : (doubleChart ∘ idChart.symm : ℂ × ℂ → ℂ × ℂ) =
          ⇑((2 : ℂ) • ContinuousLinearMap.id ℂ (ℂ × ℂ)) := rfl
      have hf : fderiv ℂ ((2 : ℂ) • (id : ℂ × ℂ → ℂ × ℂ)) 0 =
          (2 : ℂ) • ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
        ((2 : ℂ) • ContinuousLinearMap.id ℂ (ℂ × ℂ)).hasFDerivAt.fderiv
      simp [twoFormInChart, hs, hi, h1, h0, hc, hf, det2_tuple]
      norm_num
    · have h0 : chartAt (ℂ × ℂ) (pt z) = idChart := if_neg hz
      have hc : (idChart ∘ idChart.symm : ℂ × ℂ → ℂ × ℂ) = id := rfl
      simp [twoFormInChart, hs, hi, h1, h0, hc, hz, det2_tuple]
  have hc : Continuous fun z : ℂ × ℂ => if z = 0 then (4 : ℂ) else 1 := by
    have h2 := (h.1 (pt (1, 0))).continuousOn
    rw [show (extChartAt 𝓘(ℂ, ℂ × ℂ) (pt (1, 0))).target = univ by
      rw [extChartAt_target, h1]; simp [idChart], continuousOn_univ] at h2
    rw [show (fun z : ℂ × ℂ => if z = 0 then (4 : ℂ) else 1) = fun z =>
      twoFormInChart (X := Scaled) (pt (1, 0)) (fun _ => det2) z
        ![((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ))] from funext fun z => (e z).symm]
    exact (continuous_eval_const _).comp h2
  have h0 : Filter.Tendsto (fun z : ℂ × ℂ => if z = 0 then (4 : ℂ) else 1)
      (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun w hw => (if_neg hw).symm
  have h3 := tendsto_nhds_unique
    ((hc.continuousAt (x := (0 : ℂ × ℂ))).tendsto.mono_left nhdsWithin_le_nhds) h0
  norm_num at h3

/-- A point at which the identity is the preferred chart. -/
def base : Scaled := pt (1, 0)

/-- Every chart of the scaled plane is defined everywhere. -/
theorem mem_source (x y : Scaled) : y ∈ (extChartAt 𝓘(ℂ, ℂ × ℂ) x).source := by
  rw [extChartAt_source]
  change y ∈ (if val x = 0 then doubleChart else idChart).source
  split_ifs <;> trivial

/-- Passing from the preferred coordinate at `x` to that of the identity halves vectors at `0`
and keeps them elsewhere. -/
theorem change_to_base (x y : Scaled) :
    tangentCoordChange 𝓘(ℂ, ℂ × ℂ) x base y =
      (if val x = 0 then (2 : ℂ)⁻¹ else 1) • ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  have hb : chartAt (ℂ × ℂ) base = idChart :=
    if_neg fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℂ) = 0)
  have hf : ∀ (c : ℂ) (w : ℂ × ℂ), fderiv ℂ (fun u : ℂ × ℂ => c • u) w =
      c • ContinuousLinearMap.id ℂ (ℂ × ℂ) := fun c w =>
    (c • ContinuousLinearMap.id ℂ (ℂ × ℂ)).hasFDerivAt.fderiv
  rw [tangentCoordChange_def]
  by_cases h : val x = 0
  · have hx : chartAt (ℂ × ℂ) x = doubleChart := if_pos h
    have hc : (idChart ∘ doubleChart.symm : ℂ × ℂ → ℂ × ℂ) = fun u => (2 : ℂ)⁻¹ • u := rfl
    simp [hb, hx, hc, hf, h]
  · have hx : chartAt (ℂ × ℂ) x = idChart := if_neg h
    have hc : (idChart ∘ idChart.symm : ℂ × ℂ → ℂ × ℂ) = id := rfl
    simp [hb, hx, hc, h]

/-- The form `dz₁ ∧ dz₂` of the coordinate of the identity, written at each point in the
preferred coordinate there by the transition into the identity. -/
def identityAreaForm (x : Scaled) : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  det2.compContinuousLinearMap (tangentCoordChange 𝓘(ℂ, ℂ × ℂ) x base x)

/-- In a chart the area form of the identity is that pulled back by one linear map. -/
theorem twoFormInChart_identityAreaForm (x₀ : Scaled) :
    twoFormInChart (X := Scaled) x₀ identityAreaForm = fun _ => det2.compContinuousLinearMap
      ((if val x₀ = 0 then (2 : ℂ)⁻¹ else 1) • ContinuousLinearMap.id ℂ (ℂ × ℂ)) := by
  funext z
  ext v
  rw [← change_to_base x₀ ((extChartAt 𝓘(ℂ, ℂ × ℂ) x₀).symm z)]
  exact congrArg det2 (funext fun i =>
    tangentCoordChange_comp ⟨⟨mem_source _ _, mem_source _ _⟩, mem_source _ _⟩)

/-- Example with a change of charts: the area form of one coordinate is holomorphic symplectic in
all preferred coordinates, though its coefficient in them jumps. -/
theorem isHolomorphicSymplecticForm_identityAreaForm :
    IsHolomorphicSymplecticForm (X := Scaled) identityAreaForm := by
  refine ⟨⟨fun x₀ => ?_, fun x (v : ℂ × ℂ) hv => ?_⟩, fun x => ?_⟩
  · rw [twoFormInChart_identityAreaForm]
    exact contDiffOn_const
  · have hv' : ∀ w : ℂ × ℂ, identityAreaForm x ![v, w] = 0 := hv
    have h1 := hv' ((0 : ℂ), (1 : ℂ))
    have h2 := hv' ((1 : ℂ), (0 : ℂ))
    rw [identityAreaForm, change_to_base] at h1 h2
    simp [det2_tuple] at h1 h2
    split_ifs at h1 h2 <;> simp at h1 h2 <;> exact Prod.ext h1 h2
  · rw [twoFormInChart_identityAreaForm]
    ext v
    simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

end Scaled

end

end Manifold.HolomorphicSymplecticFormSanity
