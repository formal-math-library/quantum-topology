import Canon.Other.Proofs.Manifold.GaugeTransformation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Laws of the gauge action

The differential of matrix-valued functions obeys the product rule, so gauge transformations act,
gauge equivalence is an equivalence relation, connections are carried to connections and the
covariant differential is equivariant.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {f g h : M → Matrix (Fin n) (Fin n) ℂ} {x : M}

/-- The entries of the differential are the differentials of the entries. -/
theorem matrixDifferential_apply (f : M → Matrix (Fin n) (Fin n) ℂ) (x : M)
    (v : TangentSpace I x) (i j : Fin n) :
    matrixDifferential I f x v i j = mfderiv I 𝓘(ℝ, ℂ) (fun y ↦ f y i j) x v :=
  rfl

/-- A constant function has differential zero. -/
@[simp]
theorem matrixDifferential_const (c : Matrix (Fin n) (Fin n) ℂ) :
    matrixDifferential I (fun _ : M ↦ c) x = 0 := by
  ext v i j
  simp [matrixDifferential_apply]
  rfl

/-- The product rule for the differential of matrix-valued functions. -/
theorem matrixDifferential_mul
    (hf : ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ f y i j) x)
    (hg : ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ g y i j) x) (v : TangentSpace I x) :
    matrixDifferential I (fun y ↦ f y * g y) x v =
      matrixDifferential I f x v * g x + f x * matrixDifferential I g x v := by
  ext i j
  have hsum := HasMFDerivAt.sum (t := (Finset.univ : Finset (Fin n)))
    (f := fun k y ↦ f y i k * g y k j)
    fun k _ ↦ ((hf i k).hasMFDerivAt.mul (hg k j).hasMFDerivAt)
  have e : (fun y ↦ (f y * g y) i j) = ∑ k, fun y ↦ f y i k * g y k j := by
    funext y
    simp [Matrix.mul_apply]
  let F : Fin n → E →L[ℝ] ℂ := fun k ↦ mfderiv I 𝓘(ℝ, ℂ) (fun y ↦ f y i k) x
  let G : Fin n → E →L[ℝ] ℂ := fun k ↦ mfderiv I 𝓘(ℝ, ℂ) (fun y ↦ g y k j) x
  let w : E := v
  show matrixDifferential I (fun y ↦ f y * g y) x v i j =
    (∑ k, F k w * g x k j) + ∑ k, f x i k * G k w
  have h := hsum.mfderiv
  rw [← e] at h
  refine Eq.trans (b := (∑ k, (f x i k • G k + g x k j • F k)) w) (congrArg (fun L ↦ L v) h :) ?_
  rw [← Finset.sum_add_distrib]
  simp [mul_comm, add_comm]

/-- The differential of the conjugate transpose is the conjugate transpose of the differential. -/
theorem matrixDifferential_conjTranspose
    (hf : ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ f y i j) x) (v : TangentSpace I x) :
    matrixDifferential I (fun y ↦ (f y)ᴴ) x v = (matrixDifferential I f x v)ᴴ := by
  ext i j
  have h := ((Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt (x := f x j i)).comp x
    (hf j i).hasMFDerivAt).mfderiv
  rw [matrixDifferential_apply]
  exact (congrArg (fun L ↦ L v) h :)

/-- The differential of an entrywise smooth function has a product rule everywhere. -/
theorem matrixDifferential_mul' (hf : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ f y i j)
    (hg : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ g y i j) (x : M) (v : TangentSpace I x) :
    matrixDifferential I (fun y ↦ f y * g y) x v =
      matrixDifferential I f x v * g x + f x * matrixDifferential I g x v :=
  matrixDifferential_mul (fun i j ↦ (hf i j).mdifferentiableAt (by simp))
    (fun i j ↦ (hg i j).mdifferentiableAt (by simp)) v

/-- Products of entrywise smooth functions are entrywise smooth. -/
theorem contMDiff_entry_mul (hf : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ f y i j)
    (hg : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ g y i j) (i j : Fin n) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ (f y * g y) i j := by
  simp only [Matrix.mul_apply]
  exact contMDiff_finsetSum fun k _ ↦
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp ((hf i k).prodMk_space (hg k j))

/-- The conjugate transpose of an entrywise smooth function is entrywise smooth. -/
theorem contMDiff_entry_conjTranspose (hf : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ f y i j)
    (i j : Fin n) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ (f y)ᴴ i j :=
  Complex.conjCLE.toContinuousLinearMap.contMDiff.comp (hf j i)

theorem gaugeTransform_apply (g : M → Matrix (Fin n) (Fin n) ℂ) (A : MatrixOneForm I M n) (x : M)
    (v : TangentSpace I x) :
    gaugeTransform g A x v =
      (g x)ᴴ * (A x v * g x + matrixDifferential I g x v) :=
  rfl

theorem covariantDifferential_apply (A : MatrixOneForm I M n)
    (f : M → Matrix (Fin n) (Fin n) ℂ) (x : M) (v : TangentSpace I x) :
    covariantDifferential A f x v =
      matrixDifferential I f x v + (A x v * f x - f x * A x v) := by
  simp [covariantDifferential, add_sub_assoc]

/-- The gauge transformation `1` does nothing. -/
@[simp]
theorem gaugeTransform_one (A : MatrixOneForm I M n) : gaugeTransform (fun _ ↦ 1) A = A := by
  funext x
  ext v : 1
  simp [gaugeTransform_apply]

variable [IsManifold I ∞ M]

namespace IsGaugeTransformation

theorem conjTranspose_mul (hg : IsGaugeTransformation I g) (x : M) : (g x)ᴴ * g x = 1 :=
  mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hg.mem x)).1

theorem mul_conjTranspose (hg : IsGaugeTransformation I g) (x : M) : g x * (g x)ᴴ = 1 :=
  mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (hg.mem x)).1

theorem one : IsGaugeTransformation I (fun _ : M ↦ (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  ⟨fun _ ↦ one_mem _, fun _ _ ↦ contMDiff_const⟩

theorem mul (hg : IsGaugeTransformation I g) (hh : IsGaugeTransformation I h) :
    IsGaugeTransformation I fun x ↦ g x * h x :=
  ⟨fun x ↦ mul_mem (hg.mem x) (hh.mem x), contMDiff_entry_mul hg.smooth hh.smooth⟩

theorem conjTranspose (hg : IsGaugeTransformation I g) :
    IsGaugeTransformation I fun x ↦ (g x)ᴴ := by
  refine ⟨fun x ↦ ?_, contMDiff_entry_conjTranspose hg.smooth⟩
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 (hg.mem x)
  exact mem_specialUnitaryGroup_iff.2 ⟨Unitary.star_mem hu, by simp [det_conjTranspose, hd]⟩

/-- The differential of a gauge transformation satisfies `d(g⁻¹) g + g⁻¹ dg = 0`. -/
theorem differential_conjTranspose_mul (hg : IsGaugeTransformation I g) (x : M)
    (v : TangentSpace I x) :
    (matrixDifferential I g x v)ᴴ * g x + (g x)ᴴ * matrixDifferential I g x v = 0 := by
  have h := matrixDifferential_mul' (contMDiff_entry_conjTranspose hg.smooth) hg.smooth x v
  rw [matrixDifferential_conjTranspose fun i j ↦ (hg.smooth i j).mdifferentiableAt (by simp)] at h
  rw [← h, show (fun y ↦ (g y)ᴴ * g y) = fun _ ↦ 1 from funext hg.conjTranspose_mul]
  simp

end IsGaugeTransformation

/-- Gauge transformations act: `(g h) · A = h · (g · A)`. -/
theorem gaugeTransform_mul (hg : IsGaugeTransformation I g) (hh : IsGaugeTransformation I h)
    (A : MatrixOneForm I M n) :
    gaugeTransform (fun x ↦ g x * h x) A = gaugeTransform h (gaugeTransform g A) := by
  funext x
  ext v : 1
  have e : (g x)ᴴ * (g x * matrixDifferential I h x v) = matrixDifferential I h x v := by
    rw [← mul_assoc, hg.conjTranspose_mul, one_mul]
  simp only [gaugeTransform_apply, matrixDifferential_mul' hg.smooth hh.smooth,
    conjTranspose_mul, mul_add, add_mul, mul_assoc, e]
  abel

namespace IsGaugeEquivalent

variable {A B C : MatrixOneForm I M n}

theorem refl (A : MatrixOneForm I M n) : IsGaugeEquivalent A A :=
  ⟨_, .one, gaugeTransform_one A⟩

theorem symm (h : IsGaugeEquivalent A B) : IsGaugeEquivalent B A := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨_, hg.conjTranspose, by
    rw [← gaugeTransform_mul hg hg.conjTranspose]
    simp [hg.mul_conjTranspose]⟩

theorem trans (h : IsGaugeEquivalent A B) (h' : IsGaugeEquivalent B C) :
    IsGaugeEquivalent A C := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨k, hk, rfl⟩ := h'
  exact ⟨_, hg.mul hk, gaugeTransform_mul hg hk A⟩

end IsGaugeEquivalent

/-- The covariant differential is equivariant: `d_{g · A} (g⁻¹ f g) = g⁻¹ (d_A f) g`. -/
theorem covariantDifferential_gaugeTransform (hg : IsGaugeTransformation I g)
    (hf : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ f y i j) (A : MatrixOneForm I M n) (x : M)
    (v : TangentSpace I x) :
    covariantDifferential (gaugeTransform g A) (fun y ↦ (g y)ᴴ * f y * g y) x v =
      (g x)ᴴ * covariantDifferential A f x v * g x := by
  have hd : (matrixDifferential I g x v)ᴴ = -((g x)ᴴ * matrixDifferential I g x v * (g x)ᴴ) := by
    have h := congrArg (· * (g x)ᴴ)
      (eq_neg_of_add_eq_zero_left (hg.differential_conjTranspose_mul x v))
    simpa [mul_assoc, hg.mul_conjTranspose] using h
  simp only [covariantDifferential_apply, gaugeTransform_apply,
    matrixDifferential_mul' (contMDiff_entry_mul (contMDiff_entry_conjTranspose hg.smooth) hf)
      hg.smooth,
    matrixDifferential_mul' (contMDiff_entry_conjTranspose hg.smooth) hf,
    matrixDifferential_conjTranspose fun i j ↦ (hg.smooth i j).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0),
    hd]
  have e : ∀ X : Matrix (Fin n) (Fin n) ℂ, g x * ((g x)ᴴ * X) = X := fun X ↦ by
    rw [← mul_assoc, hg.mul_conjTranspose, one_mul]
  simp only [neg_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e]
  abel

/-- The determinant has the trace as its derivative at the identity. -/
theorem fderiv_det_one (X : Fin n → Fin n → ℂ) :
    fderiv ℝ (fun Y : Fin n → Fin n → ℂ ↦ Matrix.det (Matrix.of Y)) (fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j) X =
      Matrix.trace (Matrix.of X) := by
  set D : (Fin n → Fin n → ℂ) → ℂ := fun Y ↦ Matrix.det (Matrix.of Y)
  set o : Fin n → Fin n → ℂ := fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j
  have hD : DifferentiableAt ℝ D o := by
    simp only [D, Matrix.det_apply', Matrix.of_apply]
    fun_prop
  have hline : HasDerivAt (fun r : ℝ ↦ o + r • X) X 0 := by
    simpa using HasDerivAt.const_add o (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) X)
  have h1 : HasDerivAt (fun r : ℝ ↦ D (o + r • X)) (fderiv ℝ D o X) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hD.hasFDerivAt hline (by simp)
  set P := (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • (Matrix.of X).map Polynomial.C)).divX.divX
  have e : ∀ r : ℝ, D (o + r • X) =
      (1 : ℂ) + Matrix.trace (Matrix.of X) * r + P.eval (r : ℂ) * (r : ℂ) ^ 2 := fun r ↦ by
    rw [← Matrix.det_one_add_smul]
    congr 1
  have hid : HasDerivAt (fun z : ℂ ↦ 1 + Matrix.trace (Matrix.of X) * z + P.eval z * z ^ 2)
      (Matrix.trace (Matrix.of X)) ((0 : ℝ) : ℂ) := by
    have h := HasDerivAt.add (HasDerivAt.const_add 1
      (HasDerivAt.const_mul (Matrix.trace (Matrix.of X)) (hasDerivAt_id ((0 : ℝ) : ℂ))))
      (HasDerivAt.mul (P.hasDerivAt _) (hasDerivAt_pow 2 ((0 : ℝ) : ℂ)))
    simpa [Pi.add_def, Pi.mul_def] using h
  have h2 : HasDerivAt (fun r : ℝ ↦ D (o + r • X)) (Matrix.trace (Matrix.of X)) 0 := by
    simpa only [← e] using HasDerivAt.comp_ofReal hid
  exact h1.unique h2

omit [IsManifold I ∞ M] in
/-- Where a map takes values in `SU(n)`, `g⁻¹ dg` has trace zero. -/
theorem trace_conjTranspose_mul_matrixDifferential
    (hg : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ g y i j) x)
    (hmem : ∀ᶠ y in nhds x, g y ∈ specialUnitaryGroup (Fin n) ℂ) (v : TangentSpace I x) :
    Matrix.trace ((g x)ᴴ * matrixDifferential I g x v) = 0 := by
  set k : M → Matrix (Fin n) (Fin n) ℂ := fun y ↦ (g x)ᴴ * g y with hkdef
  have hk : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ k y i j) x := fun i j ↦ by
    simp only [hkdef, Matrix.mul_apply]
    exact contMDiffAt_finsetSum fun l _ ↦ (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp
      x (contMDiffAt_const.prodMk_space (hg l j))
  let K : M → Fin n → Fin n → ℂ := fun y i j ↦ k y i j
  have hK : ContMDiffAt I 𝓘(ℝ, Fin n → Fin n → ℂ) ∞ K x :=
    contMDiffAt_pi_space.2 fun i ↦ contMDiffAt_pi_space.2 fun j ↦ hk i j
  have hKd := (hK.mdifferentiableAt (by simp)).hasMFDerivAt
  have hx : K x = fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
    funext₂ fun i j ↦ congrFun₂
      (mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hmem.self_of_nhds).1) i j
  have hD : DifferentiableAt ℝ (fun Y : Fin n → Fin n → ℂ ↦ Matrix.det (Matrix.of Y)) (K x) := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    fun_prop
  have hconst : (fun Y : Fin n → Fin n → ℂ ↦ Matrix.det (Matrix.of Y)) ∘ K =ᶠ[nhds x]
      fun _ ↦ 1 := by
    filter_upwards [hmem] with y hy
    show Matrix.det ((g x)ᴴ * g y) = 1
    rw [det_mul, det_conjTranspose, (mem_specialUnitaryGroup_iff.1 hmem.self_of_nhds).2,
      (mem_specialUnitaryGroup_iff.1 hy).2]
    simp
  have hcomp := (hD.hasFDerivAt.hasMFDerivAt.comp x hKd).mfderiv
  rw [hconst.mfderiv_eq, mfderiv_const, hx] at hcomp
  let w : E := v
  let X : Fin n → Fin n → ℂ := mfderiv I 𝓘(ℝ, Fin n → Fin n → ℂ) K x w
  have h0 : Matrix.trace (Matrix.of X) = 0 := by
    rw [← fderiv_det_one]
    exact (congrArg (fun L ↦ L v) hcomp :).symm
  have hX : Matrix.of X = matrixDifferential I k x v := by
    ext i j
    have := ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℂ) i)).hasMFDerivAt
        (x := K x)).comp x hKd).mfderiv
    exact (congrArg (fun L ↦ L v) this :).symm
  rw [hX, hkdef, matrixDifferential_mul
    (f := fun _ ↦ (g x)ᴴ) (fun _ _ ↦ mdifferentiableAt_const)
    fun i j ↦ (hg i j).mdifferentiableAt (by simp)] at h0
  simpa using h0

/-- For a gauge transformation `g⁻¹ dg` has trace zero. -/
theorem IsGaugeTransformation.trace_conjTranspose_mul_differential
    (hg : IsGaugeTransformation I g) (x : M) (v : TangentSpace I x) :
    Matrix.trace ((g x)ᴴ * matrixDifferential I g x v) = 0 :=
  trace_conjTranspose_mul_matrixDifferential
    (fun i j ↦ hg.smooth i j x) (.of_forall hg.mem) v

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- The zero form is a connection. -/
theorem isSUConnection_zero : IsSUConnection (0 : MatrixOneForm I M n) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ _ ↦ contDiffOn_const (c := (0 : ℂ))⟩

/-- A gauge transformation carries connections to connections. -/
theorem IsGaugeTransformation.isSUConnection_gaugeTransform [I.Boundaryless] (hg : IsGaugeTransformation I g)
    {A : MatrixOneForm I M n} (hA : IsSUConnection A) : IsSUConnection (gaugeTransform g A) := by
  refine ⟨fun x v ↦ ?_, fun x v ↦ ?_, fun x v i j ↦ ?_⟩
  · have hd := eq_neg_of_add_eq_zero_left (hg.differential_conjTranspose_mul x v)
    simp only [gaugeTransform_apply, mul_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.conjTranspose_eq_neg, hd, mul_neg, neg_mul, mul_assoc,
      neg_add_rev]
    abel
  · rw [gaugeTransform_apply, mul_add, Matrix.trace_add, hg.trace_conjTranspose_mul_differential,
      add_zero, ← mul_assoc, Matrix.trace_mul_cycle, hg.mul_conjTranspose, one_mul,
      hA.trace_eq_zero]
  · set φ := (extChartAt I x).symm with hφ
    have hop : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
    have hgφ : ∀ a b, ContDiffOn ℝ ∞ (fun y ↦ g (φ y) a b) (extChartAt I x).target := fun a b ↦
      ((hg.smooth a b).comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
    have hdg : ∀ y ∈ (extChartAt I x).target, ∀ a b,
        matrixDifferential I g (φ y) (mfderiv 𝓘(ℝ, E) I φ y v) a b =
          fderiv ℝ (fun z ↦ g (φ z) a b) y v := fun y hy a b ↦ by
      have hφd := ((contMDiffOn_extChartAt_symm x).contMDiffAt (hop.mem_nhds hy)).mdifferentiableAt
        (n := ∞) (by simp)
      have hc := mfderiv_comp y ((hg.smooth a b (φ y)).mdifferentiableAt (by simp)) hφd
      rw [mfderiv_eq_fderiv] at hc
      exact (congrArg (fun L ↦ L v) hc :).symm
    have hc : ∀ a b, ContDiffOn ℝ ∞ (fun y ↦ (starRingEnd ℂ) (g (φ y) b a))
        (extChartAt I x).target := fun a b ↦
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hgφ b a)
    refine ContDiffOn.congr (f := fun y ↦ ∑ b, (starRingEnd ℂ) (g (φ y) b i) *
      ((∑ c, A.pullback φ y v b c * g (φ y) c j) + fderiv ℝ (fun z ↦ g (φ z) b j) y v)) ?_
      fun y hy ↦ ?_
    · exact ContDiffOn.sum fun b _ ↦ (hc i b).mul ((ContDiffOn.sum fun c _ ↦
        (hA.contDiffOn x v b c).mul (hgφ c j)).add
          ((ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn
            ((hgφ b j).fderiv_of_isOpen hop (by simp))))
    · simp only [← hdg y hy]
      simp [MatrixOneForm.pullback, gaugeTransform_apply, Matrix.mul_apply, Matrix.add_apply, hφ]

/-- Irreducibility is invariant under gauge transformations. -/
theorem IsGaugeTransformation.isIrreducibleConnection [I.Boundaryless] (hg : IsGaugeTransformation I g)
    {A : MatrixOneForm I M n} (hA : IsIrreducibleConnection A) :
    IsIrreducibleConnection (gaugeTransform g A) := by
  refine ⟨hg.isSUConnection_gaugeTransform hA.1, fun f hf hd ↦ ?_⟩
  set k : M → Matrix (Fin n) (Fin n) ℂ := fun y ↦ g y * f y * (g y)ᴴ with hk
  have hks : IsSUSection I k := by
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, contMDiff_entry_mul (contMDiff_entry_mul hg.smooth hf.smooth)
      (contMDiff_entry_conjTranspose hg.smooth)⟩
    · simp [hk, hf.conjTranspose_eq_neg, mul_assoc]
    · rw [hk, Matrix.trace_mul_cycle, hg.conjTranspose_mul, one_mul, hf.trace_eq_zero]
  have hfk : (fun y ↦ (g y)ᴴ * k y * g y) = f := funext fun y ↦ by
    simp only [hk, mul_assoc, hg.conjTranspose_mul, mul_one]
    rw [← mul_assoc, hg.conjTranspose_mul, one_mul]
  have hk0 : k = 0 := hA.2 k hks <| funext fun x ↦ LinearMap.ext fun v ↦ by
    have h := covariantDifferential_gaugeTransform hg hks.smooth A x v
    rw [hfk, hd] at h
    have h' := congrArg (fun X ↦ g x * X * (g x)ᴴ) h.symm
    simpa [mul_assoc, hg.mul_conjTranspose, ← mul_assoc (g x) ((g x)ᴴ)] using h'
  rw [← hfk, hk0]
  funext y
  simp

end Canon

end
