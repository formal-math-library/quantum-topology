/-
A primitive of the first Pontryagin form in a complex frame.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicPeriods
import Canon.Lemmas.Gauge.ChernSimons.Primitive
import Canon.Lemmas.Manifold.ChernWeil.ComplexFrame
import Canon.Lemmas.Manifold.ChernWeil.TraceForm

/-!
# The first Pontryagin form in a complex frame

Let a real vector bundle have a connection whose forms have trace zero.  Where the complexification
has a frame of determinant one, the Chern–Simons form of the connection in this frame is, up to a
factor, a primitive of the first Pontryagin form.

## Main results

* `ChernWeil.FrameForms.exists_primitive_of_frame`: the primitive.
-/

open Bundle Module Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*}
  {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin n)) ι}

namespace FrameForms

/-- The trace of a product of endomorphisms can be taken in a frame. -/
theorem trace_complexMatrix_endInFrame {x : M} {i : ι} (hi : x ∈ Z.baseSet i)
    (L L' : Z.Fiber x →L[ℝ] Z.Fiber x) :
    (complexMatrix n (endInFrame i L) * complexMatrix n (endInFrame i L')).trace =
      (LinearMap.trace ℝ (Z.Fiber x) (L * L' : Z.Fiber x →L[ℝ] Z.Fiber x) : ℂ) := by
  have h1 (w : EuclideanSpace ℝ (Fin n)) :
      Z.coordChange i (Z.indexAt x) x (Z.coordChange (Z.indexAt x) i x w) = w :=
    (Z.coordChange_comp _ i _ x ⟨⟨Z.mem_baseSet_at x, hi⟩, Z.mem_baseSet_at x⟩ w).trans
      (Z.coordChange_self _ x (Z.mem_baseSet_at x) w)
  let a : Z.Fiber x →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (Z.coordChange (Z.indexAt x) i x).toLinearMap
  let b : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Z.Fiber x := (Z.coordChange i (Z.indexAt x) x).toLinearMap
  let l : Z.Fiber x →ₗ[ℝ] Z.Fiber x := (L * L' : Z.Fiber x →L[ℝ] Z.Fiber x)
  have h2 : ((endInFrame i L * endInFrame i L' :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = a ∘ₗ (l ∘ₗ b) :=
    LinearMap.ext fun w => congrArg (fun w' => a (L w')) (h1 (L' (b w)))
  have h3 : (l ∘ₗ b) ∘ₗ a = l := LinearMap.ext fun w => congrArg l (h1 w)
  have : Module.Finite ℝ (Z.Fiber x) := inferInstanceAs (Module.Finite ℝ (EuclideanSpace ℝ (Fin n)))
  have : Module.Free ℝ (Z.Fiber x) := inferInstanceAs (Module.Free ℝ (EuclideanSpace ℝ (Fin n)))
  rw [← map_mul, trace_complexMatrix, h2, LinearMap.trace_comp_comm', h3]

variable [FiniteDimensional ℝ E] (A : FrameForms I Z) [Z.IsContMDiff I ∞] [T2Space M]
  [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {B : Type*} [TopologicalSpace B] [ChartedSpace H' B]
  [IsManifold J ∞ B] {j : B → M} {T : ι → B → Matrix (Fin n) (Fin n) ℂ}

/-- **A primitive of the first Pontryagin form in a complex frame** is the Chern–Simons form of the
connection in this frame, up to a factor. -/
theorem exists_primitive_of_frame (htr : ∀ i, ∀ x ∈ Z.baseSet i, ∀ v : TangentSpace I x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (A.form i x v) = 0)
    (hj : ContMDiff J I ∞ j) (hT : IsComplexFrame J Z j T)
    {κ : Type*} [Fintype κ] {η : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : A.connection.IsRealChernWeilForm (MvPolynomial.C (-(1 / (8 * Real.pi ^ 2))) *
      ∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i) : MvPolynomial (κ × κ) ℝ) η) :
    ∃ θ : Gauge.Connection J B (Gauge.specialLinearMker n),
      (∀ i y, j y ∈ Z.baseSet i → ∀ v : TangentSpace J y,
        θ y ![v] = A.complexFrameForm j T i y v) ∧
      Manifold.extDeriv J ((-(1 / (8 * Real.pi ^ 2)) : ℝ) •
        θ.csFormOf (Complex.reCLM.comp (Gauge.traceCLM n)) (2 / 3)) =
          Manifold.pullback J I j (η 4) := by
  obtain ⟨K, hK⟩ := exists_isCurvature (CovariantDerivative.hasLeibniz A.connection)
    A.contMDiff_connection
  obtain ⟨θ, hθ⟩ := A.exists_connection_of_frame htr hj hT hK
  refine ⟨θ, fun i y hi => (hθ i y hi).1, ?_⟩
  have hτ (X Y : Matrix (Fin n) (Fin n) ℂ) : Complex.reCLM.comp (Gauge.traceCLM n) (X * Y) =
      Complex.reCLM.comp (Gauge.traceCLM n) (Y * X) :=
    congrArg Complex.re (Gauge.traceCLM_mul_comm X Y)
  rw [Manifold.extDeriv_smul]
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨i, hi⟩ : ∃ i, j y ∈ Z.baseSet i := ⟨_, Z.mem_baseSet_at (j y)⟩
  have hv : v = ![v 0, v 1, v 2, v 3] := by
    ext k
    fin_cases k <;> rfl
  have h1 (a b c d : TangentSpace J y) : Complex.reCLM.comp (Gauge.traceCLM n)
      (θ.curvature y ![a, b] * θ.curvature y ![c, d]) = LinearMap.trace ℝ (Z.Fiber (j y))
        (K (j y) ![mfderiv J I j y a, mfderiv J I j y b] *
          K (j y) ![mfderiv J I j y c, mfderiv J I j y d] :
            Z.Fiber (j y) →L[ℝ] Z.Fiber (j y)) := by
    have hdet : T i y * (T i y).adjugate = 1 := by
      rw [Matrix.mul_adjugate, hT.det_eq_one i y hi, one_smul]
    have h (X Y : Matrix (Fin n) (Fin n) ℂ) : ((T i y).adjugate * X * T i y *
        ((T i y).adjugate * Y * T i y)).trace = (X * Y).trace := by
      have h : (T i y).adjugate * X * T i y * ((T i y).adjugate * Y * T i y) =
          (T i y).adjugate * (X * Y) * T i y := by
        linear_combination (norm := noncomm_ring) (T i y).adjugate * X * hdet * Y * T i y
      rw [h, Matrix.trace_mul_comm, ← mul_assoc, hdet, one_mul]
    rw [(hθ i y hi).2, (hθ i y hi).2]
    exact congrArg Complex.re ((h _ _).trans (trace_complexMatrix_endInFrame hi _ _))
  have h2 := Gauge.Connection.extDeriv_csFormOf hτ θ y (v 0) (v 1) (v 2) (v 3)
  have h3 := hη.trace_apply hK (j y) fun k => mfderiv J I j y (v k)
  rw [← hv, h1, h1, h1] at h2
  refine (congrArg ((-(1 / (8 * Real.pi ^ 2)) : ℝ) • ·) h2).trans (Eq.trans ?_ h3.symm)
  rw [smul_smul, smul_eq_mul]
  congr 1
  ring

end FrameForms

end ChernWeil

end
