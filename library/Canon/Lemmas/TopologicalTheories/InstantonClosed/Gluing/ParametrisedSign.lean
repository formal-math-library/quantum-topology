/-
Signs of solutions of a family of equations: the parameter is an unknown of the border.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ExceptionalSolutions
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterPad
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSign

/-!
# Signs along a family of equations

The linearisation in a parameter and the path is the extended map of the linearisation in the path
by a border with one unknown, whose vector is the derivative of the field with the opposite sign.
One trivial unknown with its own equation is put before it, so that the number of vectors is even
as the signs of paths ask.  An exceptional solution is signed by this border with no further
equation, and a point of a one-dimensional family along a vector of the kernel by the one with an
equation positive on that vector.

* `FarTopology.InstantonClosed.parameterBorder`: the border of the parameter.
* `FarTopology.InstantonClosed.extend_parameterBorder`: it gives the parametrised linearisation.
* `FarTopology.InstantonClosed.IsExceptionalSign`: the sign of an exceptional solution.
* `FarTopology.InstantonClosed.IsParameterSign`: the sign along a vector of the kernel.
* `FarTopology.InstantonClosed.isParameterSign_of_rigid`: at a rigid solution the increasing
  parameter has the sign of the solution.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The border of the parameter: a trivial unknown with its equation, then one unknown with the
vector `col`, and the functions `Q` with their coefficients of the parameter. -/
def parameterBorder {n : ℕ} (col : PairPath M) (Q : PairPath M → Fin n → ℝ) (m : Fin n → ℝ) :
    Border (PairPath M) (PairPath M) :=
  ⟨2, n + 1, ![0, col], fun u => Fin.cons 0 (Q u),
    Matrix.of (Fin.cons ![1, 0] fun i => ![0, m i])⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The extended map of the border of the parameter. -/
theorem extend_parameterBorder_apply (D : PairPath M → PairPath M) {n : ℕ} (col : PairPath M)
    (Q : PairPath M → Fin n → ℝ) (m : Fin n → ℝ) (u : PairPath M) (p : Fin 2 → ℝ) :
    Border.extend D (parameterBorder col Q m).ψ (parameterBorder col Q m).Q
        (parameterBorder col Q m).M (u, p) =
      (D u + p 1 • col, Fin.cons (p 0) fun i => Q u i + m i * p 1) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · show D u + ∑ j : Fin 2, p j • ![0, col] j = _
    simp [Fin.sum_univ_two]
  · show (Fin.cons 0 (Q u) : Fin (n + 1) → ℝ) i +
      ∑ j : Fin 2, (Matrix.of (Fin.cons ![1, 0] fun i => ![0, m i]) :
        Matrix (Fin (n + 1)) (Fin 2) ℝ) i j * p j = _
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.sum_univ_two]

variable [MeasurableSpace M] [BorelSpace M]

variable (e) in
/-- The vector of the parameter: the derivative of the field in the parameter with the opposite
sign. -/
def parameterColumn (F : ℝ → ℝ → OrientedFrame o) (G : ℝ → ℝ → Form M → Form M) (r : ℝ)
    (A : ℝ → Form M) : PairPath M :=
  fun t => -((0, fun a x => deriv (fun s => pathField e (F s) (G s) t (A t) a x) r) : Pair M)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Without deformation the operator of a path of operators at the path is its linearisation. -/
theorem pathOperator_pathOperatorAt_zero (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M)
    (A : ℝ → Form M) :
    pathOperator (fun t => pathOperatorAt e F G t (A t)) (fun _ => 0) =
      pathLinearization e F G A := by
  funext u t
  simp [pathOperator, deformedOperator, pathLinearization, sub_eq_add_neg]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The parametrised linearisation is the extended map of the border of the parameter.** -/
theorem extend_parameterBorder (F : ℝ → ℝ → OrientedFrame o) (G : ℝ → ℝ → Form M → Form M)
    (r : ℝ) (A : ℝ → Form M) {n : ℕ} (Q : PairPath M → Fin n → ℝ) (m : Fin n → ℝ) (τ p : ℝ)
    (u : PairPath M) :
    Border.extend (pathLinearization e (F r) (G r) A)
        (parameterBorder (parameterColumn e F G r A) Q m).ψ
        (parameterBorder (parameterColumn e F G r A) Q m).Q
        (parameterBorder (parameterColumn e F G r A) Q m).M (u, ![p, τ]) =
      (parametrisedLinearization e F G r A τ u, Fin.cons p fun i => Q u i + m i * τ) := by
  rw [extend_parameterBorder_apply]
  refine Prod.ext (funext fun t => ?_) rfl
  simp [parametrisedLinearization, parameterColumn, sub_eq_add_neg]

variable {P : PerturbationFamily e} {π : P.Element} {e' : OrientedFrame o}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The sign of an exceptional solution: that of the border of the parameter. -/
def IsExceptionalSign (H : Homotopy P π P' π') (K : Homotopy P' π' P π) (T : ℝ)
    (c : ℝ → ℝ → ℕ → ℝ) (F : ℝ → ℝ → OrientedFrame o) (d : OrientationData P π)
    (a b : IrreducibleCriticalClass P π) (p : ℝ × (ℝ → Form M)) (σ : ℤ) : Prop :=
  p ∈ exceptionalSolutions H K T c F d a b ∧ ∃ g ∈ gaugeGroup M,
    IsPathSolution e (F p.1) (contractionGradient H K T c p.1) (d.rep a)
        (gaugeTransform e g (d.rep b)) p.2 ∧
      IsPathSign e (fun t => pathOperatorAt e (F p.1) (contractionGradient H K T c p.1) t (p.2 t))
        (parameterBorder (n := 0)
          (parameterColumn e F (contractionGradient H K T c) p.1 p.2) (fun _ i => i.elim0)
          Fin.elim0)
        (d.framing a) ((d.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)) σ

variable (e) in
/-- The sign along the vector `(τ₀, v)` of a path of operators `L` with the vector `col` of the
parameter: that of a framing by one equation which is positive on the vector. -/
def IsParameterSign (L : ℝ → Pair M → Pair M) (col : PairPath M)
    (fα fβ : Border (PairPath M) (PairPath M)) (τ₀ : ℝ) (v : PairPath M) (σ : ℤ) : Prop :=
  ∃ (Q : PairPath M → Fin 1 → ℝ) (m : Fin 1 → ℝ), IsPathFraming e L (parameterBorder col Q m) ∧
    0 < Q v 0 + m 0 * τ₀ ∧ IsPathSign e L (parameterBorder col Q m) fα fβ σ

omit [MeasurableSpace M] [BorelSpace M] in
/-- **At a rigid solution the increasing parameter has the sign of the solution.** -/
theorem isParameterSign_of_rigid [Nonempty M] {L : ℝ → Pair M → Pair M} {col : PairPath M}
    {fα fβ b : Border (PairPath M) (PairPath M)} (h : IsSwitchable e L fα fβ)
    (hcol : col ∈ orientationSubmodule e) (hm : b.m = 0) (hn : b.n = 0)
    (hb : IsPathFraming e L b) {s : ℤ} (hs : IsPathSign e L b fα fβ s) :
    IsParameterSign e L col fα fβ 1 0 s := by
  have hD : ∀ f ∈ orientationSubmodule e,
      ∃! u, u ∈ orientationSubmodule e ∧ pathOperator L (fun _ => 0) u = f :=
    fun f hf => existsUnique_of_level_zero hm hn hb.2 hf
  have hψ : ∀ j, ![0, col] j ∈ orientationSubmodule e := Fin.forall_fin_two.2
    ⟨(orientationSubmodule e).zero_mem, hcol⟩
  have hQ : (fun _ : PairPath M => (0 : ℝ)) ∈ evalForms M :=
    ⟨(0, Classical.arbitrary M), 0, funext fun u => by simp⟩
  have heq : parameterBorder col (fun _ _ => 0) (fun _ : Fin 1 => 1) =
      ⟨2, 2, ![0, col], fun _ _ => 0, 1⟩ := by
    simp only [parameterBorder]
    congr 4
    · funext u i; fin_cases i <;> rfl
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hfr : IsPathFraming e L (parameterBorder col (fun _ _ => 0) fun _ : Fin 1 => 1) :=
    heq ▸ ⟨even_two, isFraming_fixedUnknowns hD hQ hψ⟩
  obtain ⟨s', -, hs'⟩ := h.exists_isPathSign hfr
  refine ⟨_, _, hfr, by simp, ?_⟩
  have h1 := h.eq_relSign_mul hb hfr hs hs'
  rw [heq, relSign_fixedUnknowns hD (by simpa using h.linear.map_zero) hQ hψ hm hn hb.2,
    one_mul] at h1
  exact h1 ▸ hs'

end FarTopology.InstantonClosed

end
