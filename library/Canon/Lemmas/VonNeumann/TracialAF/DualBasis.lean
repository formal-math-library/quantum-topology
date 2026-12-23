import Canon.Lemmas.VonNeumann.TracialAF.QuasiBasis

/-!
# Dual bases of the dense algebras

In a tracial datum `D`, let `B_N ≤ B_M` be `*`-subalgebras of the algebra, with von Neumann
algebras `N ≤ M`, let `e` be a trace-preserving conditional expectation of `B_M` onto `B_N`, and
let `q`, `p` be finite families of `B_M` with `∑ a, q a * e (star (p a) * x) = x` on `B_M`. With
`E` the trace-preserving conditional expectation onto `N`:

* the expansion holds on `M`: `∑ a, rep (q a) * E (star (rep (p a)) * y) = y`
  (`TracialData.sum_rep_mul_traceExpectation_of_dualBasis`);
* if `N` is a factor, the Jones index of `N` in `M` is `∑ a, tr (star (p a) * q a)`, the trace
  of the idempotent matrix `e (star (p a) * q b)`
  (`TracialData.jonesIndex_subAlg_eq_of_dualBasis`).

For `p = q` the expansion is `TracialData.isQuasiBasis_subAlg`.
-/

open scoped InnerProductSpace ComplexConjugate

universe u

namespace TracialData

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

/-- A trace-preserving expectation `e` of `B_M` onto `B_N` at the level of the dense algebras
computes the trace-preserving conditional expectation onto the von Neumann algebra of `B_N` on the
operators of `B_M`. -/
theorem traceExpectation_subAlg_rep {B_N B_M : StarSubalgebra ℂ D.alg} (e : D.alg → D.alg)
    (he : ∀ x ∈ B_M, e x ∈ B_N ∧ ∀ b ∈ B_N, D.tr (e x * b) = D.tr (x * b))
    {x : D.alg} (hx : x ∈ B_M) :
    VonNeumannAlgebra.traceExpectation (D.subAlg B_N) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (D.rep x) =
      D.rep (e x) := by
  refine traceExpectation_eq_of_forall_mem (D.rep_mem_vnAlg x) (rep_mem_subAlg (he x hx).1)
    (fun b hb => ?_)
  rw [← rep_mul, ← rep_mul, inner_Ω_rep, inner_Ω_rep]
  exact (he x hx).2 b hb

/-- **The expansion on the closure.** Let `e` be a trace-preserving expectation of `B_M` onto
`B_N` at the level of the dense algebras and `q`, `p` finite families of `B_M` with
`∑ a, q a * e (star (p a) * x) = x` on `B_M`. Then every operator `y` of the von Neumann algebra
of `B_M` is `∑ a, rep (q a) * E (star (rep (p a)) * y)`, where `E` is the trace-preserving
conditional expectation onto the von Neumann algebra of `B_N`. -/
theorem sum_rep_mul_traceExpectation_of_dualBasis {B_N B_M : StarSubalgebra ℂ D.alg}
    (_hle : B_N ≤ B_M) (e : D.alg → D.alg)
    (he : ∀ x ∈ B_M, e x ∈ B_N ∧ ∀ b ∈ B_N, D.tr (e x * b) = D.tr (x * b))
    {ι : Type*} [Fintype ι] (q p : ι → D.alg) (_hq : ∀ a, q a ∈ B_M) (hp : ∀ a, p a ∈ B_M)
    (hexp : ∀ x ∈ B_M, ∑ a, q a * e (star (p a) * x) = x)
    {y : D.Space →L[ℂ] D.Space} (hy : y ∈ D.subAlg B_M) :
    ∑ a, D.rep (q a) * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
      (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (D.rep (p a)) * y) = y := by
  refine sum_mul_traceExpectation_eq_of_forall_rep B_N (fun a => D.rep_mem_vnAlg (q a))
    (fun a => D.rep_mem_vnAlg (p a)) (fun x hx => ?_) hy
  have h1 : ∀ a, D.rep (q a) * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
      (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (D.rep (p a)) * D.rep x) =
      D.rep (q a * e (star (p a) * x)) := by
    intro a
    rw [← rep_star, ← rep_mul,
      traceExpectation_subAlg_rep e he (mul_mem (star_mem (hp a)) hx), ← rep_mul]
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← rep_sum, hexp x hx]

/-- **The index from a dual basis.** Under the hypotheses of
`TracialData.sum_rep_mul_traceExpectation_of_dualBasis`, if the von Neumann algebra of `B_N` is a
factor and the trace `∑ a, tr (star (p a) * q a)` of the idempotent matrix is the real number
`r`, the Jones index of the von Neumann algebra of `B_N` in that of `B_M` is `r`. -/
theorem jonesIndex_subAlg_eq_of_dualBasis {B_N B_M : StarSubalgebra ℂ D.alg} (hle : B_N ≤ B_M)
    (hN : (D.subAlg B_N).IsFactorB) (e : D.alg → D.alg)
    (he : ∀ x ∈ B_M, e x ∈ B_N ∧ ∀ b ∈ B_N, D.tr (e x * b) = D.tr (x * b))
    {ι : Type*} [Fintype ι] (q p : ι → D.alg) (hq : ∀ a, q a ∈ B_M) (hp : ∀ a, p a ∈ B_M)
    (hexp : ∀ x ∈ B_M, ∑ a, q a * e (star (p a) * x) = x) {r : ℝ}
    (hr : ∑ a, D.tr (star (p a) * q a) = (r : ℂ)) :
    VonNeumannAlgebra.jonesIndex (D.subAlg B_N) (D.subAlg B_M) = ENNReal.ofReal r := by
  classical
  let σ := Fintype.equivFin ι
  have hmem : ∀ (x : D.alg), x ∈ B_M → ∀ a, star (p a) * star x ∈ B_M :=
    fun x hx a => mul_mem (star_mem (hp a)) (star_mem hx)
  refine jonesIndex_subAlg_eq_of_forall_exists hle hN (fun j => p (σ.symm j))
    (fun j => star (q (σ.symm j))) (fun j => star_mem (hq _)) (fun x hx => ?_) r ?_
  · refine ⟨fun j => star (e (star (p (σ.symm j)) * star x)),
      fun j => star_mem (he _ (hmem x hx _)).1, fun j b hb => ?_, congrArg D.rep ?_⟩
    · -- the adjoint of `e y` has the traces of the adjoint of `y` against `B_N`
      have h1 := (he _ (hmem x hx (σ.symm j))).2 (star b) (star_mem hb)
      have h2 : star (e (star (p (σ.symm j)) * star x)) * b =
          star (star b * e (star (p (σ.symm j)) * star x)) := by
        rw [star_mul, star_star]
      have h3 : x * p (σ.symm j) * b = star (star b * (star (p (σ.symm j)) * star x)) := by
        simp only [star_mul, star_star]
      rw [h2, h3, D.tr_star, D.tr_star, D.tr_mul_comm, h1, D.tr_mul_comm]
    · have h1 : ∑ j, star (e (star (p (σ.symm j)) * star x)) * star (q (σ.symm j)) =
          star (∑ a, q a * e (star (p a) * star x)) := by
        rw [star_sum, ← σ.symm.sum_comp]
        exact Finset.sum_congr rfl fun j _ => (star_mul _ _).symm
      rw [h1, hexp _ (star_mem hx), star_star]
  · -- the trace of the transposed matrix is the conjugate of a real number
    have h1 : ∑ j, D.tr (star (q (σ.symm j)) * p (σ.symm j)) =
        conj (∑ a, D.tr (star (p a) * q a)) := by
      rw [map_sum, ← σ.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← D.tr_star, star_mul, star_star]
    rw [h1, hr, Complex.conj_ofReal]

end TracialData
