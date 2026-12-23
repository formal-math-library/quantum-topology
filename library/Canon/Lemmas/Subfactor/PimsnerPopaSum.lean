import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Lemmas.Subfactor.ScalarExpectation
import Canon.Lemmas.VonNeumann.TypeI

/-!
# Sums over a Pimsner–Popa basis

For a conditional expectation `E` of `M` onto `N` and a finite Pimsner–Popa basis `b`, the sums
`∑ i, b i * x * star (b i)` with `x` in the commutant of `N` do not depend on the basis.

* `Subfactor.IsQuasiBasis.sum_mul_mul_star_eq`: independence of the basis.
* `Subfactor.IsQuasiBasis.sum_mul_mul_star_mem_commutant`: these sums commute with `M`.
* `Subfactor.IsQuasiBasis.isExpectation_commutant`,
  `Subfactor.IsQuasiBasis.isFaithfulOn_commutant`: when `∑ i, b i * star (b i) = r • 1` with
  `r > 0`, the map `x ↦ r⁻¹ • ∑ i, b i * x * star (b i)` is a faithful expectation of the
  commutant of `N` onto the commutant of `M`.

The inclusion of the scalars in all the operators of a finite-dimensional Hilbert space, with an
orthonormal basis `e` and weights `w`:

* `Subfactor.isExpectation_scalarExpectation_weightedFunctional`: a state
  `∑ i, w i * ⟪e i, x (e i)⟫` gives a conditional expectation onto the scalars;
* `Subfactor.isQuasiBasis_scaledUnit`: the rescaled matrix units form a Pimsner–Popa basis
  for it;
* `Subfactor.sum_scaledUnit_mul_mul_star`: the sums `∑ p, u p * x * star (u p)` over this basis;
* `Subfactor.isTrace_weightedFunctional_const`, `Subfactor.sum_scaledUnit_mul_mul_star_const`:
  for equal weights the state is the trace, and the sum is the trace of `x` times the sum at
  `x = 1`.
-/

open ContinuousLinearMap

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N M : VonNeumannAlgebra H} {E F : (H →L[ℂ] H) → (H →L[ℂ] H)}

namespace IsQuasiBasis

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ι → H →L[ℂ] H} {c : κ → H →L[ℂ] H}

/-- For `x` in the commutant of `N`, the sum `∑ i, b i * x * star (b i)` is the same for any two
Pimsner–Popa bases of `M` for a conditional expectation onto `N`. -/
theorem sum_mul_mul_star_eq (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hc : IsQuasiBasis M E c) {x : H →L[ℂ] H} (hx : x ∈ N.commutant) :
    ∑ i, b i * x * star (b i) = ∑ j, c j * x * star (c j) := by
  have hcomm : ∀ y ∈ N, y * x = x * y := VonNeumannAlgebra.mem_commutant_iff.mp hx
  calc ∑ i, b i * x * star (b i)
      = ∑ i, (∑ j, c j * E (star (c j) * b i)) * x * star (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc.expansion (hb.mem i)]
    _ = ∑ j, c j * x * ∑ i, E (star (c j) * b i) * star (b i) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc (c j), hcomm _ (hE.map_mem (mul_mem (star_mem (hc.mem j)) (hb.mem i)))]
        simp only [mul_assoc]
    _ = ∑ j, c j * x * star (c j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hb.expansion_right hE (star_mem (hc.mem j))]

/-- For `x` in the commutant of `N`, the sum `∑ i, b i * x * star (b i)` over a Pimsner–Popa
basis of `M` for a conditional expectation onto `N` lies in the commutant of `M`. -/
theorem sum_mul_mul_star_mem_commutant (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {x : H →L[ℂ] H} (hx : x ∈ N.commutant) : ∑ i, b i * x * star (b i) ∈ M.commutant := by
  have hcomm : ∀ a ∈ N, a * x = x * a := VonNeumannAlgebra.mem_commutant_iff.mp hx
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun y hy => ?_
  calc y * ∑ i, b i * x * star (b i)
      = ∑ i, ∑ j, b j * x * (E (star (b j) * y * b i) * star (b i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← hb.expansion (mul_mem hy (hb.mem i)), Finset.sum_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc (b j),
          hcomm _ (hE.map_mem (mul_mem (star_mem (hb.mem j)) (mul_mem hy (hb.mem i))))]
        simp only [mul_assoc]
    _ = ∑ j, b j * x * ∑ i, E (star (b j) * y * b i) * star (b i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ j, b j * x * (star (b j) * y) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hb.expansion_right hE (mul_mem (star_mem (hb.mem j)) hy)]
    _ = (∑ j, b j * x * star (b j)) * y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mul_assoc]

/-- For a Pimsner–Popa basis `b` of `M` for a conditional expectation onto `N`, with
`∑ i, b i * star (b i) = r • 1` and `r > 0`, the map `x ↦ r⁻¹ • ∑ i, b i * x * star (b i)` is an
expectation of the commutant of `N` onto the commutant of `M`. -/
theorem isExpectation_commutant (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {r : ℝ} (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr0 : 0 < r) :
    IsExpectation M.commutant N.commutant
      (fun x => ((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * x * star (b i)) := by
  have hcomm : ∀ {a : H →L[ℂ] H}, a ∈ M.commutant → ∀ g ∈ M, g * a = a * g := fun ha =>
    VonNeumannAlgebra.mem_commutant_iff.mp ha
  refine ⟨fun a ha => VonNeumannAlgebra.mem_commutant_iff.mpr fun g hg => hcomm ha g (hE.le hg),
    fun x hx => smul_mem_vonNeumann _ _ (hb.sum_mul_mul_star_mem_commutant hE hx),
    fun x _ y _ => ?_, fun c x _ => ?_, fun x _ h => ?_, fun a ha x _ c hc => ?_, fun a ha => ?_⟩
  · simp only [mul_add, add_mul, Finset.sum_add_distrib, smul_add]
  · simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
    rw [smul_comm]
  · show 0 ≤ ((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * x * star (b i)
    rw [Complex.coe_smul]
    exact smul_nonneg (inv_nonneg.mpr hr0.le)
      (Finset.sum_nonneg fun i _ => star_right_conjugate_nonneg h (b i))
  · show ((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * (a * x * c) * star (b i) =
      a * (((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * x * star (b i)) * c
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hcomm ha (b i) (hb.mem i)
    have h2 := hcomm hc (star (b i)) (star_mem (hb.mem i))
    calc b i * (a * x * c) * star (b i) = b i * a * x * (c * star (b i)) := by
          simp only [mul_assoc]
      _ = a * b i * x * (star (b i) * c) := by rw [h1, h2]
      _ = a * (b i * x * star (b i)) * c := by simp only [mul_assoc]
  · show ((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * a * star (b i) = a
    have h1 : ∀ i, b i * a * star (b i) = a * (b i * star (b i)) := fun i => by
      rw [hcomm ha (b i) (hb.mem i), mul_assoc]
    simp only [h1]
    rw [← Finset.mul_sum, hr, mul_smul_comm, mul_one, smul_smul]
    have h2 : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one]
    rw [h2, one_smul]

/-- For a Pimsner–Popa basis `b` of `M` for a conditional expectation onto `N` and `r > 0`, the
map `x ↦ r⁻¹ • ∑ i, b i * x * star (b i)` is faithful on the commutant of `N`. -/
theorem isFaithfulOn_commutant (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {r : ℝ} (hr0 : 0 < r) :
    IsFaithfulOn N.commutant (fun x => ((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * x * star (b i)) := by
  intro x hx h
  have hcomm : ∀ a ∈ N, a * x = x * a := VonNeumannAlgebra.mem_commutant_iff.mp hx
  have h1 : ∑ i, b i * (star x * x) * star (b i) = 0 := by
    have := congrArg (fun y => (r : ℂ) • y) h
    simpa [smul_smul, hr0.ne'] using this
  have h2 : ∑ i, star (x * star (b i)) * (x * star (b i)) = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, star_star]
    simp only [mul_assoc]
  have h3 : ∀ i, x * star (b i) = 0 := fun i =>
    (CStarRing.star_mul_self_eq_zero_iff _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => star_mul_self_nonneg _).mp h2 i
        (Finset.mem_univ i))
  calc x = x * ∑ i, E (1 * b i) * star (b i) := by
        rw [hb.expansion_right hE (one_mem M), mul_one]
    _ = ∑ i, E (1 * b i) * (x * star (b i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← hcomm _ (hE.map_mem (mul_mem (one_mem M) (hb.mem i))), mul_assoc]
    _ = 0 := by simp only [h3, mul_zero, Finset.sum_const_zero]

end IsQuasiBasis

/-! ### The scalars inside all operators -/

section Scalar

open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- A weighted sum of vector functionals along an orthonormal basis, with nonnegative weights of
sum one, gives a conditional expectation of all operators onto the scalars. -/
theorem isExpectation_scalarExpectation_weightedFunctional {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (e : OrthonormalBasis ι ℂ H) :
    IsExpectation (VonNeumannAlgebra.scalarOperators H)
      (VonNeumannAlgebra.allOperators H) (scalarExpectation (weightedFunctional w e)) := by
  refine ⟨VonNeumannAlgebra.le_allOperators _, fun x _ => scalarExpectation_mem _ x,
    fun x _ y _ => ?_, fun c x _ => ?_, fun x _ hx => ?_, fun a ha x _ b hb => ?_, fun a ha => ?_⟩
  · simp only [scalarExpectation, weightedFunctional_add, add_smul]
  · simp only [scalarExpectation, weightedFunctional_smul, mul_smul]
  · exact smul_one_nonneg (weightedFunctional_nonneg hw e hx)
  · exact scalarExpectation_mul_mul (weightedFunctional_smul w e) ha hb x
  · refine scalarExpectation_of_mem (weightedFunctional_smul w e) ?_ ha
    rw [weightedFunctional_one w (fun i => e.orthonormal.1 i), h1, Complex.ofReal_one]

omit [CompleteSpace H] in
/-- The expectation onto the scalars given by a weighted sum of vector functionals along an
orthonormal basis with weights of sum one preserves this functional. -/
theorem weightedFunctional_scalarExpectation {w : ι → ℝ} (h1 : ∑ i, w i = 1)
    (e : OrthonormalBasis ι ℂ H) (x : H →L[ℂ] H) :
    weightedFunctional w e (scalarExpectation (weightedFunctional w e) x) =
      weightedFunctional w e x := by
  rw [scalarExpectation, weightedFunctional_smul,
    weightedFunctional_one w (fun i => e.orthonormal.1 i), h1, Complex.ofReal_one, mul_one]

/-- Equal weights of sum one on a nonempty finite type. -/
theorem sum_inv_card [Nonempty ι] : ∑ _i : ι, ((Fintype.card ι : ℝ))⁻¹ = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]

/-- The rescaled matrix units of an orthonormal basis form a Pimsner–Popa basis of all operators
for the expectation onto the scalars given by a faithful weighted sum of vector functionals. -/
theorem isQuasiBasis_scaledUnit {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (e : OrthonormalBasis ι ℂ H) :
    IsQuasiBasis (VonNeumannAlgebra.allOperators H)
      (scalarExpectation (weightedFunctional w e)) (scaledUnit w e) :=
  ⟨fun _ => VonNeumannAlgebra.mem_allOperators _,
    fun x _ => sum_scaledUnit_mul_scalarExpectation hw e x⟩

/-- The sum `∑ p, u p * x * star (u p)` over the rescaled matrix units is the scalar
`∑ j, (w j)⁻¹ * ⟪e j, x (e j)⟫`. -/
theorem sum_scaledUnit_mul_mul_star {w : ι → ℝ} (hw : ∀ i, 0 < w i) (e : OrthonormalBasis ι ℂ H)
    (x : H →L[ℂ] H) :
    ∑ p, scaledUnit w e p * x * star (scaledUnit w e p) =
      (∑ j, (((w j)⁻¹ : ℝ) : ℂ) * ⟪e j, x (e j)⟫_ℂ) • (1 : H →L[ℂ] H) := by
  have h1 : ∀ p : ι × ι, scaledUnit w e p * x * star (scaledUnit w e p) =
      ((((w p.2)⁻¹ : ℝ) : ℂ) * ⟪e p.2, x (e p.2)⟫_ℂ) •
        InnerProductSpace.rankOne ℂ (e p.1) (e p.1) := by
    intro p
    have h2 : InnerProductSpace.rankOne ℂ (e p.1) (e p.2) * x *
        InnerProductSpace.rankOne ℂ (e p.2) (e p.1) =
          ⟪e p.2, x (e p.2)⟫_ℂ • InnerProductSpace.rankOne ℂ (e p.1) (e p.1) := by
      ext v
      simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, smul_apply, map_smul,
        smul_smul]
      rw [mul_comm]
    rw [star_scaledUnit, scaledUnit, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, h2,
      smul_smul]
    congr 2
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hw p.2).le]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.smul_sum]
  rw [e.sum_rankOne_eq_id, ← Finset.sum_smul]
  rfl

omit [CompleteSpace H] in
/-- The weighted sum of vector functionals along an orthonormal basis with equal weights of sum
one is the normalised trace. -/
theorem weightedFunctional_const_eq_normalizedTrace (e : OrthonormalBasis ι ℂ H) :
    weightedFunctional (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e =
      VonNeumannAlgebra.normalizedTrace H := by
  have : FiniteDimensional ℂ H := Module.Basis.finiteDimensional_of_finite e.toBasis
  funext x
  rw [VonNeumannAlgebra.normalizedTrace_eq_sum e, Module.finrank_eq_card_basis e.toBasis,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [vectorFunctional]

/-- On a nonzero finite-dimensional Hilbert space, the weighted sum of vector functionals along
an orthonormal basis with equal weights of sum one is a trace on the algebra of all
operators. -/
theorem isTrace_weightedFunctional_const [Nonempty ι] (e : OrthonormalBasis ι ℂ H) :
    (VonNeumannAlgebra.allOperators H).IsTrace
      (weightedFunctional (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e) := by
  have : FiniteDimensional ℂ H := Module.Basis.finiteDimensional_of_finite e.toBasis
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : Nontrivial H := ⟨⟨e i, 0, e.orthonormal.ne_zero i⟩⟩
  rw [weightedFunctional_const_eq_normalizedTrace]
  exact VonNeumannAlgebra.isTrace_allOperators_normalizedTrace

/-- For equal weights, the sum `∑ p, u p * x * star (u p)` over the rescaled matrix units is the
trace of `x` times the sum `∑ p, u p * star (u p)`. -/
theorem sum_scaledUnit_mul_mul_star_const [Nonempty ι] (e : OrthonormalBasis ι ℂ H)
    (x : H →L[ℂ] H) :
    ∑ p, scaledUnit (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e p * x *
        star (scaledUnit (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e p) =
      weightedFunctional (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e x •
        ∑ p, scaledUnit (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e p *
          star (scaledUnit (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e p) := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∀ _ : ι, (0 : ℝ) < ((Fintype.card ι : ℝ))⁻¹ := fun _ => inv_pos.mpr hn
  rw [sum_scaledUnit_mul_mul_star hw, sum_scaledUnit_mul_star hw, smul_smul]
  congr 1
  simp only [weightedFunctional, vectorFunctional, inv_inv, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  have hn' : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Scalar

end Subfactor

