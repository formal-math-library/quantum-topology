import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.DirectedSup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Expectations onto the scalars

For a functional `φ` on the bounded operators of a Hilbert space `H`, the map `x ↦ φ x • 1` sends
every operator to a scalar operator (`Subfactor.scalarExpectation`).  For vector functionals
(`Subfactor.vectorFunctional`) and finite weighted sums of vector functionals along an
orthonormal basis (`Subfactor.weightedFunctional`) this file computes these maps on matrix units
(`Subfactor.scaledUnit`); these are the standard examples of conditional expectations of all
bounded operators onto the scalars.
-/

open scoped ComplexOrder InnerProductSpace

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The map `x ↦ φ x • 1` of bounded operators attached to a functional `φ`. -/
noncomputable def scalarExpectation (φ : (H →L[ℂ] H) → ℂ) (x : H →L[ℂ] H) : H →L[ℂ] H :=
  φ x • 1

/-- The vector functional `x ↦ ⟪e, x e⟫`. -/
noncomputable def vectorFunctional (e : H) (x : H →L[ℂ] H) : ℂ :=
  ⟪e, x e⟫_ℂ

/-- The weighted sum `x ↦ ∑ i, w i * ⟪e i, x (e i)⟫` of vector functionals. -/
noncomputable def weightedFunctional {ι : Type*} [Fintype ι] (w : ι → ℝ) (e : ι → H)
    (x : H →L[ℂ] H) : ℂ :=
  ∑ i, (w i : ℂ) * vectorFunctional (e i) x

section Functional

omit [CompleteSpace H]

/-- Vector functionals are additive. -/
theorem vectorFunctional_add (e : H) (x y : H →L[ℂ] H) :
    vectorFunctional e (x + y) = vectorFunctional e x + vectorFunctional e y := by
  simp [vectorFunctional, inner_add_right]

/-- Vector functionals are homogeneous. -/
theorem vectorFunctional_smul (e : H) (c : ℂ) (x : H →L[ℂ] H) :
    vectorFunctional e (c • x) = c * vectorFunctional e x := by
  simp [vectorFunctional, inner_smul_right]

/-- The value of a vector functional at the identity. -/
theorem vectorFunctional_one (e : H) : vectorFunctional e 1 = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
  simp [vectorFunctional, inner_self_eq_norm_sq_to_K]

/-- The value of a vector functional at a rank one operator. -/
theorem vectorFunctional_rankOne (e u v : H) :
    vectorFunctional e (InnerProductSpace.rankOne ℂ u v) = ⟪e, u⟫_ℂ * ⟪v, e⟫_ℂ := by
  simp [vectorFunctional, inner_smul_right, mul_comm]

/-- Weighted sums of vector functionals are additive. -/
theorem weightedFunctional_add {ι : Type*} [Fintype ι] (w : ι → ℝ) (e : ι → H)
    (x y : H →L[ℂ] H) :
    weightedFunctional w e (x + y) = weightedFunctional w e x + weightedFunctional w e y := by
  simp [weightedFunctional, vectorFunctional_add, mul_add, Finset.sum_add_distrib]

/-- Weighted sums of vector functionals are homogeneous. -/
theorem weightedFunctional_smul {ι : Type*} [Fintype ι] (w : ι → ℝ) (e : ι → H) (c : ℂ)
    (x : H →L[ℂ] H) : weightedFunctional w e (c • x) = c * weightedFunctional w e x := by
  simp only [weightedFunctional, vectorFunctional_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The value of a weighted sum of vector functionals of unit vectors at the identity is the sum
of the weights. -/
theorem weightedFunctional_one {ι : Type*} [Fintype ι] (w : ι → ℝ) {e : ι → H}
    (he : ∀ i, ‖e i‖ = 1) : weightedFunctional w e 1 = ((∑ i, w i : ℝ) : ℂ) := by
  simp [weightedFunctional, vectorFunctional_one, he]

end Functional

omit [CompleteSpace H] in
/-- Vector functionals are positive. -/
theorem vectorFunctional_nonneg (e : H) {x : H →L[ℂ] H} (hx : 0 ≤ x) :
    0 ≤ vectorFunctional e x :=
  ((ContinuousLinearMap.nonneg_iff_isPositive x).mp hx).inner_nonneg_right e

/-- Vector functionals are monotone. -/
theorem vectorFunctional_mono (e : H) {x y : H →L[ℂ] H} (hxy : x ≤ y) :
    vectorFunctional e x ≤ vectorFunctional e y := by
  have h := vectorFunctional_nonneg e (sub_nonneg.mpr hxy)
  have h2 : vectorFunctional e (y - x) = vectorFunctional e y - vectorFunctional e x := by
    simp [vectorFunctional, inner_sub_right]
  rw [h2] at h
  exact sub_nonneg.mp h

/-- The value of a vector functional at `star x * x` is `‖x e‖ ^ 2`. -/
theorem vectorFunctional_star_mul_self (e : H) (x : H →L[ℂ] H) :
    vectorFunctional e (star x * x) = ((‖x e‖ ^ 2 : ℝ) : ℂ) := by
  rw [vectorFunctional, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

omit [CompleteSpace H] in
/-- Weighted sums of vector functionals with nonnegative weights are positive. -/
theorem weightedFunctional_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (e : ι → H) {x : H →L[ℂ] H} (hx : 0 ≤ x) : 0 ≤ weightedFunctional w e x :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (Complex.zero_le_real.mpr (hw i)) (vectorFunctional_nonneg (e i) hx)

/-- Weighted sums of vector functionals with nonnegative weights are monotone. -/
theorem weightedFunctional_mono {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (e : ι → H) {x y : H →L[ℂ] H} (hxy : x ≤ y) :
    weightedFunctional w e x ≤ weightedFunctional w e y :=
  Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (vectorFunctional_mono (e i) hxy) (Complex.zero_le_real.mpr (hw i))

/-- The value of a weighted sum of vector functionals at `star x * x`. -/
theorem weightedFunctional_star_mul_self {ι : Type*} [Fintype ι] (w : ι → ℝ) (e : ι → H)
    (x : H →L[ℂ] H) :
    weightedFunctional w e (star x * x) = ((∑ i, w i * ‖x (e i)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [weightedFunctional, vectorFunctional_star_mul_self]
  push_cast
  rfl

section Scalar

/-- A nonnegative scalar multiple of the identity is a positive operator. -/
theorem smul_one_nonneg {c : ℂ} (hc : 0 ≤ c) : 0 ≤ c • (1 : H →L[ℂ] H) :=
  smul_nonneg hc zero_le_one

/-- Scalar multiples of the identity are ordered as their scalars. -/
theorem smul_one_le_smul_one {c d : ℂ} (h : c ≤ d) :
    c • (1 : H →L[ℂ] H) ≤ d • (1 : H →L[ℂ] H) := by
  have := smul_one_nonneg (H := H) (sub_nonneg.mpr h)
  rw [sub_smul] at this
  exact sub_nonneg.mp this

omit [CompleteSpace H] in
/-- On a nonzero space, a scalar multiple of the identity is positive only for a nonnegative
scalar. -/
theorem nonneg_of_smul_one_nonneg [Nontrivial H] {c : ℂ} (h : 0 ≤ c • (1 : H →L[ℂ] H)) :
    0 ≤ c := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h1 := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp h).inner_nonneg_right v
  rw [smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
  have hr : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  have h2 := mul_nonneg h1 (Complex.zero_le_real.mpr (inv_nonneg.mpr hr.le))
  convert h2 using 1
  have hv' : ((‖v‖ : ℂ)) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hv).ne'
  push_cast
  field_simp
  rfl

end Scalar

/-- The operator `φ x • 1` is scalar. -/
theorem scalarExpectation_mem (φ : (H →L[ℂ] H) → ℂ) (x : H →L[ℂ] H) :
    scalarExpectation φ x ∈ VonNeumannAlgebra.scalarOperators H :=
  VonNeumannAlgebra.mem_scalarOperators.mpr ⟨φ x, rfl⟩

/-- For a homogeneous functional `φ`, the map `x ↦ φ x • 1` is a bimodule map over the scalar
operators. -/
theorem scalarExpectation_mul_mul {φ : (H →L[ℂ] H) → ℂ}
    (hsmul : ∀ (c : ℂ) (x : H →L[ℂ] H), φ (c • x) = c * φ x) {a b : H →L[ℂ] H}
    (ha : a ∈ VonNeumannAlgebra.scalarOperators H) (hb : b ∈ VonNeumannAlgebra.scalarOperators H)
    (x : H →L[ℂ] H) : scalarExpectation φ (a * x * b) = a * scalarExpectation φ x * b := by
  obtain ⟨α, rfl⟩ := VonNeumannAlgebra.mem_scalarOperators.mp ha
  obtain ⟨β, rfl⟩ := VonNeumannAlgebra.mem_scalarOperators.mp hb
  simp only [scalarExpectation, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsmul, smul_smul]
  congr 1
  ring

/-- For a homogeneous functional `φ` with `φ 1 = 1`, the map `x ↦ φ x • 1` fixes the scalar
operators. -/
theorem scalarExpectation_of_mem {φ : (H →L[ℂ] H) → ℂ}
    (hsmul : ∀ (c : ℂ) (x : H →L[ℂ] H), φ (c • x) = c * φ x) (h1 : φ 1 = 1) {a : H →L[ℂ] H}
    (ha : a ∈ VonNeumannAlgebra.scalarOperators H) : scalarExpectation φ a = a := by
  obtain ⟨α, rfl⟩ := VonNeumannAlgebra.mem_scalarOperators.mp ha
  simp [scalarExpectation, hsmul, h1]

section Units

variable {ι : Type*} [Fintype ι]

/-- A rank one projection along a member of an orthonormal family with at least two members is
not a scalar operator. -/
theorem rankOne_notMem_scalarOperators (e : OrthonormalBasis ι ℂ H) {i j : ι} (hij : i ≠ j) :
    InnerProductSpace.rankOne ℂ (e i) (e i) ∉ VonNeumannAlgebra.scalarOperators H := by
  classical
  intro h
  obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_scalarOperators.mp h
  have h1 := congrArg (fun T : H →L[ℂ] H => T (e j)) hc
  have h2 := congrArg (fun T : H →L[ℂ] H => T (e i)) hc
  simp only [InnerProductSpace.rankOne_apply, smul_apply,
    one_apply_eq_self, e.inner_eq_ite, if_neg hij, if_true, zero_smul,
    one_smul] at h1 h2
  have hej : e j ≠ 0 := e.orthonormal.ne_zero j
  have hei : e i ≠ 0 := e.orthonormal.ne_zero i
  have hc0 : c = 0 := by
    rcases smul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hej
  rw [hc0, zero_smul] at h2
  exact hei h2

omit [CompleteSpace H] in
/-- Expansion of a bounded operator in the matrix units of an orthonormal basis. -/
theorem sum_inner_smul_rankOne (e : OrthonormalBasis ι ℂ H) (x : H →L[ℂ] H) :
    ∑ i, ∑ j, ⟪e i, x (e j)⟫_ℂ • InnerProductSpace.rankOne ℂ (e i) (e j) = x := by
  ext v
  simp only [sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply]
  have h1 : ∀ i, ∑ j, ⟪e i, x (e j)⟫_ℂ • ⟪e j, v⟫_ℂ • e i = ⟪e i, x v⟫_ℂ • e i := by
    intro i
    simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    conv_rhs => rw [← e.sum_repr' v, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, inner_smul_right, mul_comm]
  rw [Finset.sum_congr rfl fun i _ => h1 i, e.sum_repr' (x v)]

omit [CompleteSpace H] in
/-- A weighted sum of vector functionals along an orthonormal basis, evaluated at a matrix unit
times an operator. -/
theorem weightedFunctional_rankOne_mul (w : ι → ℝ) (e : OrthonormalBasis ι ℂ H) (i j : ι)
    (x : H →L[ℂ] H) :
    weightedFunctional w e (InnerProductSpace.rankOne ℂ (e j) (e i) * x) =
      (w j : ℂ) * ⟪e i, x (e j)⟫_ℂ := by
  classical
  simp only [weightedFunctional, vectorFunctional, mul_apply_eq_comp,
    InnerProductSpace.rankOne_apply, inner_smul_right, e.inner_eq_ite]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The matrix unit from `e j` to `e i` of an orthonormal basis, rescaled by the inverse square
root of the weight `w j`. -/
noncomputable def scaledUnit (w : ι → ℝ) (e : OrthonormalBasis ι ℂ H) (p : ι × ι) : H →L[ℂ] H :=
  (((Real.sqrt (w p.2))⁻¹ : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (e p.1) (e p.2)

/-- The adjoint of a rescaled matrix unit. -/
theorem star_scaledUnit (w : ι → ℝ) (e : OrthonormalBasis ι ℂ H) (p : ι × ι) :
    star (scaledUnit w e p) =
      (((Real.sqrt (w p.2))⁻¹ : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (e p.2) (e p.1) := by
  rw [scaledUnit, star_smul, Complex.star_def, Complex.conj_ofReal,
    ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

/-- The rescaled matrix units reproduce every operator from its weighted expectations: the
Pimsner–Popa expansion for the expectation onto the scalars given by a faithful weighted sum of
vector functionals. -/
theorem sum_scaledUnit_mul_scalarExpectation {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (e : OrthonormalBasis ι ℂ H) (x : H →L[ℂ] H) :
    ∑ p, scaledUnit w e p *
      scalarExpectation (weightedFunctional w e) (star (scaledUnit w e p) * x) = x := by
  have h1 : ∀ p : ι × ι, scaledUnit w e p *
      scalarExpectation (weightedFunctional w e) (star (scaledUnit w e p) * x) =
      ⟪e p.1, x (e p.2)⟫_ℂ • InnerProductSpace.rankOne ℂ (e p.1) (e p.2) := by
    intro p
    rw [star_scaledUnit, scalarExpectation, smul_mul_assoc, weightedFunctional_smul,
      weightedFunctional_rankOne_mul, scaledUnit, mul_smul_comm, mul_one, smul_smul]
    congr 1
    have h2 : ((((Real.sqrt (w p.2))⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt (w p.2))⁻¹ : ℝ) : ℂ)) *
        (w p.2 : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hw p.2).le,
        inv_mul_cancel₀ (hw p.2).ne', Complex.ofReal_one]
    linear_combination ⟪e p.1, x (e p.2)⟫_ℂ * h2
  rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type]
  exact sum_inner_smul_rankOne e x

/-- The rescaled matrix units have `∑ p, u p * star (u p) = (∑ j, (w j)⁻¹) • 1`. -/
theorem sum_scaledUnit_mul_star {w : ι → ℝ} (hw : ∀ i, 0 < w i) (e : OrthonormalBasis ι ℂ H) :
    ∑ p, scaledUnit w e p * star (scaledUnit w e p) =
      ((∑ j, (w j)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have h1 : ∀ p : ι × ι, scaledUnit w e p * star (scaledUnit w e p) =
      (((w p.2)⁻¹ : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (e p.1) (e p.1) := by
    intro p
    rw [star_scaledUnit, scaledUnit, smul_mul_assoc, mul_smul_comm, smul_smul,
      ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, e.orthonormal.1 p.2]
    simp only [RCLike.ofReal_one, one_pow, one_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hw p.2).le]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.smul_sum]
  rw [e.sum_rankOne_eq_id, ← Finset.sum_smul]
  push_cast
  rfl

end Units

section Normal

open Filter Topology

omit [CompleteSpace H] in
/-- A vector functional is the weighted sum over a one-element family. -/
theorem weightedFunctional_unit (e : H) :
    weightedFunctional (fun _ : Unit => (1 : ℝ)) (fun _ => e) = vectorFunctional e := by
  funext x
  simp [weightedFunctional]

/-- The expectation onto the scalars given by a weighted sum of vector functionals with
nonnegative weights sends the least upper bound of a nonempty directed set of operators to the
least upper bound of the image. -/
theorem isLUB_scalarExpectation_weightedFunctional {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (e : ι → H) {s : Set (H →L[ℂ] H)} (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {x : H →L[ℂ] H} (hx : IsLUB s x) :
    IsLUB (scalarExpectation (weightedFunctional w e) '' s)
      (scalarExpectation (weightedFunctional w e) x) := by
  have : Nonempty s := hne.to_subtype
  have : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a a.2 b b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  refine ⟨?_, fun u hu => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact smul_one_le_smul_one (weightedFunctional_mono hw e (hx.1 ha))
  · have hφ : Tendsto (fun a : s => weightedFunctional w e (a : H →L[ℂ] H)) atTop
        (𝓝 (weightedFunctional w e x)) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
      exact tendsto_const_nhds.inner (VonNeumannAlgebra.tendsto_apply_of_isLUB hne hdir hx (e i))
    refine sub_nonneg.mp (VonNeumannAlgebra.nonneg_of_tendsto_apply_of_eventually
      (F := fun a : s => u - scalarExpectation (weightedFunctional w e) (a : H →L[ℂ] H))
      (l := atTop) (Eventually.of_forall fun a => sub_nonneg.mpr (hu ⟨a, a.2, rfl⟩)) fun η => ?_)
    simp only [scalarExpectation, sub_apply, smul_apply, one_apply_eq_self]
    exact tendsto_const_nhds.sub (hφ.smul_const η)

/-- The expectation onto the scalars given by a vector functional sends the least upper bound of
a nonempty directed set of operators to the least upper bound of the image. -/
theorem isLUB_scalarExpectation_vectorFunctional (e : H) {s : Set (H →L[ℂ] H)}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) {x : H →L[ℂ] H} (hx : IsLUB s x) :
    IsLUB (scalarExpectation (vectorFunctional e) '' s)
      (scalarExpectation (vectorFunctional e) x) := by
  rw [← weightedFunctional_unit]
  exact isLUB_scalarExpectation_weightedFunctional (fun _ => zero_le_one) _ hne hdir hx

end Normal

section Dimension

omit [CompleteSpace H] in
/-- If finitely many operators span all bounded operators, the space is finite-dimensional. -/
theorem finiteDimensional_of_forall_eq_sum {n : ℕ} (b : Fin n → H →L[ℂ] H)
    (c : Fin n → (H →L[ℂ] H) → ℂ) (h : ∀ x : H →L[ℂ] H, ∑ i, c i x • b i = x) :
    FiniteDimensional ℂ H := by
  have hspan : (⊤ : Submodule ℂ (H →L[ℂ] H)) = Submodule.span ℂ (Set.range b) := by
    refine le_antisymm (fun x _ => ?_) le_top
    rw [← h x]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : FiniteDimensional ℂ (H →L[ℂ] H) :=
    Module.finite_def.mpr (hspan ▸ Submodule.fg_span (Set.finite_range b))
  by_cases hH : ∀ v : H, v = 0
  · have : Subsingleton H := ⟨fun a b => by rw [hH a, hH b]⟩
    infer_instance
  · simp only [not_forall] at hH
    obtain ⟨e₀, he₀⟩ := hH
    let f : H →ₗ[ℂ] (H →L[ℂ] H) :=
      { toFun := fun v => InnerProductSpace.rankOne ℂ v e₀
        map_add' := fun v v' => by simp
        map_smul' := fun a v => by simp }
    refine FiniteDimensional.of_injective f fun v v' hvv' => ?_
    have h1 := congrArg (fun T : H →L[ℂ] H => T e₀) hvv'
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, InnerProductSpace.rankOne_apply] at h1
    have h2 : ⟪e₀, e₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr he₀
    exact smul_right_injective H h2 h1

end Dimension

end Subfactor
