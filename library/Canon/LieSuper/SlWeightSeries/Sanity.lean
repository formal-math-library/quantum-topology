import Canon.LieSuper.SlWeightSeries
import Canon.LieSuper.GraphWeightSystem.Sanity
import Canon.Jacobi.Truncation.Sanity
import Mathlib.Analysis.Real.Sqrt

/-!
# Tests of the weight system of `sl_n` on series of trivalent graphs

When `n` is invertible the trace form metrizes `sl_n`, so a graph of degree `d` goes to a
multiple of `ℏ ^ d` and the empty graph to `1`.  Over the complex numbers the theta graph drawn
in the plane goes to `12 ℏ` for `sl_2`, which is `2 n (n² - 1) ℏ` at `n = 2`; with the Killing
form it would go to `3 ℏ`.  For `sl_1 = 0` it goes to zero, and for `n` equal to zero in the field
the map is zero.
-/

noncomputable section

namespace Jacobi.SlWeightSeriesSanity

open Jacobi Jacobi.Diagram Jacobi.Space LieSuperalgebraB LieSuperalgebraB.TensorCoeffSanity
  LieSuperalgebraB.GraphWeightSystemSanity LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type*) [Field K] (n : ℕ)

/-- Property. The Lie superalgebra used is `sl_n` itself: all of it is even and the bracket is
the commutator of matrices. -/
theorem algebra_bracket (x y : sl (Fin n) K) :
    (slWeightSeries.algebra K n).part 0 = ⊤ ∧
      ((slWeightSeries.algebra K n).bracket x y).1 = x.1 * y.1 - y.1 * x.1 :=
  ⟨by simp [slWeightSeries.algebra], rfl⟩

/-- Property. When `n` is invertible, the trace form of the defining representation metrizes
`sl_n`. -/
theorem isMetrized_trace (hn : (n : K) ≠ 0) :
    (slWeightSeries.algebra K n).IsMetrized (slWeightSeries.form K n) := by
  have happly : ∀ x y : sl (Fin n) K,
      slWeightSeries.form K n x y = Matrix.trace (x.1 * y.1) := fun _ _ => rfl
  have hsymm : ∀ x y : sl (Fin n) K,
      slWeightSeries.form K n x y = slWeightSeries.form K n y x := fun x y => by
    rw [happly, happly, Matrix.trace_mul_comm]
  have hodd : ∀ y ∈ (slWeightSeries.algebra K n).part 1, y = 0 := fun y hy => by
    simpa [slWeightSeries.algebra] using hy
  have hleft : ∀ x : sl (Fin n) K, (∀ y, slWeightSeries.form K n x y = 0) → x = 0 := by
    intro x hx
    have hoff : ∀ i j, i ≠ j → x.1 j i = 0 := fun i j h => by
      simpa [happly, Matrix.trace_mul_single] using hx (single i j h 1)
    have hdiag : ∀ i j, x.1 i i = x.1 j j := fun i j => sub_eq_zero.1 (by
      simpa [happly, Matrix.mul_sub, Matrix.trace_mul_single] using hx (singleSubSingle i j 1))
    have htr : ∑ i, x.1 i i = 0 := by
      have h : Matrix.trace x.1 = 0 := x.2
      exact h
    apply Subtype.ext
    ext i j
    change x.1 i j = 0
    rcases eq_or_ne i j with rfl | h
    · rw [Finset.sum_congr rfl fun j _ => hdiag j i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at htr
      exact (mul_eq_zero.1 htr).resolve_left hn
    · exact hoff j i h.symm
  refine ⟨⟨hleft, fun y hy => hleft y fun x => (hsymm y x).trans (hy x)⟩, ?_, ?_, ?_⟩
  · intro x _ y hy
    rw [hodd y hy]
    simp
  · intro i j x y hx hy
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · simpa using hsymm x y
    · rw [hodd x hx]
      simp
  · intro x y z
    change Matrix.trace ((x.1 * y.1 - y.1 * x.1) * z.1) =
      Matrix.trace (x.1 * (y.1 * z.1 - z.1 * y.1))
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
      ← Matrix.mul_assoc x.1 z.1 y.1, Matrix.trace_mul_cycle x.1 z.1 y.1]

/-- Default value. When `n ≥ 1` is zero in the field, the identity matrix lies in `sl_n` and the
map is zero. -/
theorem slWeightSeries_eq_zero_of_natCast (h1 : 1 ≤ n) (hn : (n : K) = 0) :
    slWeightSeries K n = 0 := by
  have hB : ¬ (slWeightSeries.algebra K n).IsMetrized (slWeightSeries.form K n) := by
    intro h
    have hmem : (1 : Matrix (Fin n) (Fin n) K) ∈ sl (Fin n) K := by
      change Matrix.trace (1 : Matrix (Fin n) (Fin n) K) = 0
      rw [Matrix.trace_one, Fintype.card_fin, hn]
    have h0 : (⟨1, hmem⟩ : sl (Fin n) K) = 0 := h.nondegenerate.1 _ fun y => by
      change Matrix.trace ((1 : Matrix (Fin n) (Fin n) K) * y.1) = 0
      rw [Matrix.one_mul]
      exact y.2
    have h00 := congrArg (fun x : sl (Fin n) K => x.1 ⟨0, h1⟩ ⟨0, h1⟩) h0
    simp at h00
  refine LinearMap.ext fun x => PowerSeries.ext fun d => ?_
  simp [slWeightSeries, graphWeightSystem_eq_zero_of_not_isMetrized K hB]

/-- Value. For every `n` the elementary matrices `E₀₁` and `E₁₀` pair to `1`: the form is the
trace form of the defining representation, in no other multiple. -/
theorem form_single_single (n : ℕ) :
    slWeightSeries.form K (n + 2) (single (0 : Fin (n + 2)) 1 (by simp) 1)
      (single (1 : Fin (n + 2)) 0 (by simp) 1) = 1 := by
  simp [slWeightSeries.form, Matrix.trace_mul_single]

/-- Value. A graph of degree `d` goes to its number times `ℏ ^ d`. -/
theorem slWeightSeries_graphSeries {m : ℕ} (D : Diagram (Fin m) Empty) {d : ℕ}
    (hV : Fintype.card (Fin m) = 2 * d) :
    slWeightSeries K n (TruncationSanity.graphSeries K D hV) =
      PowerSeries.monomial d ((slWeightSeries.algebra K n).graphWeightSystem K
        (slWeightSeries.form K n)
        (Space.of K m (D.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))))) := by
  refine PowerSeries.ext fun e => ?_
  simp only [slWeightSeries, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_monomial, TruncationSanity.component_graphSeries]
  split_ifs with h
  · rw [Diagram.cls_fin, Space.relabelLegs_of]
  · rw [map_zero, map_zero]

/-- Value. When `n` is invertible, the empty graph goes to `1`. -/
theorem slWeightSeries_one (hn : (n : K) ≠ 0) : slWeightSeries K n 1 = 1 := by
  rw [← TruncationSanity.graphSeries_nil K, slWeightSeries_graphSeries,
    graphWeightSystem_of_zero K (isMetrized_trace K n hn), PowerSeries.monomial_zero_eq_C_apply,
    map_one]

/-- Value. For `sl_1`, the zero algebra, the theta graph goes to zero and the empty graph to
`1`. -/
theorem slWeightSeries_sl_one :
    slWeightSeries K 1 (TruncationSanity.thetaSeries K) = 0 ∧ slWeightSeries K 1 1 = 1 := by
  have h : (slWeightSeries.algebra K 1).bracket = 0 :=
    LinearMap.ext fun x => LinearMap.ext fun y => Subtype.ext (by
      change x.1 * y.1 - y.1 * x.1 = 0
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply, mul_comm])
  refine ⟨?_, slWeightSeries_one K 1 (by simp)⟩
  refine (slWeightSeries_graphSeries K 1 theta (d := 1) (by simp)).trans ?_
  rw [graphWeightSystem_of_eq_zero_of_bracket_eq_zero K (isMetrized_trace K 1 (by simp)) h
      (by norm_num), map_zero]

/-- Value. Over the field with two elements the map of `sl_2` is zero, also on the empty
graph. -/
theorem slWeightSeries_two_zmod_two : slWeightSeries (ZMod 2) 2 1 = 0 := by
  rw [slWeightSeries_eq_zero_of_natCast (ZMod 2) 2 (by norm_num) (by decide)]
  rfl

section SlTwo

/-- A square root of `1 / 2`, to normalise the basis of `sl_2`. -/
def halfRoot : ℂ := (Real.sqrt (1 / 2) : ℝ)

theorem halfRoot_mul_self : halfRoot * halfRoot = 1 / 2 := by
  rw [halfRoot, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The Pauli matrices divided by `√2`, as elements of `sl_2`. -/
def pauli (a : Fin 3) : sl (Fin 2) ℂ :=
  ⟨![!![halfRoot, 0; 0, -halfRoot], !![0, halfRoot; halfRoot, 0],
      !![0, -(Complex.I * halfRoot); Complex.I * halfRoot, 0]] a, by
    change Matrix.trace (_ : Matrix (Fin 2) (Fin 2) ℂ) = 0
    fin_cases a <;> simp [Matrix.trace]⟩

theorem form_pauli (a b : Fin 3) :
    slWeightSeries.form ℂ 2 (pauli a) (pauli b) = if a = b then 1 else 0 := by
  have h := halfRoot_mul_self
  change Matrix.trace ((pauli a).1 * (pauli b).1) = _
  fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.trace, Fin.sum_univ_two] <;>
    grind [Complex.I_mul_I]

theorem form_bracket_pauli (a b c : Fin 3) :
    -slWeightSeries.form ℂ 2 ((slWeightSeries.algebra ℂ 2).bracket (pauli a) (pauli b))
        (pauli c) =
      2 * Complex.I * halfRoot * Int.castRingHom ℂ (-epsilonInt a b c) := by
  have h := halfRoot_mul_self
  change -Matrix.trace (((pauli a).1 * (pauli b).1 - (pauli b).1 * (pauli a).1) * (pauli c).1) = _
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [pauli, Matrix.trace, Fin.sum_univ_two, epsilonInt] <;>
      grind [Complex.I_mul_I]

/-- The Pauli matrices divided by `√2` as a basis, orthonormal for the trace form. -/
def pauliBasis : (slWeightSeries.algebra ℂ 2).HomogeneousBasis (Fin 3) where
  basis := Module.Basis.ofEquivFun
    { toFun := fun x a => slWeightSeries.form ℂ 2 x (pauli a)
      map_add' := fun x y => by ext a; simp
      map_smul' := fun c x => by ext a; simp
      invFun := fun v => ∑ a, v a • pauli a
      left_inv := fun x => by
        have h := halfRoot_mul_self
        have hx : x.1 0 0 + x.1 1 1 = 0 := by
          have htr : Matrix.trace x.1 = 0 := x.2
          simpa [Matrix.trace, Fin.sum_univ_two] using htr
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Fin.sum_univ_three, slWeightSeries.form, pauli, Matrix.trace, Matrix.mul_apply,
            Fin.sum_univ_two] <;>
          grind [Complex.I_mul_I]
      right_inv := fun v => by
        ext b
        simp [form_pauli, map_sum, LinearMap.sum_apply] }
  degree := fun _ => 0
  mem_part := fun _ => by simp [slWeightSeries.algebra]

theorem pauliBasis_basis (a : Fin 3) : pauliBasis.basis a = pauli a := by
  simp [pauliBasis, Module.Basis.ofEquivFun]

/-- Value. For `sl_2` over the complex numbers the theta graph drawn in the plane, with two
vertices and degree one, goes to `12 ℏ`. -/
theorem slWeightSeries_two_theta :
    slWeightSeries ℂ 2 (GradedCompletion.ofHomogeneous (Space.degreePart ℂ) 1
      ⟨Diagram.theta.cls ℂ, Space.cls_mem_trivalentPart ℂ Diagram.theta⟩) =
        PowerSeries.monomial 1 12 := by
  refine (slWeightSeries_graphSeries ℂ 2 theta (d := 1) (by simp)).trans ?_
  congr 1
  rw [(graphWeightSystem_of_eq_stateSum ℂ (isMetrized_trace ℂ 2 (by norm_num)) pauliBasis
    (fun _ => rfl) (fun a b => by rw [pauliBasis_basis, pauliBasis_basis, form_pauli]) _).1]
  simp only [pauliBasis_basis, form_bracket_pauli]
  have hscale : ∀ (c : Fin 0 → Fin 3),
      (theta.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))).stateSum
          (fun a b d => 2 * Complex.I * halfRoot * Int.castRingHom ℂ (-epsilonInt a b d)) c =
        (2 * Complex.I * halfRoot) ^ 2 * Int.castRingHom ℂ
          ((theta.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))).stateSum
            (fun a b d => -epsilonInt a b d) c) := by
    intro c
    rw [← stateSum_ringHom]
    unfold stateSum vertexProd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_ite, mul_zero, mul_pow]
  rw [hscale, stateSum_relabelLegs]
  have hint : ∀ c : Empty → Fin 3, theta.stateSum (fun i j k => -epsilonInt i j k) c = -6 := by
    intro c
    rw [stateSum_eq_sum_comp _ theta c thetaEdge (by decide) (by decide)]
    simp only [sum_fin_succ_fun, sum_fin_zero_fun, IsEmpty.forall_iff, if_true]
    decide
  rw [hint]
  have h := halfRoot_mul_self
  simp only [map_neg, map_ofNat]
  grind [Complex.I_mul_I]

/-- Value. For `sl_2` the series `1 + θ`, with a term in degree zero and one in degree one, goes
to `1 + 12 ℏ`. -/
theorem slWeightSeries_two_one_add_theta :
    slWeightSeries ℂ 2 (1 + TruncationSanity.thetaSeries ℂ) = 1 + PowerSeries.monomial 1 12 := by
  rw [map_add, slWeightSeries_one ℂ 2 (by norm_num)]
  exact congrArg (1 + ·) slWeightSeries_two_theta

end SlTwo

end Jacobi.SlWeightSeriesSanity

end
