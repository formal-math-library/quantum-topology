/-
Integral operators on the maps of the line that vanish near a point.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Operators on flat maps of the line

On the smooth maps `ℝ → ℝ ^ N` that vanish near `a` the derivative is inverse to the integral from
`a`.  The sums of operators `u ↦ (∫_a β ⬝ u) c` absorb products with smooth matrices, and `1` plus
such a sum is invertible with an inverse of this form: the solution of one linear differential
equation.

## Main definitions

* `RefinedNotions.FlatLine.flatMaps`: the maps.
* `RefinedNotions.FlatLine.multiply`: the product with a smooth matrix.
* `RefinedNotions.FlatLine.derivative`, `RefinedNotions.FlatLine.primitive`: the derivative and the
  integral from `a`.
* `RefinedNotions.FlatLine.volterra`: the sums of the operators `u ↦ (∫_a β ⬝ u) c`.

## Main results

* `RefinedNotions.FlatLine.mul_mem`: the sums are closed under composition.
* `RefinedNotions.FlatLine.exists_inverse`: the inverse of `1 + R` for `R` in `volterra`.
-/

open scoped ContDiff Topology Matrix
open Set Filter MeasureTheory

noncomputable section

namespace RefinedNotions.FlatLine

variable {N : ℕ} {a : ℝ}

variable (N a) in
/-- The smooth maps of the line that vanish near `a`. -/
def flatMaps : Submodule ℝ (ℝ → Fin N → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ u =ᶠ[𝓝 a] 0}
  add_mem' hu hv := ⟨hu.1.add hv.1, (hu.2.add hv.2).trans (by simp)⟩
  zero_mem' := ⟨contDiff_const, .rfl⟩
  smul_mem' c u hu := ⟨contDiff_const.smul hu.1, hu.2.mono fun t ht => by simp [ht]⟩

variable (N) in
/-- The smooth functions with values in the square matrices. -/
def smoothMatrices : Subalgebra ℝ (ℝ → Matrix (Fin N) (Fin N) ℝ) where
  carrier := {M | ∀ i j, ContDiff ℝ ∞ fun t => M t i j}
  mul_mem' hM hM' i j := by
    simp only [Pi.mul_apply, Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (hM i k).mul (hM' k j)
  add_mem' hM hM' i j := (hM i j).add (hM' i j)
  algebraMap_mem' _ _ _ := contDiff_const

variable (N) in
/-- The smooth maps of the line. -/
abbrev SmoothMap : Type := {c : ℝ → Fin N → ℝ // ContDiff ℝ ∞ c}

/-- The product of a smooth matrix and a smooth map is smooth. -/
theorem contDiff_mulVec {M : ℝ → Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ smoothMatrices N)
    {u : ℝ → Fin N → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun t => M t *ᵥ u t :=
  contDiff_pi.2 fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun j _ => (hM i j).mul (contDiff_pi.1 hu j)

/-- The dot product of smooth maps is smooth. -/
theorem contDiff_dotProduct {u v : ℝ → Fin N → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun t => u t ⬝ᵥ v t :=
  ContDiff.sum fun j _ => (contDiff_pi.1 hu j).mul (contDiff_pi.1 hv j)

/-- The integral from `a` of a smooth map is smooth. -/
theorem contDiff_primitive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (a : ℝ) : ContDiff ℝ ∞ fun t => ∫ s in a..t, f s := by
  have hd : ∀ t, HasDerivAt (fun t => ∫ s in a..t, f s) (f t) t := fun t =>
    (hf.continuous.integral_hasStrictDerivAt a t).hasDerivAt
  exact contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, by
    rwa [show deriv (fun t => ∫ s in a..t, f s) = f from funext fun t => (hd t).deriv]⟩

/-- The integral from `a` of a map that vanishes near `a` does so. -/
theorem primitive_eventuallyEq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (hf : f =ᶠ[𝓝 a] 0) : (fun t => ∫ s in a..t, f s) =ᶠ[𝓝 a] 0 := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 hf
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun t ht => ?_⟩
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : V)) fun s hs => h s ?_).trans
    (by simp)
  exact (convex_ball a ε).segment_subset (Metric.mem_ball_self hε) ht
    (segment_eq_uIcc a t ▸ hs)

/-- The product with a smooth matrix. -/
def multiply : smoothMatrices N →ₐ[ℝ] Module.End ℝ (flatMaps N a) where
  toFun M :=
    { toFun := fun u => ⟨fun t => M.1 t *ᵥ u.1 t, contDiff_mulVec M.2 u.2.1,
        u.2.2.mono fun t ht => by simp [ht]⟩
      map_add' := fun u v => Subtype.ext <| funext fun t =>
        Matrix.mulVec_add (M.1 t) (u.1 t) (v.1 t)
      map_smul' := fun c u => Subtype.ext <| funext fun t =>
        Matrix.mulVec_smul (M.1 t) c (u.1 t) }
  map_one' := LinearMap.ext fun u => Subtype.ext <| funext fun t => Matrix.one_mulVec _
  map_mul' M M' := LinearMap.ext fun u => Subtype.ext <| funext fun t =>
    (Matrix.mulVec_mulVec (u.1 t) (M.1 t) (M'.1 t)).symm
  map_zero' := LinearMap.ext fun u => Subtype.ext <| funext fun t =>
    Matrix.zero_mulVec (u.1 t)
  map_add' M M' := LinearMap.ext fun u => Subtype.ext <| funext fun t =>
    Matrix.add_mulVec (M.1 t) (M'.1 t) (u.1 t)
  commutes' c := LinearMap.ext fun u => Subtype.ext <| funext fun t => by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]

/-- The value of a product. -/
@[simp]
theorem multiply_apply (M : smoothMatrices N) (u : flatMaps N a) (t : ℝ) :
    (multiply M u).1 t = M.1 t *ᵥ u.1 t := rfl

/-- The derivative. -/
def derivative : Module.End ℝ (flatMaps N a) where
  toFun u := ⟨deriv u.1, (contDiff_infty_iff_deriv.1 u.2.1).2, by
    simpa using u.2.2.deriv⟩
  map_add' u v := Subtype.ext <| funext fun t => deriv_add
    ((contDiff_infty_iff_deriv.1 u.2.1).1 t) ((contDiff_infty_iff_deriv.1 v.2.1).1 t)
  map_smul' c u := Subtype.ext <| funext fun t => deriv_const_smul c
    ((contDiff_infty_iff_deriv.1 u.2.1).1 t)

/-- The integral from `a`. -/
def primitive : Module.End ℝ (flatMaps N a) where
  toFun u := ⟨fun t => ∫ s in a..t, u.1 s, contDiff_primitive u.2.1 a, primitive_eventuallyEq u.2.2⟩
  map_add' u v := Subtype.ext <| funext fun _ => intervalIntegral.integral_add
    (u.2.1.continuous.intervalIntegrable _ _) (v.2.1.continuous.intervalIntegrable _ _)
  map_smul' c _ := Subtype.ext <| funext fun _ => intervalIntegral.integral_smul c _

/-- The derivative undoes the integral. -/
theorem derivative_mul_primitive : (derivative * primitive : Module.End ℝ (flatMaps N a)) = 1 :=
  LinearMap.ext fun u => Subtype.ext <| funext fun t =>
    (u.2.1.continuous.integral_hasStrictDerivAt a t).hasDerivAt.deriv

/-- The integral undoes the derivative. -/
theorem primitive_mul_derivative : (primitive * derivative : Module.End ℝ (flatMaps N a)) = 1 :=
  LinearMap.ext fun u => Subtype.ext <| funext fun t => by
    have h := contDiff_infty_iff_deriv.1 u.2.1
    refine (intervalIntegral.integral_deriv_eq_sub (fun t _ => h.1 t)
      (h.2.continuous.intervalIntegrable _ _)).trans ?_
    simp [u.2.2.eq_of_nhds]

/-- Powers of the derivative are iterated derivatives. -/
theorem derivative_pow_apply (k : ℕ) (u : flatMaps N a) :
    ((derivative ^ k) u).1 = iteratedDeriv k u.1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', iteratedDeriv_succ, ← ih]; rfl

/-- Constant matrices commute with the integral. -/
theorem multiply_mul_primitive (M : Matrix (Fin N) (Fin N) ℝ) :
    multiply ⟨fun _ => M, fun _ _ => contDiff_const⟩ * primitive =
      (primitive * multiply ⟨fun _ => M, fun _ _ => contDiff_const⟩ :
        Module.End ℝ (flatMaps N a)) :=
  LinearMap.ext fun u => Subtype.ext <| funext fun t =>
    ((LinearMap.toContinuousLinearMap M.mulVecLin).intervalIntegral_comp_comm
      (u.2.1.continuous.intervalIntegrable a t)).symm

/-- The operator `u ↦ (∫_a β ⬝ u) c`. -/
def rankOne (c β : SmoothMap N) : Module.End ℝ (flatMaps N a) where
  toFun u := ⟨fun t => (∫ s in a..t, β.1 s ⬝ᵥ u.1 s) • c.1 t,
    (contDiff_primitive (contDiff_dotProduct β.2 u.2.1) a).smul c.2,
    (primitive_eventuallyEq (f := fun s => β.1 s ⬝ᵥ u.1 s)
      (u.2.2.mono fun t ht => by simp [ht])).mono fun t ht => by
      simp only [Pi.zero_apply] at ht ⊢
      rw [ht, zero_smul]⟩
  map_add' u v := Subtype.ext <| funext fun t => by
    have hu := (contDiff_dotProduct β.2 u.2.1).continuous.intervalIntegrable (μ := volume) a t
    have hv := (contDiff_dotProduct β.2 v.2.1).continuous.intervalIntegrable (μ := volume) a t
    simp only [Submodule.coe_add, Pi.add_apply, dotProduct_add]
    rw [intervalIntegral.integral_add hu hv, add_smul]
  map_smul' r u := Subtype.ext <| funext fun t => by
    simp only [Submodule.coe_smul, Pi.smul_apply, dotProduct_smul, RingHom.id_apply]
    rw [intervalIntegral.integral_smul, smul_assoc]

variable (N a) in
/-- The sums of the operators `u ↦ (∫_a β ⬝ u) c`. -/
def volterra : Submodule ℝ (Module.End ℝ (flatMaps N a)) :=
  Submodule.span ℝ (range fun p : SmoothMap N × SmoothMap N => rankOne p.1 p.2)

/-- The operators of rank one are in `volterra`. -/
theorem rankOne_mem (c β : SmoothMap N) : rankOne c β ∈ volterra N a :=
  Submodule.subset_span ⟨(c, β), rfl⟩

/-- The value of an operator of rank one. -/
theorem rankOne_apply (c β : SmoothMap N) (u : flatMaps N a) (t : ℝ) :
    (rankOne c β u).1 t = (∫ s in a..t, β.1 s ⬝ᵥ u.1 s) • c.1 t := rfl

/-- Products with matrices on the left keep the sums. -/
theorem multiply_mul_mem (M : smoothMatrices N) {R : Module.End ℝ (flatMaps N a)}
    (hR : R ∈ volterra N a) : multiply M * R ∈ volterra N a := by
  induction hR using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨⟨c, β⟩, rfl⟩ := hR
    refine (?_ : rankOne ⟨fun t => M.1 t *ᵥ c.1 t, contDiff_mulVec M.2 c.2⟩ β =
      multiply M * rankOne c β) ▸ rankOne_mem _ _
    exact LinearMap.ext fun u => Subtype.ext <| funext fun t =>
      (Matrix.mulVec_smul (M.1 t) (∫ s in a..t, β.1 s ⬝ᵥ u.1 s) (c.1 t)).symm
  | zero => simp
  | add R R' _ _ h h' => simpa [mul_add] using add_mem h h'
  | smul r R _ h => simpa using Submodule.smul_mem _ r h

/-- Products with matrices on the right keep the sums. -/
theorem mul_multiply_mem (M : smoothMatrices N) {R : Module.End ℝ (flatMaps N a)}
    (hR : R ∈ volterra N a) : R * multiply M ∈ volterra N a := by
  induction hR using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨⟨c, β⟩, rfl⟩ := hR
    refine (?_ : rankOne c ⟨fun t => (M.1 t)ᵀ *ᵥ β.1 t,
        contDiff_mulVec (M := fun t => (M.1 t)ᵀ) (fun i j => M.2 j i) β.2⟩ =
      rankOne c β * multiply M) ▸ rankOne_mem _ _
    refine LinearMap.ext fun u => Subtype.ext <| funext fun t => ?_
    simp only [Module.End.mul_apply, rankOne_apply, multiply_apply]
    congr 2
    funext s
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  | zero => simp
  | add R R' _ _ h h' => simpa [add_mul] using add_mem h h'
  | smul r R _ h => simpa using Submodule.smul_mem _ r h

/-- The composite of two operators of rank one, by partial integration. -/
theorem rankOne_mul_rankOne (c β c' β' : SmoothMap N) :
    (rankOne c β * rankOne c' β' : Module.End ℝ (flatMaps N a)) =
      rankOne ⟨fun t => (∫ s in a..t, β.1 s ⬝ᵥ c'.1 s) • c.1 t,
        (contDiff_primitive (contDiff_dotProduct β.2 c'.2) a).smul c.2⟩ β' +
      rankOne c ⟨fun t => -(∫ s in a..t, β.1 s ⬝ᵥ c'.1 s) • β'.1 t,
        (contDiff_primitive (contDiff_dotProduct β.2 c'.2) a).neg.smul β'.2⟩ := by
  refine LinearMap.ext fun u => Subtype.ext <| funext fun t => ?_
  have hg := (contDiff_dotProduct β.2 c'.2).continuous
  have hf := (contDiff_dotProduct β'.2 u.2.1).continuous
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := t)
    (u := fun t => ∫ s in a..t, β'.1 s ⬝ᵥ u.1 s) (v := fun t => ∫ s in a..t, β.1 s ⬝ᵥ c'.1 s)
    (fun s _ => (hf.integral_hasStrictDerivAt a s).hasDerivAt)
    (fun s _ => (hg.integral_hasStrictDerivAt a s).hasDerivAt)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at h
  simp only [Module.End.mul_apply, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    rankOne_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul, neg_mul,
    intervalIntegral.integral_neg]
  rw [h, sub_smul, mul_smul, neg_smul, sub_eq_add_neg]
  congr 4
  exact funext fun s => mul_comm _ _

/-- The sums are closed under composition. -/
theorem mul_mem {R R' : Module.End ℝ (flatMaps N a)} (hR : R ∈ volterra N a)
    (hR' : R' ∈ volterra N a) : R * R' ∈ volterra N a := by
  induction hR using Submodule.span_induction with
  | mem R hR =>
    induction hR' using Submodule.span_induction with
    | mem R' hR' =>
      obtain ⟨⟨c, β⟩, rfl⟩ := hR
      obtain ⟨⟨c', β'⟩, rfl⟩ := hR'
      rw [rankOne_mul_rankOne]
      exact add_mem (rankOne_mem _ _) (rankOne_mem _ _)
    | zero => simp
    | add S S' _ _ h h' => simpa [mul_add] using add_mem h h'
    | smul r S _ h => simpa using Submodule.smul_mem _ r h
  | zero => simp
  | add S S' _ _ h h' => simpa [add_mul] using add_mem h h'
  | smul r S _ h => simpa using Submodule.smul_mem _ r h

/-- The integral from `a` is such a sum. -/
theorem primitive_mem : (primitive : Module.End ℝ (flatMaps N a)) ∈ volterra N a := by
  have h : (primitive : Module.End ℝ (flatMaps N a)) =
      ∑ i, rankOne ⟨fun _ => Pi.single i 1, contDiff_const⟩ ⟨fun _ => Pi.single i 1,
        contDiff_const⟩ := by
    refine LinearMap.ext fun u => Subtype.ext <| funext fun t => funext fun i => ?_
    simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, rankOne_apply,
      single_one_dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ)
      i).intervalIntegral_comp_comm (u.2.1.continuous.intervalIntegrable a t)).symm
  rw [h]
  exact sum_mem fun i _ => rankOne_mem _ _

/-- Elements are finite sums of operators of rank one. -/
theorem exists_eq_sum {R : Module.End ℝ (flatMaps N a)} (hR : R ∈ volterra N a) :
    ∃ (k : ℕ) (c β : Fin k → SmoothMap N), R = ∑ i, rankOne (c i) (β i) := by
  induction hR using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨⟨c, β⟩, rfl⟩ := hR
    exact ⟨1, fun _ => c, fun _ => β, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | add R R' _ _ h h' =>
    obtain ⟨k, c, β, rfl⟩ := h
    obtain ⟨k', c', β', rfl⟩ := h'
    exact ⟨k + k', Fin.append c c', Fin.append β β', by simp [Fin.sum_univ_add]⟩
  | smul r R _ h =>
    obtain ⟨k, c, β, rfl⟩ := h
    refine ⟨k, fun i => ⟨fun t => r • (c i).1 t, (c i).2.const_smul r⟩, β, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => LinearMap.ext fun u => Subtype.ext <| funext fun t => ?_
    exact smul_comm r (∫ s in a..t, (β i).1 s ⬝ᵥ u.1 s) ((c i).1 t)

section Fundamental

open scoped Matrix.Norms.Operator

/-- A linear differential equation with smooth coefficients has smooth solutions. -/
theorem exists_solution {k : ℕ} {S : ℝ → Matrix (Fin k) (Fin k) ℝ} (hS : S ∈ smoothMatrices k) :
    ∃ G ∈ smoothMatrices k, G 0 = 1 ∧ ∀ t, HasDerivAt G (S t * G t) t := by
  obtain ⟨G, h0, hG⟩ := LinearEquationLine.exists_solution
    (continuous_matrix fun i j => (hS i j).continuous)
  refine ⟨G, fun i j => contDiff_infty.2 fun n => ?_, h0, hG⟩
  have hd : ∀ i j t, HasDerivAt (fun t => G t i j) (∑ l, S t i l * G t l j) t := fun i j t =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hG t) i) j
  induction n generalizing i j with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hd i j t).continuousAt)
  | succ n ih =>
    refine (contDiff_succ_iff_deriv (n := n)).2 ⟨fun t => (hd i j t).differentiableAt, by simp, ?_⟩
    rw [funext fun t => (hd i j t).deriv]
    exact ContDiff.sum fun l _ => ((hS i l).of_le (by exact_mod_cast le_top)).mul (ih l j)

/-- A linear differential equation with smooth coefficients has an invertible smooth matrix of
solutions. -/
theorem exists_fundamental {k : ℕ} {S : ℝ → Matrix (Fin k) (Fin k) ℝ} (hS : S ∈ smoothMatrices k) :
    ∃ G ∈ smoothMatrices k, ∃ H ∈ smoothMatrices k, (∀ t, HasDerivAt G (S t * G t) t) ∧
      ∀ t, G t * H t = 1 := by
  obtain ⟨G, hG, hG0, hGd⟩ := exists_solution hS
  obtain ⟨K, hK, hK0, hKd⟩ := exists_solution (S := fun t => -(S t)ᵀ) fun i j => (hS j i).neg
  refine ⟨G, hG, fun t => (K t)ᵀ, fun i j => hK j i, hGd, fun t => ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => (K t)ᵀ * G t) 0 t := fun t => by
    have h1 : HasDerivAt (fun t => (K t)ᵀ) (-(S t)ᵀ * K t)ᵀ t :=
      hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j =>
        hasDerivAt_pi.1 (hasDerivAt_pi.1 (hKd t) j) i
    refine (h1.mul (hGd t)).congr_deriv ?_
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  rw [hG0, hK0, Matrix.transpose_one, mul_one] at h
  exact mul_eq_one_comm.1 h

end Fundamental

/-- `1` plus a sum of operators of rank one has a right inverse of this form. -/
theorem exists_right_inverse {R : Module.End ℝ (flatMaps N a)} (hR : R ∈ volterra N a) :
    ∃ R' ∈ volterra N a, (1 + R) * (1 + R') = 1 := by
  obtain ⟨k, c, β, rfl⟩ := exists_eq_sum hR
  let S : ℝ → Matrix (Fin k) (Fin k) ℝ := fun t => Matrix.of fun i j => -((β i).1 t ⬝ᵥ (c j).1 t)
  obtain ⟨G, hG, H, hH, hGd, hGH⟩ := exists_fundamental (S := S)
    fun i j => (contDiff_dotProduct (β i).2 (c j).2).neg
  let c' : Fin k → SmoothMap N := fun j => ⟨fun t => -∑ i, G t i j • (c i).1 t,
    (ContDiff.sum fun i _ => (hG i j).smul (c i).2).neg⟩
  let β' : Fin k → SmoothMap N := fun j => ⟨fun t => ∑ l, H t j l • (β l).1 t,
    ContDiff.sum fun l _ => (hH j l).smul (β l).2⟩
  refine ⟨∑ j, rankOne (c' j) (β' j), sum_mem fun j _ => rankOne_mem _ _,
    LinearMap.ext fun u => Subtype.ext <| funext fun t => ?_⟩
  let w : flatMaps N a := (1 + ∑ j, rankOne (c' j) (β' j)) u
  let b : ℝ → Fin k → ℝ := fun t l => (β l).1 t ⬝ᵥ u.1 t
  let I : ℝ → Fin k → ℝ := fun t j => ∫ s in a..t, (β' j).1 s ⬝ᵥ u.1 s
  have hw : ∀ t, w.1 t = u.1 t - ∑ i, (G t *ᵥ I t) i • (c i).1 t := fun t => by
    simp only [w, LinearMap.add_apply, Module.End.one_apply, LinearMap.sum_apply,
      Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply, rankOne_apply, c',
      Matrix.mulVec, dotProduct, Finset.sum_smul, smul_neg, Finset.sum_neg_distrib,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, sub_eq_add_neg]
    simp only [mul_comm, I, dotProduct]
  have hI : ∀ t j, HasDerivAt (fun t => I t j) ((H t *ᵥ b t) j) t := fun t j => by
    refine ((contDiff_dotProduct (β' j).2
      u.2.1).continuous.integral_hasStrictDerivAt a t).hasDerivAt.congr_deriv ?_
    simp only [β', b, sum_dotProduct, smul_dotProduct, Matrix.mulVec, smul_eq_mul]
    rfl
  have hy : ∀ i t, HasDerivAt (fun t => (G t *ᵥ I t) i) ((β i).1 t ⬝ᵥ w.1 t) t := fun i t => by
    have h : (S t * G t) *ᵥ I t + G t *ᵥ (H t *ᵥ b t) = fun i => (β i).1 t ⬝ᵥ w.1 t := by
      rw [Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      funext i
      rw [hw, dotProduct_sub, dotProduct_sum, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg ((β i).1 t ⬝ᵥ u.1 t + ·) (?_ : ∑ m, S t i m * (G t *ᵥ I t) m = _)
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [dotProduct_smul, smul_eq_mul, mul_comm, ← mul_neg]
      rfl
    rw [← congrFun h i]
    change HasDerivAt (fun t => ∑ j, G t i j * I t j) _ t
    refine (HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hGd t) i) j).fun_mul
      (hI t j)).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    rfl
  have hi : ∀ i, ∫ s in a..t, (β i).1 s ⬝ᵥ w.1 s = (G t *ᵥ I t) i := fun i => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hy i s)
      ((contDiff_dotProduct (β i).2 w.2.1).continuous.intervalIntegrable _ _)]
    simp [I, Matrix.mulVec, dotProduct]
  change ((1 + ∑ i, rankOne (c i) (β i)) w).1 t = u.1 t
  simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.sum_apply, Submodule.coe_add,
    Submodule.coe_sum, Pi.add_apply, Finset.sum_apply, rankOne_apply, hi]
  rw [hw, sub_add_cancel]

/-- `1` plus a sum of operators of rank one has an inverse of this form. -/
theorem exists_inverse {R : Module.End ℝ (flatMaps N a)} (hR : R ∈ volterra N a) :
    ∃ R' ∈ volterra N a, (1 + R) * (1 + R') = 1 ∧ (1 + R') * (1 + R) = 1 := by
  obtain ⟨R', hR', h⟩ := exists_right_inverse hR
  obtain ⟨R'', -, h'⟩ := exists_right_inverse hR'
  exact ⟨R', hR', h, by rwa [← left_inv_eq_right_inv h h'] at h'⟩

end RefinedNotions.FlatLine
