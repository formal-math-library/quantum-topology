/-
The boundary operators along a polynomial path as a series of operators on Laurent series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundaryOrders
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundedSymmetric
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MasterImage
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Coefficients
import Canon.Lemmas.QuantisationTheory.BVBFV.FormalImageClosure
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFunctional

/-!
# The series of boundary operators along a path

Along a family of propagators on which the kernel of `Ω` is polynomial, of degree bounded linearly
in the vertices, the action of `Ω` on functionals with Laurent series as values is the sum of a
series of operators in the parameter.  They raise the order, finitely many by less than any given
step, and keep the bounded symmetric functionals when `Ω` keeps the symmetric ones.

## Main definitions

* `QuantisationTheory.BVBFV.pathSeries`: the coefficient of a power of the parameter.
* `QuantisationTheory.BVBFV.pathOperator`: the same on Laurent series.

## Main results

* `QuantisationTheory.BVBFV.isOrderFamily_pathOperator`
* `QuantisationTheory.BVBFV.isFormalImage_of_isOrderSum_pathOperator`: the operator at time `t`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A polynomial that vanishes at all real parameters has coefficients zero. -/
theorem eq_zero_of_forall_sum_pow {B : ℕ} {c : ℕ → ℂ}
    (h : ∀ t : ℝ, ∑ i ∈ Finset.range B, (t : ℂ) ^ i * c i = 0) {i : ℕ} (hi : i < B) : c i = 0 := by
  set q : Polynomial ℂ := ∑ i ∈ Finset.range B, Polynomial.monomial i (c i) with hq
  have hroot : ∀ t : ℝ, q.IsRoot (t : ℂ) := fun t => by
    simp only [hq, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      mul_comm _ ((t : ℂ) ^ _)]
    exact h t
  have h0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    ((Set.infinite_range_of_injective Complex.ofReal_injective).mono
      (Set.range_subset_iff.2 hroot))
  simpa [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hi] using
    congrArg (Polynomial.coeff · i) h0

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} [Fintype ι]
  (G : GaugeData n M N) (hA : IsClopen G.aPart)
  (κ : ℕ → ℕ → List ((G.boundaryData G.eta).variables ι).Point →
    List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))

/-- The coefficient of the `i`th power of the parameter of `Ω`, at each vertex number `j` from the
kernel coefficients `κ j`. -/
def pathSeries (i : ℕ) (f : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing :=
  fun l => PowerSeries.mk fun j => PowerSeries.coeff j (coefficientOperator G hA (κ j) i f l)

/-- The coefficient of the `i`th power of the parameter on Laurent series. -/
def pathOperator (i : ℕ) (F : List (G.variables ι).Point → LaurentSeries ℂ) :
    List (G.variables ι).Point → LaurentSeries ℂ :=
  functionalOfValues fun l e => ∑ᶠ p : ℤ × ℕ,
    (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e

omit [T2Space N] [CompactSpace N] [Fintype ι] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The coefficients are linear over series in the vertex variable. -/
theorem coefficientOperator_smul_add (κ₀ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    (i : ℕ) (u : StateRing) (f g : List (G.variables ι).Point → StateRing) :
    coefficientOperator G hA κ₀ i (u • f + g) =
      u • coefficientOperator G hA κ₀ i f + coefficientOperator G hA κ₀ i g := by
  funext l
  simp only [coefficientOperator, derivation_add, derivation_smul, collapseField_add,
    collapseField_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

omit [T2Space N] [CompactSpace N] [Fintype ι] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The coefficients of nothing are nothing. -/
theorem coefficientOperator_zero (κ₀ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)) (i : ℕ) :
    coefficientOperator G hA κ₀ i 0 = 0 := by
  have h := coefficientOperator_smul_add G hA κ₀ i 1 0 0
  rw [smul_zero, add_zero, one_smul] at h
  exact left_eq_add.1 h

omit [T2Space N] [CompactSpace N] [Fintype ι] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The coefficient of an order of a sum. -/
theorem coeff_pathSeries_orderPart_add (i : ℕ)
    (F H : List (G.variables ι).Point → LaurentSeries ℂ) (p : ℤ × ℕ)
    (l : List (G.variables ι).Point) (e : ℤ) :
    (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart (F + H) p.1) l)).coeff e =
      (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e +
        (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart H p.1) l)).coeff e := by
  have h := congrFun (coefficientOperator_smul_add G hA (κ p.2) i 1
    (orderPart F p.1) (orderPart H p.1)) l
  rw [one_smul, one_smul] at h
  simp only [pathSeries, PowerSeries.coeff_mk, orderPart_add, h, Pi.add_apply, map_add,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

omit [T2Space N] [CompactSpace N] [Fintype ι] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The coefficient of an order of a monomial multiple. -/
theorem coeff_pathSeries_orderPart_single (i : ℕ) (a : ℤ) (w : ℂ)
    (F : List (G.variables ι).Point → LaurentSeries ℂ) (p : ℤ × ℕ)
    (l : List (G.variables ι).Point) (e : ℤ) :
    (PowerSeries.coeff p.2 (pathSeries G hA κ i
        (orderPart ((HahnSeries.single a w : LaurentSeries ℂ) • F) p.1) l)).coeff e =
      w * (PowerSeries.coeff p.2
        (pathSeries G hA κ i (orderPart F (p.1 - a)) l)).coeff (e - a) := by
  have hpart : orderPart ((HahnSeries.single a w : LaurentSeries ℂ) • F) p.1 =
      constantCoefficient w a • orderPart F (p.1 - a) + 0 := funext fun m => by
    simp only [orderPart, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero,
      constantCoefficient_mul, HahnSeries.coeff_single_mul, add_sub_cancel]
  have h := congrFun (coefficientOperator_smul_add G hA (κ p.2) i (constantCoefficient w a)
    (orderPart F (p.1 - a)) 0) l
  rw [pathSeries, PowerSeries.coeff_mk, hpart, h, coefficientOperator_zero]
  simp only [pathSeries, PowerSeries.coeff_mk, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    add_zero, smul_eq_mul, constantCoefficient, PowerSeries.coeff_C_mul, hbarMonomial,
    ← LaurentPolynomial.single_eq_C_mul_T]
  exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (e - a) fun m _ =>
    ⟨fun h => by omega, fun h => by omega⟩

variable (V : Interaction n M ι) (oN : Manifold.Orientation (𝓡 n) N)
  {η : ℝ → (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {d : ℕ}
  (hκ : ∀ (K : ℕ) (S : List ((G.boundaryData G.eta).variables ι).Point),
    (∀ i, K * d + 1 ≤ i → κ K i S = []) ∧
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ s : ℝ,
        listKernelValue (operatorKernel V (G.boundaryData (η s)) oN K S) g =
          ∑ i ∈ Finset.range (K * d + 1), s ^ i • listKernelValue (κ K i S) g)

include hκ

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Up to `j` vertices `Ω` on a formal functional is a polynomial family. -/
theorem isPolynomialFamily_truncatedOperator_const (j : ℕ)
    {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (l : List (G.variables ι).Point) :
    IsPolynomialFamily (fun t => truncatedOperator { G with eta := η t } V hA oN j f l)
      fun i => coefficientOperator G hA (κ j) i f l := by
  have h₀ := isPolynomialFamily_truncatedOperator G V hA oN j (m := fun _ => j * d + 1) (hκ j)
    (f := fun _ => f) (A := fun i k => if i = 0 then f k else 0) (fun i => by
      split_ifs
      · exact hf
      · exact Submodule.zero_mem _) (fun k => IsPolynomialFamily.const (f k)) l
  convert h₀ using 1
  funext q
  rw [Finset.sum_eq_single q (fun i hi hne => ?_)
    (fun h => absurd (Finset.self_mem_range_succ q) h)]
  · simp
  · have : q - i ≠ 0 := by
      have := Finset.mem_range.1 hi
      omega
    simp only [if_neg this]
    exact congrFun (coefficientOperator_zero G hA (κ j) i) l

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- The coefficients past the degree bound vanish. -/
theorem coefficientOperator_eq_zero_of_lt {i j : ℕ} (hi : j * d < i)
    (f : List (G.variables ι).Point → StateRing) : coefficientOperator G hA (κ j) i f = 0 := by
  funext l
  have hi' : i ≠ 0 := by omega
  rw [coefficientOperator, if_neg hi', zero_add, collapseField]
  refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
  by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
  · simp [liftKernel_eq_nil_of_mem _ hS]
  obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
  rw [listKernelValue_liftKernel, (hκ j S').1 i hi, listKernelValue_nil]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A coefficient of `Ω` at one parameter** is the polynomial of the path coefficients. -/
theorem coeff_boundaryOperator_eq_sum (hn : n ≠ 0) {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (l : List (G.variables ι).Point)
    (j : ℕ) (e : ℤ) (t : ℝ) :
    (PowerSeries.coeff j (boundaryOperator V { G with eta := η t } oN f l)).coeff e =
      ∑ i ∈ Finset.range (j * d + 1),
        (t : ℂ) ^ i * (PowerSeries.coeff j (pathSeries G hA κ i f l)).coeff e := by
  obtain ⟨P, hP, hev⟩ := isPolynomialFamily_truncatedOperator_const G hA κ V oN hκ j hf l
  have hdeg : P.natDegree < j * d + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_)
    rw [congrFun hP i, coefficientOperator_eq_zero_of_lt G hA κ V oN hκ hi]
    rfl
  simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hev
  rw [agreeUpTo_boundaryOperator { G with eta := η t } hA V hn oN j f l j le_rfl, hev t,
    Polynomial.eval_eq_sum_range' hdeg]
  simp only [← map_pow, mul_comm _ (algebraMap ℝ StateRing _), ← Algebra.smul_def, map_sum,
    PowerSeries.coeff_smul, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Complex.real_smul,
    Complex.ofReal_pow, congrFun hP, pathSeries, PowerSeries.coeff_mk]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The path coefficients keep the symmetric functionals** when `Ω` does at every parameter. -/
theorem isSymmetricFunctional_pathSeries (hn : n ≠ 0)
    (hsym : ∀ (t : ℝ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
      IsSymmetricFunctional (G := G) (boundaryOperator V { G with eta := η t } oN f))
    {f : List (G.variables ι).Point → StateRing} (hf : IsSymmetricFunctional f) (i : ℕ) :
    IsSymmetricFunctional (pathSeries G hA κ i f) := by
  refine isSymmetricFunctional_of_relations fun m r hr => PowerSeries.ext fun j => ?_
  rw [map_zero]
  have hfam := IsPolynomialFamily.listSum r
    (φ := fun t e => e.1 * truncatedOperator { G with eta := η t } V hA oN j f e.2)
    (a := fun i e => e.1 * coefficientOperator G hA (κ j) i f e.2) fun e _ =>
      (isPolynomialFamily_truncatedOperator_const G hA κ V oN hκ j hf.1 e.2).constMul _
  have h0 := hfam.coeff_eq_zero (j := j) (fun t => ?_) i
  · refine Eq.trans ?_ h0
    simp only [listKernelValue, map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    simp only [Function.comp_apply, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hx0 : x.1 = 0
    · have hx2 : x.2 = j := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
        omega
      simp only [pathSeries, PowerSeries.coeff_mk, hx2]
    · rw [(hr.1 e he).2 _ hx0, zero_mul, zero_mul]
  · have hΩ := AgreeUpTo.list_sum r (fun e _ =>
      (agreeUpTo_boundaryOperator { G with eta := η t } hA V hn oN j f e.2).mul_left e.1) j le_rfl
    refine hΩ.symm.trans ?_
    exact (congrArg (PowerSeries.coeff j) (hr.2 _ (hsym t f hf))).trans (map_zero _)

variable (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
  {F : List (G.variables ι).Point → LaurentSeries ℂ}
  (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ))
  {c : ℤ} (hc : HasOrderAtLeast listWeight c F)

include hn h3 hF hc

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The contributions to one coefficient**: powers of `ħ` and vertices in a bounded range, and
powers of the parameter bounded by the vertices. -/
theorem bounds_of_coeff_pathSeries_ne_zero {i : ℕ} {l : List (G.variables ι).Point} {e : ℤ}
    {p : ℤ × ℕ}
    (hne : (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e ≠ 0) :
    i ≤ p.2 * d ∧
      |e - p.1| ≤ 3 * ((p.2 * maxArity V : ℕ) : ℤ) + 3 * (letterCount l : ℤ) + p.2 + 1 ∧
      c + p.2 + 1 ≤ 2 * e + listWeight l := by
  have hi : i ≤ p.2 * d := not_lt.1 fun h => hne (by
    simp only [pathSeries, PowerSeries.coeff_mk, coefficientOperator_eq_zero_of_lt G hA κ V oN hκ h]
    simp)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (PowerSeries.coeff p.2
      (boundaryOperator V { G with eta := η t } oN (orderPart F p.1) l)).coeff e ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    refine hne (eq_zero_of_forall_sum_pow (c := fun i =>
      (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e)
      (fun t => ?_) (Nat.lt_succ_of_le hi))
    rw [← coeff_boundaryOperator_eq_sum G hA κ V oN hκ hn (ResidualStates.orderPart_mem hF _)]
    exact h t
  obtain ⟨habs, m, hm, hle⟩ := exists_order_of_coeff_boundaryOperator_ne_zero
    (G := { G with eta := η t }) V oN hn h3 hF ht
  have hlow : c ≤ 2 * p.1 + listWeight m := not_lt.1 fun h => hm (hc m p.1 h)
  exact ⟨hi, habs, le_trans (by linarith) hle⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The contributions to one coefficient lie in a finite set, the same for all powers. -/
theorem exists_finset_pathSeries (l : List (G.variables ι).Point) (e : ℤ) :
    ∃ (Q : Finset (ℤ × ℕ)) (B : ℕ), ∀ i p,
      (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e ≠ 0 →
        p ∈ Q ∧ i < B := by
  set J := (2 * e + listWeight l - c - 1).toNat
  set R : ℤ := 3 * ((J * maxArity V : ℕ) : ℤ) + 3 * (letterCount l : ℤ) + J + 1 with hR
  refine ⟨Finset.Icc (e - R) (e + R) ×ˢ Finset.range (J + 1), J * d + 1, fun i p hne => ?_⟩
  obtain ⟨hi, habs, hle⟩ := bounds_of_coeff_pathSeries_ne_zero G hA κ V oN hκ hn h3 hF hc hne
  have hJ : p.2 ≤ J := by omega
  have hmul : p.2 * maxArity V ≤ J * maxArity V := Nat.mul_le_mul_right _ hJ
  have hd : p.2 * d ≤ J * d := Nat.mul_le_mul_right _ hJ
  obtain ⟨h₁, h₂⟩ := abs_le.1 habs
  refine ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_range.2 ?_⟩, ?_⟩ <;> omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The contributions to one coefficient are finite. -/
theorem finite_coeff_pathSeries (i : ℕ) (l : List (G.variables ι).Point) (e : ℤ) :
    (Function.support fun p : ℤ × ℕ =>
      (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e).Finite := by
  obtain ⟨Q, B, hQ⟩ := exists_finset_pathSeries G hA κ V oN hκ hn h3 hF hc l e
  exact Q.finite_toSet.subset fun p hp => (hQ i p hp).1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The coefficients of the operator are the sums of the contributions. -/
theorem coeff_pathOperator (i : ℕ) (l : List (G.variables ι).Point) (e : ℤ) :
    (pathOperator G hA κ i F l).coeff e = ∑ᶠ p : ℤ × ℕ,
      (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e := by
  have hbdd : BddBelow (Function.support fun e => ∑ᶠ p : ℤ × ℕ,
      (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e) := by
    refine ⟨(c - listWeight l) / 2, fun e he => ?_⟩
    obtain ⟨p, hp⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := Set.univ)
      (by simpa [finsum_mem_univ] using he)
    have := (bounds_of_coeff_pathSeries_ne_zero G hA κ V oN hκ hn h3 hF hc hp.2).2.2
    omega
  rw [pathOperator, functionalOfValues, dif_pos hbdd]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A power beyond `d` times the step raises the order by more than the step. -/
theorem hasOrderAtLeast_pathOperator {i k : ℕ} (hi : k * d < i ∨ k = 0) :
    HasOrderAtLeast listWeight (c + 1 + k) (pathOperator G hA κ i F) := fun l e he => by
  rw [coeff_pathOperator G hA κ V oN hκ hn h3 hF hc]
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  by_contra hne
  obtain ⟨hd, -, hle⟩ := bounds_of_coeff_pathSeries_ne_zero G hA κ V oN hκ hn h3 hF hc hne
  rcases hi with hi | rfl
  · rcases le_or_gt p.2 k with h | h
    · have := Nat.mul_le_mul_right d h
      omega
    · omega
  · omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sum at time `t`** is the image under `Ω` of that propagator. -/
theorem isFormalImage_of_isOrderSum_pathOperator (t : ℝ)
    {F' : List (G.variables ι).Point → LaurentSeries ℂ}
    (h : IsOrderSum (fun i => (HahnSeries.C ((t : ℂ) ^ i) : LaurentSeries ℂ) •
      pathOperator G hA κ i F) F') :
    IsFormalImage (boundaryOperator V { G with eta := η t } oN) F F' := by
  intro l e
  obtain ⟨Q, B, hQ⟩ := exists_finset_pathSeries G hA κ V oN hκ hn h3 hF hc l e
  set g := fun (i : ℕ) (p : ℤ × ℕ) =>
    (t : ℂ) ^ i * (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e
  have hterm : ∀ p, (PowerSeries.coeff p.2
      (boundaryOperator V { G with eta := η t } oN (orderPart F p.1) l)).coeff e =
        ∑ i ∈ Finset.range B, g i p := fun p => by
    rw [coeff_boundaryOperator_eq_sum G hA κ V oN hκ hn (ResidualStates.orderPart_mem hF _),
      ← finsum_eq_finsetSum_of_support_subset (g · p) fun i hi =>
        Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (bounds_of_coeff_pathSeries_ne_zero
          G hA κ V oN hκ hn h3 hF hc (right_ne_zero_of_mul hi)).1)),
      ← finsum_eq_finsetSum_of_support_subset (g · p) fun i hi =>
        Finset.mem_coe.2 (Finset.mem_range.2 (hQ i p (right_ne_zero_of_mul hi)).2)]
  have hsum : ∀ i, (((HahnSeries.C ((t : ℂ) ^ i) : LaurentSeries ℂ) •
      pathOperator G hA κ i F) l).coeff e = ∑ p ∈ Q, g i p := fun i => by
    rw [coeff_const_smul, coeff_pathOperator G hA κ V oN hκ hn h3 hF hc,
      finsum_eq_finsetSum_of_support_subset _ fun p hp => (hQ i p hp).1, Finset.mul_sum]
  refine ⟨Q.finite_toSet.subset fun p hp => ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, hterm] at hp
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact (hQ i p (right_ne_zero_of_mul hi)).1
  · rw [finsum_congr hterm, finsum_eq_finsetSum_of_support_subset _ fun p hp => ?_,
      (h l e).2, finsum_eq_finsetSum_of_support_subset (s := Finset.range B) _ fun i hi => ?_,
      Finset.sum_comm]
    · exact Finset.sum_congr rfl fun i _ => hsum i
    · simp only [Function.mem_support, hsum] at hi
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      exact Finset.mem_coe.2 (Finset.mem_range.2 (hQ i p (right_ne_zero_of_mul hp)).2)
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      exact (hQ i p (right_ne_zero_of_mul hi)).1

end QuantisationTheory.BVBFV

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} [Fintype ι]
  {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The path operators are an order family** on the bounded symmetric functionals. -/
theorem isOrderFamily_pathOperator (hA : IsClopen G.aPart)
    {κ : ℕ → ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    {V : Interaction n M ι} {oN : Manifold.Orientation (𝓡 n) N}
    {η : ℝ → (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    {d : ℕ}
    (hκ : ∀ (K : ℕ) (S : List ((G.boundaryData G.eta).variables ι).Point),
      (∀ i, K * d + 1 ≤ i → κ K i S = []) ∧
        ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ s : ℝ,
          listKernelValue (operatorKernel V (G.boundaryData (η s)) oN K S) g =
            ∑ i ∈ Finset.range (K * d + 1), s ^ i • listKernelValue (κ K i S) g)
    (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hsym : ∀ (t : ℝ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
      IsSymmetricFunctional (G := G) (boundaryOperator V { G with eta := η t } oN f)) :
    IsOrderFamily listWeight (boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg) 1
      fun i => pathOperator G hA κ i := by
  have hco : ∀ i {F}, F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg → ∀ l e,
      (pathOperator G hA κ i F l).coeff e = ∑ᶠ p : ℤ × ℕ,
        (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e :=
    fun i {F} hF => by
      obtain ⟨⟨hform, c, hc⟩, -⟩ := hF
      exact coeff_pathOperator G hA κ V oN hκ hn h3 hform hc i
  have hfin : ∀ i {F}, F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg →
      ∀ (l : List (G.variables ι).Point) (e : ℤ), (Function.support fun p : ℤ × ℕ =>
        (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff e).Finite :=
    fun i {F} hF => by
      obtain ⟨⟨hform, c, hc⟩, -⟩ := hF
      exact finite_coeff_pathSeries G hA κ V oN hκ hn h3 hform hc i
  have hadd : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg,
      ∀ H ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg,
        pathOperator G hA κ i (F + H) = pathOperator G hA κ i F + pathOperator G hA κ i H :=
    fun i F hF H hH => funext fun l => by
      ext e
      rw [Pi.add_apply, HahnSeries.coeff_add, hco i (Submodule.add_mem _ hF hH), hco i hF, hco i hH,
        ← finsum_add_distrib (hfin i hF l e) (hfin i hH l e)]
      exact finsum_congr fun p => coeff_pathSeries_orderPart_add G hA κ i F H p l e
  have hshift : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg, ∀ c,
      HasOrderAtLeast listWeight c F →
        HasOrderAtLeast listWeight (c + 1) (pathOperator G hA κ i F) := fun i F hF c hc => by
    have h := hasOrderAtLeast_pathOperator G hA κ V oN hκ hn h3 hF.1.1 hc (i := i) (k := 0)
      (.inr rfl)
    simpa using h
  refine ⟨fun i F hF => ?_, hadd, fun i z F hF => ?_, hshift, fun k => ⟨k * d + 1,
    fun i hi F hF c hc => hasOrderAtLeast_pathOperator G hA κ V oN hκ hn h3 hF.1.1 hc
      (.inl hi)⟩⟩
  · obtain ⟨⟨hform, c, hc⟩, hlet⟩ := hF
    have hS : ∀ a, IsSymmetricFunctional (pathSeries G hA κ i (orderPart F a)) := fun a =>
      isSymmetricFunctional_pathSeries G hA κ V oN hκ hn hsym
        (isSymmetricFunctional_orderPart hform hlet a) i
    have him : IsFormalImage (pathSeries G hA κ i) F (pathOperator G hA κ i F) := fun l e =>
      ⟨hfin i ⟨⟨hform, c, hc⟩, hlet⟩ l e, hco i ⟨⟨hform, c, hc⟩, hlet⟩ l e⟩
    exact ⟨⟨mem_formalFunctionals_of_isFormalImage him fun a => (hS a).1, c + 1,
        hshift i F ⟨⟨hform, c, hc⟩, hlet⟩ c hc⟩,
      isLetterSymmetric_of_isFormalImage him fun a => (hS a).2⟩
  · obtain ⟨c, hc⟩ := hF.1.2
    refine map_series_smul_of_monomial (hadd i) (hshift i) (fun a w F hF => funext fun l => ?_)
      z hF hc
    ext e
    rw [hco i (Submodule.smul_mem _ _ hF), Pi.smul_apply, smul_eq_mul,
      HahnSeries.coeff_single_mul, hco i hF, mul_finsum' _ _ (hfin i hF l (e - a))]
    simp only [coeff_pathSeries_orderPart_single]
    exact finsum_comp_equiv ((Equiv.subRight a).prodCongr (Equiv.refl ℕ))
      (f := fun p : ℤ × ℕ => w *
        (PowerSeries.coeff p.2 (pathSeries G hA κ i (orderPart F p.1) l)).coeff (e - a))

end QuantisationTheory.BVBFV
