/-
The coefficients of the collapses with a mark along a polynomial path as operators on series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PathCommutator
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.KernelTransport

/-!
# The collapses with a mark along a polynomial path

When the kernel with a mark is polynomial along a family of propagators, the coefficients of each
power of the parameter are operators on vertex series that raise the order with the vertices.  On
Laurent series they are the simple operators with the coefficients of the marked faces, plus the
products with constant series, read off on the functional that is one on the empty list.

## Main definitions

* `QuantisationTheory.BVBFV.markedPathSeries`: the coefficient of a power of the parameter.
* `QuantisationTheory.BVBFV.unitFunctional`: one on the empty list.

## Main results

* `QuantisationTheory.BVBFV.isVertexRaising_markedPathSeries`
* `QuantisationTheory.BVBFV.exists_isFormalImage_markedPathSeries`: the action on Laurent series.
* `QuantisationTheory.BVBFV.mem_of_isFormalImage_add_smul`: the operators keep bounded symmetric
  functionals.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- The functional that is one on the empty list. -/
def unitFunctional (W : GradedSpace.{0}) : List W.Point → LaurentSeries ℂ :=
  fun l => if l = [] then 1 else 0

variable (G : GaugeData n P.M P.N)

/-- It is symmetric, with values in Laurent series, of order at least zero. -/
theorem unitFunctional_mem :
    unitFunctional (G.variables ι) ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg := by
  refine ⟨⟨⟨fun pre post i v v' => ?_, fun pre post i w v => ?_, fun pre post x y => ?_⟩, 0,
    fun l e he => ?_⟩, fun pre post inA u v x y q α => ?_⟩
  · simp [unitFunctional]
  · simp only [unitFunctional, List.append_eq_nil_iff, reduceCtorEq, and_false, if_false]
    ext e
    rw [coeff_real_smul]
    simp
  · simp [unitFunctional]
  · by_cases hl : l = []
    · subst hl
      rw [unitFunctional, if_pos rfl, HahnSeries.coeff_one, if_neg]
      simp only [listWeight, List.map_nil, List.sum_nil] at he
      omega
    · rw [unitFunctional, if_neg hl, HahnSeries.coeff_zero]
  · simp [unitFunctional]

/-- The kernel with a mark of another propagator on boundary fields is that of the data without
residual fields. -/
theorem listKernelValue_markedKernel_with_eta_inclusion (V : Interaction n P.M ι)
    (lam : P.PairForm q) (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ) (η : P.PairForm n)
    (S : List ((G.boundaryData G.eta).variables ι).Point)
    (F : List (G.variables ι).Point → StateRing) :
    listKernelValue (markedKernel V { G with eta := η } lam oN K
        (S.map (boundaryInclusion G G.eta))) F =
      listKernelValue (markedKernel V (G.boundaryData η) lam oN K S)
        fun k => F (k.map (boundaryInclusion G G.eta)) := by
  have hincl : (boundaryInclusion G G.eta :
      ((G.boundaryData G.eta).variables ι).Point → (G.variables ι).Point) =
      boundaryInclusion { G with eta := η } η := by
    funext x
    obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
    · exact (r : Empty).elim
    · rfl
  rw [hincl]
  exact listKernelValue_markedKernel_inclusion (V := V) { G with eta := η } S lam oN K F

variable (τ : ℕ → ℕ → List ((G.boundaryData G.eta).variables ι).Point →
  List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))

/-- The coefficient of the `i`th power of the parameter of the collapses with a mark, at each
vertex number `j` from the kernel coefficients `τ j`. -/
def markedPathSeries (i : ℕ) (f : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing :=
  fun l => PowerSeries.mk fun j =>
    PowerSeries.coeff j (collapseField (liftKernel G (τ j i)) f l)

variable (V : Interaction n P.M ι) {lam : P.PairForm q} {oN : Manifold.Orientation (𝓡 n) P.N}
  {η : ℝ → P.PairForm n} {mτ : ℕ → List ((G.boundaryData G.eta).variables ι).Point → ℕ}
  (hτ : ∀ (K : ℕ) (S : List ((G.boundaryData G.eta).variables ι).Point),
    (∀ i, mτ K S ≤ i → τ K i S = []) ∧
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ t : ℝ,
        listKernelValue (markedKernel V (G.boundaryData (η t)) lam oN K S) g =
          ∑ i ∈ Finset.range (mτ K S), t ^ i • listKernelValue (τ K i S) g)
  (hn : n ≠ 0)

include hτ

/-- On a formal functional a truncation is a polynomial family. -/
theorem isPolynomialFamily_markedKernel (K : ℕ) {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (l : List (G.variables ι).Point) :
    IsPolynomialFamily
      (fun t => collapseField (markedKernel V { G with eta := η t } lam oN K) f l)
      fun i => collapseField (liftKernel G (τ K i)) f l := by
  have h₀ := isPolynomialFamily_collapse_lift G
    (X := fun t => markedKernel V { G with eta := η t } lam oN K) (χ := τ K) (m := mτ K)
    (f := fun _ => f) (A := fun i k => if i = 0 then f k else 0) (fun S => (hτ K S).1)
    (fun t S hS => markedKernel_eq_nil_of_mem V { G with eta := η t } lam oN K hS)
    (fun t S T => by
      rw [listKernelValue_markedKernel_with_eta_inclusion]
      exact (hτ K S).2 _ (mem_formalFunctionals_inclusion_append G hf T) t)
    (fun k => IsPolynomialFamily.const (f k)) l
  convert h₀ using 1
  funext p
  rw [Finset.sum_eq_single p (fun i hi hne => ?_)
    (fun h => absurd (Finset.self_mem_range_succ p) h)]
  · simp
  · have : p - i ≠ 0 := by
      have := Finset.mem_range.1 hi
      omega
    simp only [if_neg this]
    simp [collapseField, splitSum, listKernelValue]

include hn

/-- **The coefficients of any truncation agree** with those of the series below it. -/
theorem agreeUpTo_markedPathSeries {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (K i : ℕ)
    (l : List (G.variables ι).Point) :
    AgreeUpTo K (markedPathSeries G τ i f l) (collapseField (liftKernel G (τ K i)) f l) := by
  intro j hj
  rw [markedPathSeries, PowerSeries.coeff_mk, ← sub_eq_zero, ← map_sub]
  refine ((isPolynomialFamily_markedKernel G τ V hτ j hf l).sub
    (isPolynomialFamily_markedKernel G τ V hτ K hf l)).coeff_eq_zero (fun t => ?_) i
  rw [map_sub, sub_eq_zero]
  exact ((agreeUpTo_markedSeries (V := V) (G := { G with eta := η t }) (lam := lam) (oN := oN) hn
    j f l) j le_rfl).symm.trans (agreeUpTo_markedSeries (V := V) (G := { G with eta := η t })
      (lam := lam) (oN := oN) hn K f l j hj)

/-- **A coefficient at one parameter** is a polynomial in the parameter. -/
theorem exists_coeff_markedSeries_eq_sum {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (l : List (G.variables ι).Point)
    (j : ℕ) (e : ℤ) :
    ∃ B, (∀ i, B ≤ i → (PowerSeries.coeff j (markedPathSeries G τ i f l)).coeff e = 0) ∧
      ∀ t : ℝ, (PowerSeries.coeff j (markedSeries V { G with eta := η t } lam oN f l)).coeff e =
        ∑ i ∈ Finset.range B,
          (t : ℂ) ^ i * (PowerSeries.coeff j (markedPathSeries G τ i f l)).coeff e := by
  obtain ⟨Q, hQ, hev⟩ := isPolynomialFamily_markedKernel G τ V hτ j hf l
  dsimp only at hev
  refine ⟨Q.natDegree + 1, fun i hi => ?_, fun t => ?_⟩
  · rw [markedPathSeries, PowerSeries.coeff_mk, ← congrFun hQ i,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi)]
    simp
  · rw [agreeUpTo_markedSeries (V := V) (G := { G with eta := η t }) (lam := lam) (oN := oN) hn
      j f l j le_rfl, hev t,
      Polynomial.eval_eq_sum_range]
    simp only [← map_pow, mul_comm _ (algebraMap ℝ StateRing _), ← Algebra.smul_def, map_sum,
      PowerSeries.coeff_smul, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Complex.real_smul,
      Complex.ofReal_pow, congrFun hQ, markedPathSeries, PowerSeries.coeff_mk]

/-- A coefficient comes from some parameter. -/
theorem exists_coeff_markedSeries_ne_zero {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) {i j : ℕ}
    {l : List (G.variables ι).Point} {e : ℤ}
    (hne : (PowerSeries.coeff j (markedPathSeries G τ i f l)).coeff e ≠ 0) :
    ∃ t : ℝ,
      (PowerSeries.coeff j (markedSeries V { G with eta := η t } lam oN f l)).coeff e ≠ 0 := by
  obtain ⟨B, hB, hev⟩ := exists_coeff_markedSeries_eq_sum G τ V hτ hn hf l j e
  by_contra h
  simp only [not_exists, not_not] at h
  exact hne (eq_zero_of_forall_sum_pow
    (c := fun i => (PowerSeries.coeff j (markedPathSeries G τ i f l)).coeff e)
    (fun t => (hev t).symm.trans (h t)) (not_le.1 fun hle => hne (hB i hle)))

variable [Fintype ι] (h3 : ∀ t, 3 ≤ V.arity t)
  (hsym : ∀ (t : ℝ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
    IsSymmetricFunctional (G := G) (markedSeries V { G with eta := η t } lam oN f))

include hsym in
omit [Fintype ι] in
/-- **The coefficients keep the symmetric functionals** when the series do at every parameter. -/
theorem isSymmetricFunctional_markedPathSeries {f : List (G.variables ι).Point → StateRing}
    (hf : IsSymmetricFunctional f) (i : ℕ) :
    IsSymmetricFunctional (markedPathSeries G τ i f) := by
  refine isSymmetricFunctional_of_relations fun m r hr => PowerSeries.ext fun j => ?_
  rw [map_zero]
  have hfam := IsPolynomialFamily.listSum r
    (φ := fun t e => e.1 * collapseField (markedKernel V { G with eta := η t } lam oN j) f e.2)
    (a := fun i e => e.1 * collapseField (liftKernel G (τ j i)) f e.2) fun e _ =>
      (isPolynomialFamily_markedKernel G τ V hτ j hf.1 e.2).constMul _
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
      simp only [markedPathSeries, PowerSeries.coeff_mk, hx2]
    · rw [(hr.1 e he).2 _ hx0, zero_mul, zero_mul]
  · have hΩ := AgreeUpTo.list_sum r (fun e _ =>
      (agreeUpTo_markedSeries (V := V) (G := { G with eta := η t }) (lam := lam) (oN := oN) hn j f
        e.2).mul_left e.1) j le_rfl
    refine hΩ.symm.trans ?_
    exact (congrArg (PowerSeries.coeff j) (hr.2 _ (hsym t f hf))).trans (map_zero _)

include h3 in
/-- The bounds on a nonzero contribution. -/
theorem bounds_of_coeff_markedPathSeries_ne_zero
    {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) {c : ℤ}
    (hc : HasOrderAtLeast listWeight c F) {i j : ℕ} {l : List (G.variables ι).Point} {a e : ℤ}
    (hne : (PowerSeries.coeff j (markedPathSeries G τ i (orderPart F a) l)).coeff e ≠ 0) :
    |e - a| ≤ 3 * ((j * maxArity V : ℕ) : ℤ) + 3 * (letterCount l : ℤ) + j + 1 ∧
      1 ≤ j ∧ c + j ≤ 2 * e + listWeight l := by
  obtain ⟨t, ht⟩ := exists_coeff_markedSeries_ne_zero G τ V hτ hn
    (ResidualStates.orderPart_mem hF a) hne
  exact order_of_coeff_markedSeries_ne_zero (G := { G with eta := η t }) hn h3 hF hc ht

include h3 hsym in
/-- **The coefficients raise the order with the vertices.** -/
theorem isVertexRaising_markedPathSeries (i : ℕ) :
    IsVertexRaising 0 (markedPathSeries G τ i) where
  mem f hf := isSymmetricFunctional_markedPathSeries G τ V hτ hn hsym hf i
  combinations K l := by
    obtain ⟨p, -, hp⟩ := isCombination_collapseField_apply (liftKernel G (τ K i)) l
    refine ⟨p, fun f hf j hj => ?_⟩
    rw [agreeUpTo_markedPathSeries G τ V hτ hn hf.1 K i l j hj]
    exact congrArg (PowerSeries.coeff j) (hp f)
  range j l := by
    refine ⟨3 * ((j * maxArity V : ℕ) : ℤ) + 3 * (letterCount l : ℤ) + j + 1,
      fun F hF a e hne => ?_⟩
    obtain ⟨c, hc⟩ := hF.1.2
    exact (bounds_of_coeff_markedPathSeries_ne_zero G τ V hτ hn h3 hF.1.1 hc hne).1
  raise F hF c hc a j l e hne := by
    have := (bounds_of_coeff_markedPathSeries_ne_zero G τ V hτ hn h3 hF.1.1 hc hne).2.2
    omega

include h3 in
/-- The contributions of all powers to one coefficient lie in a finite set. -/
theorem exists_finset_markedPathSeries {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) {c : ℤ}
    (hc : HasOrderAtLeast listWeight c F) (l : List (G.variables ι).Point) (e : ℤ) :
    ∃ (Q : Finset (ℤ × ℕ)) (B : ℕ),
      (∀ i p, (PowerSeries.coeff p.2 (markedPathSeries G τ i (orderPart F p.1) l)).coeff e ≠ 0 →
        p ∈ Q ∧ i < B) ∧
      ∀ t : ℝ, (Function.support fun p : ℤ × ℕ => (PowerSeries.coeff p.2
          (markedSeries V { G with eta := η t } lam oN (orderPart F p.1) l)).coeff e) ⊆ ↑Q ∧
        ∀ p : ℤ × ℕ, (PowerSeries.coeff p.2
          (markedSeries V { G with eta := η t } lam oN (orderPart F p.1) l)).coeff e =
            ∑ i ∈ Finset.range B, (t : ℂ) ^ i *
              (PowerSeries.coeff p.2 (markedPathSeries G τ i (orderPart F p.1) l)).coeff e := by
  set J := (2 * e + listWeight l - c).toNat
  set R : ℤ := 3 * ((J * maxArity V : ℕ) : ℤ) + 3 * (letterCount l : ℤ) + J + 1 with hR
  set Q := Finset.Icc (e - R) (e + R) ×ˢ Finset.range (J + 1) with hQdef
  have hmem : ∀ {a : ℤ} {j : ℕ},
      |e - a| ≤ 3 * ((j * maxArity V : ℕ) : ℤ) + 3 * (letterCount l : ℤ) + j + 1 →
      c + j ≤ 2 * e + listWeight l → (a, j) ∈ Q := by
    intro a j habs hle
    have hJ : j ≤ J := by omega
    have hmul : j * maxArity V ≤ J * maxArity V := Nat.mul_le_mul_right _ hJ
    obtain ⟨h₁, h₂⟩ := abs_le.1 habs
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_range.2 ?_⟩ <;> omega
  choose B hB hev using fun p : ℤ × ℕ => exists_coeff_markedSeries_eq_sum G τ V hτ hn
    (f := orderPart F p.1) (ResidualStates.orderPart_mem hF p.1) l p.2 e
  have hmem' : ∀ i p,
      (PowerSeries.coeff p.2 (markedPathSeries G τ i (orderPart F p.1) l)).coeff e ≠ 0 →
        p ∈ Q ∧ i < Q.sup B := fun i p hne => by
    obtain ⟨h₁, -, h₂⟩ := bounds_of_coeff_markedPathSeries_ne_zero G τ V hτ hn h3 hF hc hne
    exact ⟨hmem h₁ h₂, (not_le.1 fun hle => hne (hB p i hle)).trans_le
      (Finset.le_sup (hmem h₁ h₂))⟩
  refine ⟨Q, Q.sup B, hmem', fun t => ⟨fun p hp => ?_, fun p => ?_⟩⟩
  · obtain ⟨h₁, -, h₂⟩ := order_of_coeff_markedSeries_ne_zero (G := { G with eta := η t }) hn h3 hF
      hc hp
    exact Finset.mem_coe.2 (hmem h₁ h₂)
  · rw [hev p t, ← finsum_eq_finsetSum_of_support_subset (s := Finset.range (B p))
        (fun i => (t : ℂ) ^ i *
          (PowerSeries.coeff p.2 (markedPathSeries G τ i (orderPart F p.1) l)).coeff e)
        fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun hle =>
          right_ne_zero_of_mul hi (hB p i hle))),
      finsum_eq_finsetSum_of_support_subset]
    exact fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (hmem' i p (right_ne_zero_of_mul hi)).2)

include h3 in
/-- **The action on Laurent series**: the operator of a series of coefficients `L` that are those of
the marked faces at each parameter, plus the product with a constant series. -/
theorem exists_isFormalImage_markedPathSeries (hincl : G.incl = P.incl)
    (heta : ∀ t, IsSmoothOnTwoPoints P (η t)) (hA : IsClopen G.aPart)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (hwords : ∀ t, HasBoundedWords V { G with eta := η t })
    {L : ℕ → OperatorCoefficients n P.N ι} (hL : IsPolynomialGenerator G.aPart L)
    (hLt : ∀ t, timeCoefficient L t = markedCoefficient V { G with eta := η t } hA lam oN) :
    ∃ z : ℕ → LaurentSeries ℂ, ∀ i,
      ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg,
        IsFormalImage (markedPathSeries G τ i) F
          (functionalOfValues (seriesOperator oN (L i) F) + z i • F) := by
  classical
  -- the constant series at each parameter
  choose w hw using fun t => exists_isFormalImage_markedSeries (V := V) (lam := lam) (oN := oN)
    (G := { G with eta := η t }) hincl (heta t) hA hlam hq h3 (hwords t) hn
  let D : ℕ → (List (G.variables ι).Point → LaurentSeries ℂ) → List (G.variables ι).Point → ℤ → ℂ :=
    fun i F l e => (∑ᶠ p : ℤ × ℕ,
      (PowerSeries.coeff p.2 (markedPathSeries G τ i (orderPart F p.1) l)).coeff e) -
        seriesOperator oN (L i) F l e
  have hD : ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg, ∀ l e, ∃ B,
      (∀ i, B ≤ i → D i F l e = 0) ∧
        ∀ t : ℝ, ∑ i ∈ Finset.range B, (t : ℂ) ^ i * D i F l e = (w t * F l).coeff e := by
    intro F hF l e
    obtain ⟨c, hc⟩ := hF.1.2
    obtain ⟨Q, B₁, hQ, hev⟩ :=
      exists_finset_markedPathSeries G τ V hτ hn h3 hF.1.1 hc (lam := lam) (oN := oN) l e
    have h1 := (seriesOperator_timeCoefficient (oN := oN) hL hF.1.1 hc 1 l e).1
    obtain ⟨B₂, hB₂⟩ := h1.bddAbove
    set B := max B₁ (B₂ + 1) with hBdef
    have hg : ∀ i, B ≤ i → ∀ p : ℤ × ℕ,
        (PowerSeries.coeff p.2 (markedPathSeries G τ i (orderPart F p.1) l)).coeff e = 0 :=
      fun i hi p => by
        by_contra hne
        have := (hQ i p hne).2
        omega
    have hs : ∀ i, B ≤ i → seriesOperator oN (L i) F l e = 0 := fun i hi => by
      by_contra hne
      have := hB₂ (show i ∈ Function.support _ by simpa using hne)
      omega
    refine ⟨B, fun i hi => ?_, fun t => ?_⟩
    · simp only [D, hs i hi, finsum_eq_zero_of_forall_eq_zero (hg i hi), sub_zero]
    have him := (hw t F hF l e).2
    rw [Pi.add_apply, HahnSeries.coeff_add, Pi.smul_apply, smul_eq_mul,
      coeff_functionalOfValues_seriesOperator (isSimpleGenerator_markedCoefficient (G :=
        { G with eta := η t }) hincl (heta t) hA hlam hq h3 (hwords t)) hF.1.1 hc, ← hLt t,
      (seriesOperator_timeCoefficient (oN := oN) hL hF.1.1 hc t l e).2,
      finsum_eq_finsetSum_of_support_subset (s := Q) _ (hev t).1,
      finsum_eq_finsetSum_of_support_subset (s := Finset.range B)
        (fun i => (t : ℂ) ^ i * seriesOperator oN (L i) F l e) fun i hi =>
        Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun hle =>
          right_ne_zero_of_mul hi (hs i hle))),
      Finset.sum_congr rfl fun p _ => (hev t).2 p, Finset.sum_comm,
      Finset.sum_subset (Finset.range_mono (le_max_left B₁ (B₂ + 1))) fun i _ hi =>
        Finset.sum_eq_zero fun p _ => by
          by_contra hne
          exact hi (Finset.mem_range.2 (hQ i p (right_ne_zero_of_mul hne)).2)] at him
    simp only [← hBdef] at him
    rw [add_comm, ← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib] at him
    rw [him]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [D]
    rw [finsum_eq_finsetSum_of_support_subset (s := Q) _ fun p hp => Finset.mem_coe.2 (hQ i p hp).1,
      mul_sub, Finset.mul_sum]
  -- the constant series of each power
  set F₀ := unitFunctional (G.variables ι) with hF₀def
  have hF₀ := unitFunctional_mem (ι := ι) G
  obtain ⟨c₀, hc₀⟩ := hF₀.1.2
  set low := (c₀ - listWeight ([] : List (G.variables ι).Point)) / 2 - 1 with hlow
  have hDlow : ∀ i b, b < low → D i F₀ [] b = 0 := fun i b hb => by
    simp only [D]
    rw [seriesOperator_eq_zero_of_le oN (hL.simple i) hF₀.1.1 hc₀ [] b (by omega),
      finsum_eq_zero_of_forall_eq_zero fun p => ?_, sub_zero]
    by_contra hne
    have := (bounds_of_coeff_markedPathSeries_ne_zero G τ V hτ hn h3 hF₀.1.1 hc₀ hne).2
    omega
  have hbdd : ∀ i, BddBelow (Function.support (D i F₀ [])) := fun i =>
    ⟨low, fun b hb => not_lt.1 fun hlt => hb (hDlow i b hlt)⟩
  refine ⟨fun i => HahnSeries.ofSuppBddBelow _ (hbdd i), fun i F hF l e => ?_⟩
  obtain ⟨c, hc⟩ := hF.1.2
  obtain ⟨Q, B₁, hQ, -⟩ :=
    exists_finset_markedPathSeries G τ V hτ hn h3 hF.1.1 hc (lam := lam) (oN := oN) l e
  refine ⟨Q.finite_toSet.subset fun p hp => (hQ i p hp).1, ?_⟩
  rw [Pi.add_apply, HahnSeries.coeff_add, Pi.smul_apply, smul_eq_mul,
    coeff_functionalOfValues_seriesOperator (hL.simple i) hF.1.1 hc]
  -- uniqueness of the coefficients
  set top := (2 * e + listWeight l - c) / 2
  obtain ⟨B₀, hB₀, hpoly₀⟩ := hD F hF l e
  choose B hB hpoly using fun b => hD F₀ hF₀ [] b
  set N := max (i + 1) (max B₀ ((Finset.Icc low top).sup B))
  have hvanish : ∀ t b, b < low → (w t).coeff b = 0 := fun t b hb => by
    have h := hpoly b t
    rw [Finset.sum_eq_zero fun k _ => by rw [hDlow k b hb, mul_zero]] at h
    simp only [hF₀def, unitFunctional, if_true,
      mul_one] at h
    exact h.symm
  have hfl : ∀ a, top < a → (F l).coeff (e - a) = 0 := fun a ha => hc l (e - a) (by omega)
  have hzero := eq_zero_of_forall_sum_pow (B := N)
    (c := fun k => D k F l e - ∑ b ∈ Finset.Icc low top, D k F₀ [] b * (F l).coeff (e - b))
    (fun t => ?_) (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _))
  · rw [coeff_mul_eq_sum_Icc _ (F l) e low top (fun b hb => ?_) hfl]
    · simp only [D] at hzero
      exact (eq_add_of_sub_eq' (sub_eq_zero.1 hzero)).symm
    · exact hDlow i b hb
  · simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm (s := Finset.range N), ← Finset.sum_subset
      (Finset.range_mono ((le_max_left _ _).trans (le_max_right _ _) : B₀ ≤ N))
      fun k _ hk => by rw [hB₀ k (by simpa using hk), mul_zero], hpoly₀,
      coeff_mul_eq_sum_Icc (w t) (F l) e low top (hvanish t) hfl, sub_eq_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.sum_mul, ← Finset.sum_subset (Finset.range_mono
      ((Finset.le_sup hb).trans ((le_max_right _ _).trans (le_max_right _ _)) : B b ≤ N))
      fun k _ hk => by rw [hB b k (by simpa using hk), mul_zero], hpoly b t]
    simp [hF₀def, unitFunctional]

variable {G} in
omit hτ hn in
omit [Fintype ι] in
/-- **The operators keep the bounded symmetric functionals**, as the series do. -/
theorem mem_of_isFormalImage_add_smul {r : ℤ}
    {T : (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing}
    (hT : IsVertexRaising r T) {F E : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg) {z : LaurentSeries ℂ}
    (him : IsFormalImage T F (E + z • F)) :
    E ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg := by
  obtain ⟨c, hc⟩ := hF.1.2
  have hsymT : ∀ a, IsSymmetricFunctional (T (orderPart F a)) := fun a =>
    hT.mem _ (isSymmetricFunctional_orderPart hF.1.1 hF.2 a)
  have hord : HasOrderAtLeast listWeight (c + r) (E + z • F) := fun l e he => by
    rw [(him l e).2]
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    by_contra hne
    have := hT.raise F hF c hc p.1 p.2 l e hne
    omega
  have hsum : E + z • F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg :=
    ⟨⟨mem_formalFunctionals_of_isFormalImage him fun a => (hsymT a).1, c + r, hord⟩,
      isLetterSymmetric_of_isFormalImage him fun a => (hsymT a).2⟩
  simpa using Submodule.sub_mem _ hsum (Submodule.smul_mem _ z hF)

end QuantisationTheory.BVBFV
