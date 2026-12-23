/-
Homology classes that are cap products of real cocycles with integral cycles.
-/
import Canon.Lemmas.AlgebraicTopology.CapCycle
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.Manifold.UnitCap
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Cap products of real cocycles with integral cycles, as homology classes

A real homology class is the cap product of a real cocycle `β` with an integral cycle `μ` when it
is the class of a cycle on which each cochain `φ` takes the value of `φ ⌣ β` on `μ`.  Over a
field homology classes are separated by cocycles, so the class is determined by the class of `β`
and by the homology class of `μ`.  A family of dual classes is therefore carried by a change of
basis to the family given by the inverse transposed matrix.

## Main results

* `AlgebraicTopology.eq_of_eval_eq_cup`: the cap product is well defined on classes.
* `AlgebraicTopology.eq_sum_smul_of_eval_eq_cup`: its linearity in the cocycle.
* `AlgebraicTopology.det_mul_det_eq_one_of_dual`: dual bases are changed contragrediently.
-/

open CategoryTheory Module
open scoped Matrix

noncomputable section

namespace AlgebraicTopology

variable {X : Type*} [TopologicalSpace X] {p q : ℕ}

/-- The values of a cocycle on two homologous chains are equal. -/
theorem linearCombination_eq_of_homologous {n : ℕ} {χ : singularCochain X ℝ n}
    (hχ : χ ∈ singularCocyclesB ℝ X ℝ n) {μ μ' : singularChain X n}
    (h : ∃ w : singularChain X (n + 1), singularChainBoundary X (n + 1) w = μ - μ') :
    Finsupp.linearCombination ℤ χ μ = Finsupp.linearCombination ℤ χ μ' := by
  obtain ⟨w, hw⟩ := h
  rw [← sub_eq_zero, ← map_sub, ← hw, ← linearCombination_singularCoboundary_eq (R := ℝ),
    mem_singularCocycles.1 hχ]
  simp

/-- A real homology class is determined by the values of the cocycles on it. -/
theorem eq_of_forall_kronecker_eq {n : ℕ} {y y' : (singularChainComplexB ℝ X).homology n}
    (h : ∀ φ : singularCocyclesB ℝ X ℝ n,
      singularCohomologyB.kronecker ℝ X ℝ n (Submodule.Quotient.mk φ) y =
        singularCohomologyB.kronecker ℝ X ℝ n (Submodule.Quotient.mk φ) y') : y = y' := by
  refine (sub_eq_zero).1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => ?_)
  obtain ⟨a, rfl⟩ := singularCohomologyB.kronecker_surjective_of_field ℝ X ℝ n f
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  exact ((singularCohomologyB.kronecker ℝ X ℝ n (Submodule.Quotient.mk φ)).map_sub y y').trans
    (sub_eq_zero.2 (h φ))

/-- A cocycle takes on a cap product the value of the cup product on the cycle. -/
theorem kronecker_of_eval_eq_cup {μ : singularChain X (p + q)} {β : singularCochain X ℝ q}
    {y : (singularChainComplexB ℝ X).homology p}
    (hy : ∃ c : (singularChainComplexB ℝ X).cycles p,
      ((singularChainComplexB ℝ X).homologyπ p).hom c = y ∧
        ∀ φ : singularCochain X ℝ p,
          singularChainEval ℝ p φ (((singularChainComplexB ℝ X).iCycles p).hom c) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) p q φ β) μ)
    (φ : singularCocyclesB ℝ X ℝ p) :
    singularCohomologyB.kronecker ℝ X ℝ p (Submodule.Quotient.mk φ) y =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) p q (φ : singularCochain X ℝ p) β) μ := by
  obtain ⟨c, rfl, hc⟩ := hy
  exact (singularCohomologyB.kronecker_mk_homologyπ ℝ φ c).trans (hc φ)

/-- The cup product with a cocycle of the same class takes the same value on a homologous
cycle. -/
theorem linearCombination_cochainCup_eq (φ : singularCocyclesB ℝ X ℝ (p + 1))
    {μ μ' : singularChain X (p + 1 + q)}
    (hμ : ∃ w : singularChain X (p + 1 + q + 1),
      singularChainBoundary X (p + 1 + q + 1) w = μ - μ')
    (hμ' : singularChainBoundary X (p + 1 + q) μ' = 0) {β β' : singularCocyclesB ℝ X ℝ q}
    (hβ : (Submodule.Quotient.mk β : singularCohomologyB ℝ X ℝ q) = Submodule.Quotient.mk β') :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (p + 1) q
        (φ : singularCochain X ℝ (p + 1)) (β : singularCochain X ℝ q)) μ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (p + 1) q
        (φ : singularCochain X ℝ (p + 1)) (β' : singularCochain X ℝ q)) μ' := by
  rw [linearCombination_eq_of_homologous
    (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2 β.2) hμ]
  have hb : ((β - β' : singularCocyclesB ℝ X ℝ q) : singularCochain X ℝ q) ∈
      singularCoboundariesB ℝ X ℝ q := by
    have h0 : (Submodule.Quotient.mk (β - β') : singularCohomologyB ℝ X ℝ q) = 0 := by
      rw [Submodule.Quotient.mk_sub, hβ, sub_self]
    exact singularCohomologyB.mk_eq_zero_iff.1 h0
  have hd := cochainCup_mem_singularCoboundaries_right (LinearMap.mul ℝ ℝ) φ.2 hb
  have hz : ∀ (n : ℕ) (χ : singularCochain X ℝ n), 0 < n →
      χ ∈ singularCoboundariesB ℝ X ℝ n → ∀ μ : singularChain X n,
        singularChainBoundary X n μ = 0 → Finsupp.linearCombination ℤ χ μ = 0 := by
    rintro (_ | n) χ hn hχ μ hμ
    · exact absurd hn (lt_irrefl 0)
    · obtain ⟨ψ, rfl⟩ := mem_singularCoboundaries_succ.1 hχ
      rw [linearCombination_singularCoboundary_eq (R := ℝ), hμ, map_zero]
  have := hz _ _ (by omega) hd μ' hμ'
  rw [AddSubgroupClass.coe_sub, map_sub, linearCombination_sub_fun, sub_eq_zero] at this
  exact this

/-- **The cap product is well defined on classes.**  Two classes of positive degree that are cap
products of cohomologous cocycles with homologous cycles are equal. -/
theorem eq_of_eval_eq_cup {μ μ' : singularChain X (p + 1 + q)}
    (hμ : ∃ w : singularChain X (p + 1 + q + 1),
      singularChainBoundary X (p + 1 + q + 1) w = μ - μ')
    (hμ' : singularChainBoundary X (p + 1 + q) μ' = 0) {β β' : singularCocyclesB ℝ X ℝ q}
    (hβ : (Submodule.Quotient.mk β : singularCohomologyB ℝ X ℝ q) = Submodule.Quotient.mk β')
    {y y' : (singularChainComplexB ℝ X).homology (p + 1)}
    (hy : ∃ c : (singularChainComplexB ℝ X).cycles (p + 1),
      ((singularChainComplexB ℝ X).homologyπ (p + 1)).hom c = y ∧
        ∀ φ : singularCochain X ℝ (p + 1),
          singularChainEval ℝ (p + 1) φ (((singularChainComplexB ℝ X).iCycles (p + 1)).hom c) =
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℝ ℝ) (p + 1) q φ (β : singularCochain X ℝ q)) μ)
    (hy' : ∃ c : (singularChainComplexB ℝ X).cycles (p + 1),
      ((singularChainComplexB ℝ X).homologyπ (p + 1)).hom c = y' ∧
        ∀ φ : singularCochain X ℝ (p + 1),
          singularChainEval ℝ (p + 1) φ (((singularChainComplexB ℝ X).iCycles (p + 1)).hom c) =
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℝ ℝ) (p + 1) q φ (β' : singularCochain X ℝ q)) μ') :
    y = y' :=
  eq_of_forall_kronecker_eq fun φ =>
    (kronecker_of_eval_eq_cup hy φ).trans
      ((linearCombination_cochainCup_eq φ hμ hμ' hβ).trans (kronecker_of_eval_eq_cup hy' φ).symm)

/-- A cocycle is cohomologous to the combination of the cocycles dual to a basis of homology
that has its values on the basis as coefficients. -/
theorem mk_eq_mk_sum_of_dual {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (x : Basis ι ℝ ((singularChainComplexB ℝ X).homology n)) (β : ι → singularCocyclesB ℝ X ℝ n)
    (hδ : ∀ i j, singularCohomologyB.kronecker ℝ X ℝ n (Submodule.Quotient.mk (β j)) (x i) =
      if i = j then 1 else 0) (γ : singularCocyclesB ℝ X ℝ n) :
    (Submodule.Quotient.mk γ : singularCohomologyB ℝ X ℝ n) = Submodule.Quotient.mk
      (∑ i, singularCohomologyB.kronecker ℝ X ℝ n (Submodule.Quotient.mk γ) (x i) • β i) := by
  refine singularCohomologyB.kronecker_injective_of_field ℝ X ℝ n (x.ext fun l => ?_)
  let L : singularCocyclesB ℝ X ℝ n →ₗ[ℝ] ℝ :=
    (LinearMap.applyₗ (x l)).comp
      ((singularCohomologyB.kronecker ℝ X ℝ n).comp (Submodule.mkQ _))
  have hL : ∀ i, L (β i) = if l = i then 1 else 0 := fun i => hδ l i
  have h1 : L (∑ i, singularCohomologyB.kronecker ℝ X ℝ n (Submodule.Quotient.mk γ) (x i) • β i) =
      L γ := by
    simp only [map_sum, map_smul, hL, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  exact h1.symm

/-- **Linearity of the cap product.**  If the classes `y i` are the cap products of cocycles
`β i` with a cycle `μ` and the classes of the `β i` are dual to a basis `x`, the cap product of a
cocycle `γ` with a homologous cycle is the combination of the `y i` with the values of `γ` on
the `x i` as coefficients. -/
theorem eq_sum_smul_of_eval_eq_cup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Basis ι ℝ ((singularChainComplexB ℝ X).homology q))
    {β : ι → singularCocyclesB ℝ X ℝ q}
    (hδ : ∀ i j, singularCohomologyB.kronecker ℝ X ℝ q (Submodule.Quotient.mk (β j)) (x i) =
      if i = j then 1 else 0)
    {μ μ' : singularChain X (p + 1 + q)}
    (hμ : ∃ w : singularChain X (p + 1 + q + 1),
      singularChainBoundary X (p + 1 + q + 1) w = μ' - μ)
    (hμ0 : singularChainBoundary X (p + 1 + q) μ = 0)
    {y : ι → (singularChainComplexB ℝ X).homology (p + 1)}
    (hy : ∀ i, ∃ c : (singularChainComplexB ℝ X).cycles (p + 1),
      ((singularChainComplexB ℝ X).homologyπ (p + 1)).hom c = y i ∧
        ∀ φ : singularCochain X ℝ (p + 1),
          singularChainEval ℝ (p + 1) φ (((singularChainComplexB ℝ X).iCycles (p + 1)).hom c) =
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℝ ℝ) (p + 1) q φ (β i : singularCochain X ℝ q)) μ)
    {γ : singularCocyclesB ℝ X ℝ q} {z : (singularChainComplexB ℝ X).homology (p + 1)}
    (hz : ∃ c : (singularChainComplexB ℝ X).cycles (p + 1),
      ((singularChainComplexB ℝ X).homologyπ (p + 1)).hom c = z ∧
        ∀ φ : singularCochain X ℝ (p + 1),
          singularChainEval ℝ (p + 1) φ (((singularChainComplexB ℝ X).iCycles (p + 1)).hom c) =
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℝ ℝ) (p + 1) q φ (γ : singularCochain X ℝ q)) μ') :
    z = ∑ i, singularCohomologyB.kronecker ℝ X ℝ q (Submodule.Quotient.mk γ) (x i) • y i := by
  refine eq_of_forall_kronecker_eq fun φ => ?_
  rw [kronecker_of_eval_eq_cup hz φ,
    linearCombination_cochainCup_eq φ hμ hμ0 (mk_eq_mk_sum_of_dual x β hδ γ)]
  erw [map_sum]
  have hL : ∀ v : singularCochain X ℝ q,
      Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℝ ℝ) (p + 1) q (φ : singularCochain X ℝ (p + 1)) v) μ =
        μ.sum fun σ m => m •
          cochainCup (LinearMap.mul ℝ ℝ) (p + 1) q (φ : singularCochain X ℝ (p + 1)) v σ :=
    fun v => Finsupp.linearCombination_apply ℤ μ
  rw [hL, Submodule.coe_sum]
  simp only [Submodule.coe_smul, map_sum, map_smul]
  rw [Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_smul, kronecker_of_eval_eq_cup (hy i) φ, hL]
  simp only [Finsupp.sum, smul_eq_mul, zsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- **Dual bases change contragrediently.**  If `(x, y)` and `(x', y')` are two pairs of bases in
which the second is formed by the cap products with homologous cycles of cocycles dual to the
first, the determinant of `x'` in `x` times that of `y'` in `y` is one. -/
theorem det_mul_det_eq_one_of_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x x' : Basis ι ℝ ((singularChainComplexB ℝ X).homology q))
    (y y' : Basis ι ℝ ((singularChainComplexB ℝ X).homology (p + 1)))
    {μ μ' : singularChain X (p + 1 + q)}
    (hμ : ∃ w : singularChain X (p + 1 + q + 1),
      singularChainBoundary X (p + 1 + q + 1) w = μ' - μ)
    (hμ0 : singularChainBoundary X (p + 1 + q) μ = 0)
    {β β' : ι → singularCocyclesB ℝ X ℝ q}
    (hδ : ∀ i j, singularCohomologyB.kronecker ℝ X ℝ q (Submodule.Quotient.mk (β j)) (x i) =
      if i = j then 1 else 0)
    (hδ' : ∀ i j, singularCohomologyB.kronecker ℝ X ℝ q (Submodule.Quotient.mk (β' j)) (x' i) =
      if i = j then 1 else 0)
    (hy : ∀ i, ∃ c : (singularChainComplexB ℝ X).cycles (p + 1),
      ((singularChainComplexB ℝ X).homologyπ (p + 1)).hom c = y i ∧
        ∀ φ : singularCochain X ℝ (p + 1),
          singularChainEval ℝ (p + 1) φ (((singularChainComplexB ℝ X).iCycles (p + 1)).hom c) =
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℝ ℝ) (p + 1) q φ (β i : singularCochain X ℝ q)) μ)
    (hy' : ∀ i, ∃ c : (singularChainComplexB ℝ X).cycles (p + 1),
      ((singularChainComplexB ℝ X).homologyπ (p + 1)).hom c = y' i ∧
        ∀ φ : singularCochain X ℝ (p + 1),
          singularChainEval ℝ (p + 1) φ (((singularChainComplexB ℝ X).iCycles (p + 1)).hom c) =
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℝ ℝ) (p + 1) q φ (β' i : singularCochain X ℝ q)) μ') :
    x.det x' * y.det y' = 1 := by
  let C : Matrix ι ι ℝ := Matrix.of fun i j =>
    singularCohomologyB.kronecker ℝ X ℝ q (Submodule.Quotient.mk (β' j)) (x i)
  have hY : y.toMatrix y' = C := by
    ext i j
    rw [Basis.toMatrix_apply, eq_sum_smul_of_eval_eq_cup x hδ hμ hμ0 hy (hy' j)]
    simp [C, map_sum, map_smul, Finsupp.single_apply]
  have hXC : (x.toMatrix x')ᵀ * C = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hδ' i j]
    have h1 := congrArg (singularCohomologyB.kronecker ℝ X ℝ q (Submodule.Quotient.mk (β' j)))
      (x.sum_repr (x' i))
    erw [map_sum] at h1
    refine (Finset.sum_congr rfl fun l _ => ?_).trans h1
    erw [map_smul]
    simp [C, Basis.toMatrix_apply]
  rw [Basis.det_apply, Basis.det_apply, hY, ← Matrix.det_transpose (x.toMatrix x'),
    ← Matrix.det_mul, hXC, Matrix.det_one]

end AlgebraicTopology
