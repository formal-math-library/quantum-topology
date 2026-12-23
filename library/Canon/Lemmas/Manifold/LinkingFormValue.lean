/-
Values of the linking form: symmetry and uniqueness.
-/
import Canon.Lemmas.AlgebraicTopology.BocksteinReduction
import Canon.Lemmas.AlgebraicTopology.CapCycle
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Manifold.LinkingForm

/-!
# Values of the linking form

`Manifold.IsLinkingValue` is given by choices of a fundamental cycle, cochains and cap products.
This file shows that the value does not depend on them and is symmetric in dimension three.

## Main results

* `Manifold.isLinkingValue_of_capProducts`: cap products give a value.
* `Manifold.IsLinkingValue.unique`: there is at most one value.
* `Manifold.isLinkingValue_iff_swap`: symmetry in degree one.
-/

noncomputable section

open scoped Manifold
open CategoryTheory AlgebraicTopology

universe u

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A linking value is the pairing with the second class of a Bockstein preimage of the class
whose cap product gives the first. -/
theorem IsLinkingValue.exists_capProduct (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) :
    ∃ (μ : singularChain M (k + (k + 1))) (α : singularCochain M ℤ (k + 1))
      (γ : singularCochain M ℚ k) (b : singularCocyclesB ℤ M (AddCircle (1 : ℚ)) k)
      (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).cycles k),
      IsFundamentalCycle o μ ∧
        (∀ σ, singularCoboundary ℤ M ℚ k γ σ = (α σ : ℚ)) ∧
        (∀ σ, (b : singularCochain M (AddCircle (1 : ℚ)) k) σ = ((γ σ : ℚ) : AddCircle (1 : ℚ))) ∧
        (∀ φ : singularCochain M ℤ k,
          singularChainEval ℤ k φ
              (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
                (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).iCycles k).hom c) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ) ∧
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c = y ∧
        q = singularCohomologyB.kronecker ℤ M (AddCircle (1 : ℚ)) k
          (Submodule.Quotient.mk b) z := by
  obtain ⟨-, -, -, -, -, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', rfl, rfl⟩ := h
  obtain ⟨b, hb⟩ := exists_singularCocycles_eq_coe α γ hγ
  refine ⟨μ, α, γ, b, c, hμ, hγ, fun σ => congrFun hb σ, hc, hcy, ?_⟩
  rw [singularCohomologyB.kronecker_mk_homologyπ,
    singularChainEval_eq_linearCombination_cochainCup α' μ _ hc' _, hb]

/-- Cap products with a fundamental cycle give a linking value, the pairing of the reduced
rational cochain with the second cycle. -/
theorem isLinkingValue_of_capProducts (o : Orientation I M) {k : ℕ} [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] (μ : singularChain M (k + (k + 1))) (hμ : IsFundamentalCycle o μ)
    (α α' : singularCochain M ℤ (k + 1)) (γ γ' : singularCochain M ℚ k)
    (b : singularCocyclesB ℤ M (AddCircle (1 : ℚ)) k)
    (c c' : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).cycles k)
    (hγ : ∀ σ, singularCoboundary ℤ M ℚ k γ σ = (α σ : ℚ))
    (hγ' : ∀ σ, singularCoboundary ℤ M ℚ k γ' σ = (α' σ : ℚ))
    (hb : ∀ σ, (b : singularCochain M (AddCircle (1 : ℚ)) k) σ = ((γ σ : ℚ) : AddCircle (1 : ℚ)))
    (hc : ∀ φ : singularCochain M ℤ k,
      singularChainEval ℤ k φ
          (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).iCycles k).hom c) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ)
    (hc' : ∀ φ : singularCochain M ℤ k,
      singularChainEval ℤ k φ
          (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).iCycles k).hom c') =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α') μ)
    (hy : IsOfFinAddOrder
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c))
    (hz : IsOfFinAddOrder
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c')) :
    IsLinkingValue o
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c)
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c')
      (singularCohomologyB.kronecker ℤ M (AddCircle (1 : ℚ)) k (Submodule.Quotient.mk b)
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c')) := by
  refine ⟨inferInstance, inferInstance, inferInstance, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ,
    hγ', hc, rfl, hc', rfl, ?_⟩
  have hb' : (b : singularCochain M (AddCircle (1 : ℚ)) k) =
      fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)) := funext hb
  rw [singularCohomologyB.kronecker_mk_homologyπ,
    singularChainEval_eq_linearCombination_cochainCup α' μ _ hc' _, hb']

/-- The linking form is symmetric up to the sign of the degree. -/
theorem IsLinkingValue.symm (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) :
    IsLinkingValue o z y ((-1 : ℤ) ^ (k + 1) • q) := by
  obtain ⟨h1, h2, h3, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', hcz, rfl⟩ := h
  have := h3
  obtain ⟨b, hb⟩ := exists_singularCocycles_eq_coe α γ hγ
  obtain ⟨b', hb'⟩ := exists_singularCocycles_eq_coe α' γ' hγ'
  refine ⟨h1, h2, h3, hz, hy, μ, α', α, γ', γ, c', c, hμ, hγ', hγ, hc', hcz, hc, hcy, ?_⟩
  rw [← hb, ← hb']
  exact (linearCombination_cochainCup_symm μ hμ.boundary_eq_zero α α' γ γ' b b' hγ hγ'
    (fun σ => congrFun hb σ) (fun σ => congrFun hb' σ)).symm

/-- In degree one the linking form is symmetric. -/
theorem isLinkingValue_iff_swap (o : Orientation I M)
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) : IsLinkingValue o y z q ↔ IsLinkingValue o z y q :=
  ⟨fun h => by simpa using IsLinkingValue.symm o y z q h,
    fun h => by simpa using IsLinkingValue.symm o z y q h⟩

end General

section Unique

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Every admissible choice of the cycle and the cochains computes the value. -/
theorem IsLinkingValue.eq_kronecker (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q)
    (μ : singularChain M (k + (k + 1))) (α : singularCochain M ℤ (k + 1))
    (γ : singularCochain M ℚ k) (b : singularCocyclesB ℤ M (AddCircle (1 : ℚ)) k)
    (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).cycles k)
    (hμ : IsFundamentalCycle o μ)
    (hγ : ∀ σ, singularCoboundary ℤ M ℚ k γ σ = (α σ : ℚ))
    (hb : ∀ σ, (b : singularCochain M (AddCircle (1 : ℚ)) k) σ = ((γ σ : ℚ) : AddCircle (1 : ℚ)))
    (hc : ∀ φ : singularCochain M ℤ k,
      singularChainEval ℤ k φ
          (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).iCycles k).hom c) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ)
    (hcy : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).homologyπ k).hom c = y) :
    q = singularCohomologyB.kronecker ℤ M (AddCircle (1 : ℚ)) k (Submodule.Quotient.mk b) z := by
  obtain ⟨h1, h2, h3, -, -, μ₁, α₁, α₁', γ₁, γ₁', c₁, c₁', hμ₁, hγ₁, hγ₁', hc₁, hcy₁, hc₁', rfl,
    rfl⟩ := h
  have := h1
  have := h2
  have := h3
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hμ.1]; omega)
  obtain ⟨b₁, hb₁⟩ := exists_singularCocycles_eq_coe α₁ γ₁ hγ₁
  obtain ⟨b₁', hb₁'⟩ := exists_singularCocycles_eq_coe α₁' γ₁' hγ₁'
  obtain ⟨w, hw⟩ := hμ₁.exists_boundary_eq_sub hμ
  have hα₁' := mem_singularCocycles_of_singularCoboundary_eq α₁' γ₁' hγ₁'
  -- the pairing with `z` as a cup product on `μ₁`, then on `μ`
  have s1 := singularChainEval_eq_linearCombination_cochainCup α₁' μ₁ _ hc₁'
    (b : singularCochain M (AddCircle (1 : ℚ)) k)
  have s2 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (b : singularCochain M (AddCircle (1 : ℚ)) k) α₁') μ =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (b : singularCochain M (AddCircle (1 : ℚ)) k) α₁') μ₁ :=
    linearCombination_eq_of_singularChainBoundary_eq_sub
      (cochainCup_mem_singularCocycles _ b.2 hα₁') w hw
  -- symmetry on `μ` and on `μ₁`
  have s3 := linearCombination_cochainCup_symm μ hμ.boundary_eq_zero α α₁' γ γ₁' b b₁' hγ hγ₁' hb
    (fun σ => congrFun hb₁' σ)
  have s5 := linearCombination_cochainCup_symm μ₁ hμ₁.boundary_eq_zero α₁ α₁' γ₁ γ₁' b₁ b₁' hγ₁
    hγ₁' (fun σ => congrFun hb₁ σ) (fun σ => congrFun hb₁' σ)
  -- both cap products represent `y`
  have e1 := singularChainEval_eq_linearCombination_cochainCup α μ _ hc
    (b₁' : singularCochain M (AddCircle (1 : ℚ)) k)
  have e2 := singularChainEval_eq_linearCombination_cochainCup α₁ μ₁ _ hc₁
    (b₁' : singularCochain M (AddCircle (1 : ℚ)) k)
  have s4 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (b₁' : singularCochain M (AddCircle (1 : ℚ)) k) α) μ =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (b₁' : singularCochain M (AddCircle (1 : ℚ)) k) α₁) μ₁ := by
    rw [← e1, ← e2, ← singularCohomologyB.kronecker_mk_homologyπ,
      ← singularCohomologyB.kronecker_mk_homologyπ, hcy, hcy₁]
  rw [singularCohomologyB.kronecker_mk_homologyπ, s1, ← s2, ← hb₁]
  have h4 := congrArg (fun x => (-1 : ℤ) ^ (k + 1) • x) (s3.symm.trans (s4.trans s5))
  simp only [smul_smul, ← mul_pow, mul_neg, mul_one, neg_neg, one_pow, one_smul] at h4
  exact h4.symm

/-- There is at most one linking value. -/
theorem IsLinkingValue.unique {o : Orientation I M} {k : ℕ}
    {y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    {q q' : AddCircle (1 : ℚ)} (h : IsLinkingValue o y z q) (h' : IsLinkingValue o y z q') :
    q = q' := by
  obtain ⟨μ, α, γ, b, c, hμ, hγ, hb, hc, hcy, rfl⟩ := IsLinkingValue.exists_capProduct o y z q' h'
  exact IsLinkingValue.eq_kronecker o y z q h μ α γ b c hμ hγ hb hc hcy

end Unique

end Manifold

end
