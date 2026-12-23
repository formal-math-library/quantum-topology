/-
Subdivision keeps chains in a subspace, and small relative cycles.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Duality.UniversalCoefficient

/-!
# Small simplices relative to a subset

The subdivision operators send a chain carried by a subset `S` to chains carried by `S`.  So a
chain with boundary carried by `S` differs from a chain of small simplices with boundary carried
by `S` by a boundary and a chain carried by `S`.

## Main results

* `SingularSubdivision.SmallSupp.map_hop`: the operator of the small simplices theorem keeps
  chains that are small for any other family.
* `AlgebraicTopology.exists_small_boundary_eq_sub_sub`: the relative small simplices statement.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace SingularSubdivision

open Finsupp

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {𝒰 𝒱 : Set (Set X)}

/-- Subdivision keeps chains that are small for a family. -/
theorem SmallSupp.map_Sd {c : SChain X n} (hc : SmallSupp 𝒱 c) : SmallSupp 𝒱 (Sd X n c) := by
  refine hc.apply _ fun σ hσ => ?_
  rw [Sd_single]
  exact smallSupp_real σ _ fun w _ => hσ.comp _

/-- Iterated subdivision keeps chains that are small for a family. -/
theorem SmallSupp.map_Sd_iterate {c : SChain X n} (hc : SmallSupp 𝒱 c) (j : ℕ) :
    SmallSupp 𝒱 ((Sd X n)^[j] c) := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.map_Sd

/-- The operator of the small simplices theorem for a family `𝒰` keeps chains that are small
for any family `𝒱`. -/
theorem SmallSupp.map_hop {c : SChain X n} (hc : SmallSupp 𝒱 c) :
    SmallSupp 𝒱 (hop 𝒰 n c) := by
  refine hc.apply _ fun σ hσ => ?_
  rw [hop_single, Dsum_apply]
  exact smallSupp_sum _ _ fun j _ => ((smallSupp_single hσ 1).map_Sd_iterate j).map_Th

/-- For every chain `c` of positive degree, `c - ∂ hop c - hop ∂ c` is small. -/
theorem smallSupp_sub_hop (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (c : SChain X (n + 1)) :
    SmallSupp 𝒰 (c - sbdry X (n + 1) (hop 𝒰 (n + 1) c) - hop 𝒰 n (sbdry X n c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simpa only [map_zero, sub_zero] using smallSupp_zero
  | add a b ha hb =>
    have h : a + b - sbdry X (n + 1) (hop 𝒰 (n + 1) (a + b)) - hop 𝒰 n (sbdry X n (a + b)) =
        (a - sbdry X (n + 1) (hop 𝒰 (n + 1) a) - hop 𝒰 n (sbdry X n a)) +
          (b - sbdry X (n + 1) (hop 𝒰 (n + 1) b) - hop 𝒰 n (sbdry X n b)) := by
      simp only [map_add]
      abel
    rw [h]
    exact ha.add hb
  | single σ a =>
    have h := (smallSupp_step h𝒰 σ).zsmul a
    rw [smul_sub, smul_sub, ← map_smul, ← map_smul, ← map_smul, ← map_smul,
      Finsupp.smul_single_one] at h
    exact h

end SingularSubdivision

namespace AlgebraicTopology

open SingularSubdivision

variable {X : Type u} [TopologicalSpace X]

/-- The operator on singular chains keeps the chains carried by a subset. -/
theorem singHop_mem_singularChainsIn (𝒰 : Set (Set X)) {S : Set X} {n : ℕ}
    {c : singularChain X n} (hc : c ∈ singularChainsIn X S n) :
    singHop (X := TopCat.of X) 𝒰 n c ∈ singularChainsIn X S (n + 1) := by
  rw [mem_singularChainsIn_iff] at hc ⊢
  intro τ hτ t
  have hsmall : SmallSupp ({S} : Set (Set X)) (chainEquiv (TopCat.of X) n c) := by
    intro σ hσ
    obtain ⟨σ', rfl⟩ := (simplexEquiv (TopCat.of X) n).surjective σ
    refine ⟨S, rfl, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hc σ' ((mem_support_chainEquiv (TopCat.of X) n c σ').2 hσ) s
  rw [mem_support_chainEquiv, chainEquiv_singHop] at hτ
  obtain ⟨V, rfl, hV⟩ := hsmall.map_hop _ hτ
  exact hV ⟨t, rfl⟩

/-- In positive degrees the chain `c - ∂ D c - D ∂ c`, for the operator `D` of the small
simplices theorem, consists of small simplices. -/
theorem exists_mem_of_mem_support_sub_singHop {𝒰 : Set (Set X)}
    (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) {n : ℕ} {c b v : singularChain X (n + 1)}
    (hb : b = singularChainBoundary X (n + 1 + 1) (singHop (X := TopCat.of X) 𝒰 (n + 1) c))
    (hv : v = singHop (X := TopCat.of X) 𝒰 n (singularChainBoundary X (n + 1) c))
    {τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌} (hτ : τ ∈ (c - b - v).support) :
    ∃ V ∈ 𝒰, ∀ t, SingularSimplex.toMap τ t ∈ V := by
  rw [mem_support_chainEquiv (TopCat.of X)] at hτ
  have h := smallSupp_sub_hop h𝒰 (chainEquiv (TopCat.of X) (n + 1) c)
  have he : chainEquiv (TopCat.of X) (n + 1) (c - b - v) =
      chainEquiv (TopCat.of X) (n + 1) c -
        sbdry _ (n + 1) (hop 𝒰 (n + 1) (chainEquiv (TopCat.of X) (n + 1) c)) -
          hop 𝒰 n (sbdry _ n (chainEquiv (TopCat.of X) (n + 1) c)) := by
    rw [map_sub, map_sub, hb, hv]
    refine congrArg₂ (fun x y => x - y) (congrArg₂ (fun x y => x - y) rfl ?_) ?_
    · exact (chainEquiv_intBoundary (TopCat.of X) (n + 1) _).trans
        (congrArg _ (chainEquiv_singHop (X := TopCat.of X) 𝒰 (n + 1) c))
    · exact (chainEquiv_singHop (X := TopCat.of X) 𝒰 n _).trans
        (congrArg _ (chainEquiv_intBoundary (TopCat.of X) n c))
  rw [he] at hτ
  obtain ⟨V, hV, hτV⟩ := h _ hτ
  exact ⟨V, hV, fun t => hτV ⟨t, rfl⟩⟩

/-- **Small simplices relative to a subset.**  A chain of positive degree with boundary carried
by `S` differs by a boundary and a chain carried by `S` from a chain with boundary carried by
`S` whose simplices are small for a family with interiors covering the space. -/
theorem exists_small_boundary_eq_sub_sub {S : Set X} {𝒰 : Set (Set X)}
    (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) {n : ℕ} {μ : singularChain X (n + 1)}
    (hμ : singularChainBoundary X (n + 1) μ ∈ singularChainsIn X S n) :
    ∃ μ' : singularChain X (n + 1),
      singularChainBoundary X (n + 1) μ' ∈ singularChainsIn X S n ∧
      (∀ τ ∈ μ'.support, ∃ V ∈ 𝒰, ∀ t, SingularSimplex.toMap τ t ∈ V) ∧
      ∃ v ∈ singularChainsIn X S (n + 1), ∃ w : singularChain X (n + 1 + 1),
        singularChainBoundary X (n + 1 + 1) w = μ - μ' - v := by
  classical
  let D := fun k => singHop (X := TopCat.of X) 𝒰 k
  let v : singularChain X (n + 1) := D n (singularChainBoundary X (n + 1) μ)
  have hv : v ∈ singularChainsIn X S (n + 1) := singHop_mem_singularChainsIn 𝒰 hμ
  let b : singularChain X (n + 1) := singularChainBoundary X (n + 1 + 1) (D (n + 1) μ)
  refine ⟨μ - b - v, ?_, ?_, v, hv, D (n + 1) μ, ?_⟩
  · have hb : singularChainBoundary X (n + 1) b = 0 :=
      singularChainBoundary_singularChainBoundary_succ (n + 1) (D (n + 1) μ)
    clear_value v b
    rw [map_sub, map_sub, hb, sub_zero]
    have hdv := singularChainBoundary_mem_singularChainsIn (n := n + 1) hv
    exact (singularChainsIn X S n).sub_mem hμ hdv
  · exact fun τ hτ => exists_mem_of_mem_support_sub_singHop h𝒰 rfl rfl hτ
  · change b = _
    abel

end AlgebraicTopology
