/-
The cup product of classes that vanish on the two sets of an open cover.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# Cup products over an open cover

If a class is exact on an open set `U` and another one on an open set `V`, and `U ∪ V` is the
whole space, then their cup product is exact.

## Main results

* `AlgebraicTopology.exists_relativeCocycle_sub_mem_of_restrict_eq`: a cocycle exact on a subset
  is cohomologous to a relative one.
* `AlgebraicTopology.cochainCup_mem_relativeCoboundaries_empty_of_cover`: the cup product is
  exact.
-/

universe u

noncomputable section

namespace AlgebraicTopology

variable {R : Type u} [CommRing R] {X : Type u} [TopologicalSpace X] {A B C : Type u}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- A cochain of any positive degree is relative to the empty set. -/
theorem mem_relativeCochains_empty {n : ℕ} (φ : singularCochain X A n) :
    φ ∈ relativeCochains R X A (∅ : Set X) n :=
  mem_relativeCochains_iff_forall.2 fun _ hσ => (hσ (Classical.arbitrary _)).elim

/-- A cochain whose restriction to a subset is zero is relative to it. -/
private theorem mem_relativeCochains_of_restrict_eq_zero {U : Set X} {n : ℕ}
    {φ : singularCochain X A n}
    (h : singularCochainMap R A n ((ContinuousMap.id X).restrict U) φ = 0) :
    φ ∈ relativeCochains R X A U n :=
  LinearMap.mem_ker.2 h

/-- A cocycle that is exact on a subset is cohomologous to a cocycle relative to it. -/
theorem exists_relativeCocycle_sub_mem_of_restrict_eq {U : Set X} {n : ℕ}
    {φ : singularCochain X A (n + 1)} (hφ : φ ∈ singularCocyclesB R X A (n + 1))
    {ζ : singularCochain U A n} (h : singularCoboundary R U A n ζ =
      singularCochainMap R A (n + 1) ((ContinuousMap.id X).restrict U) φ) :
    ∃ φ₁ ∈ relativeCocycles R X A U (n + 1),
      φ - φ₁ ∈ relativeCoboundaries R X A (∅ : Set X) (n + 1) := by
  obtain ⟨η, hη⟩ : ∃ η : singularCochain X A n,
      singularCochainMap R A n ((ContinuousMap.id X).restrict U) η = ζ := by
    refine ⟨singularCochainExtend R A n ((ContinuousMap.id X).restrict U) ζ, ?_⟩
    exact singularCochainMap_singularCochainExtend n ((ContinuousMap.id X).restrict U)
      (fun _ _ hab => Subtype.ext hab) ζ
  refine ⟨φ - singularCoboundary R X A n η, ⟨?_, ?_⟩, ?_⟩
  · refine mem_relativeCochains_of_restrict_eq_zero ?_
    rw [map_sub, singularCochainMap_singularCoboundary, hη, h, sub_self]
  · exact Submodule.sub_mem _ hφ
      (mem_singularCocycles.2 (singularCoboundary_singularCoboundary _ _))
  · rw [sub_sub_cancel]
    exact mem_relativeCoboundaries_succ_iff.2 ⟨η, mem_relativeCochains_empty η, rfl⟩

/-- **The cup product over a cover.**  If two open sets cover the space, the cup product of a
cocycle that is exact on the first with one that is exact on the second is exact. -/
theorem cochainCup_mem_relativeCoboundaries_empty_of_cover (m : A →ₗ[R] B →ₗ[R] C) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) {p q : ℕ}
    {φ : singularCochain X A (p + 1)} (hφ : φ ∈ singularCocyclesB R X A (p + 1))
    {ζ : singularCochain U A p} (hζ : singularCoboundary R U A p ζ =
      singularCochainMap R A (p + 1) ((ContinuousMap.id X).restrict U) φ)
    {ψ : singularCochain X B (q + 1)} (hψ : ψ ∈ singularCocyclesB R X B (q + 1))
    {ξ : singularCochain V B q} (hξ : singularCoboundary R V B q ξ =
      singularCochainMap R B (q + 1) ((ContinuousMap.id X).restrict V) ψ) :
    cochainCup m (p + 1) (q + 1) φ ψ ∈
      relativeCoboundaries R X C (∅ : Set X) (p + 1 + (q + 1)) := by
  obtain ⟨φ₁, hφ₁, hd⟩ := exists_relativeCocycle_sub_mem_of_restrict_eq hφ hζ
  obtain ⟨ψ₁, hψ₁, he⟩ := exists_relativeCocycle_sub_mem_of_restrict_eq hψ hξ
  -- the product of the two relative cocycles vanishes on both sets
  obtain ⟨χ, hχ, θ, -, hθ⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (cochainCup_mem_relativeCochains_inf m hφ₁.1 hψ₁.1)
    (mem_singularCocycles.1 (cochainCup_mem_singularCocycles m hφ₁.2 hψ₁.2))
  have hχ0 : χ = 0 := funext fun σ =>
    mem_relativeCochains_iff_forall.1 hχ.1 σ fun t => hcov ▸ Set.mem_univ _
  have hθ' : singularCoboundaryTo R X C (p + 1 + (q + 1)) θ =
      χ - cochainCup m (p + 1) (q + 1) φ₁ ψ₁ := hθ
  have h1 : cochainCup m (p + 1) (q + 1) φ₁ ψ₁ ∈
      relativeCoboundaries R X C (∅ : Set X) (p + 1 + (q + 1)) := by
    refine mem_relativeCoboundaries_iff.2 ⟨-θ, mem_relativeCochains_empty _, ?_⟩
    rw [map_neg, hθ', hχ0, zero_sub, neg_neg]
  have habs : ∀ {D : Type u} [AddCommGroup D] [Module R D] {n : ℕ} {α : singularCochain X D n},
      α ∈ singularCocyclesB R X D n → α ∈ relativeCocycles R X D (∅ : Set X) n :=
    fun hα => ⟨mem_relativeCochains_empty _, hα⟩
  have h2 := cochainCupAux_mem_relativeCoboundaries_left m hd (habs hψ) (p + 1 + (q + 1)) rfl
  have h3 := cochainCupAux_mem_relativeCoboundaries_right m (habs hφ₁.2) he (p + 1 + (q + 1)) rfl
  rw [cochainCup_eq_cochainCupAux] at h1 ⊢
  convert Submodule.add_mem _ h1 (Submodule.add_mem _ h2 h3) using 1
  rw [map_sub, map_sub, LinearMap.sub_apply]
  abel

end AlgebraicTopology
