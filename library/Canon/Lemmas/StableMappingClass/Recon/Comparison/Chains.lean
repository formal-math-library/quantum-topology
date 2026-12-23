import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CycleChains
import Canon.Lemmas.StableMappingClass.Recon.Transfer.Integral
import Mathlib.Analysis.Complex.Basic

/-!
# The chain of a transfer over an open set

Integration along a transfer over an open set `U` of the base, followed by evaluation on a chain
of `U`, is evaluation on one chain of the total space.  It kills coboundaries of cochains which
vanish over the part of `U` that contains the boundary of the chain.

## Main definitions

* `StableMappingClass.FibreTransfer.restrictOver`: the restriction of a map over a subset.
* `StableMappingClass.FibreTransfer.simplicesIn`: the singular simplices lying in a subset.

## Main results

* `IsTransfer.exists_chain_integral`: the chain.
* `linearCombination_coboundary_eq_zero`: coboundaries relative to the boundary of a chain.
* `IsTransfer.linearCombination_integral_coboundary`: the coboundaries it kills.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicTopology Set

noncomputable section

namespace StableMappingClass.FibreTransfer

/-- The singular simplices lying in a subset. -/
def simplicesIn {X : Type} [TopologicalSpace X] (S : Set X) :
    (TopCat.toSSet.obj (TopCat.of X)).Subcomplex where
  obj j := {σ | ∀ t, SingularSimplex.toMap (n := j.unop.len) σ t ∈ S}
  map f σ hσ t := by
    erw [SingularSimplex.toMap_map_op_apply (f := f.unop)]
    exact hσ _

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map of singular sets of a map restricted over a subset of the base. -/
abbrev restrictOver (p : C(X, Y)) (U : Set Y) :
    TopCat.toSSet.obj (TopCat.of (p ⁻¹' U)) ⟶ TopCat.toSSet.obj (TopCat.of U) :=
  TopCat.toSSet.map (TopCat.ofHom (p.restrictPreimage U))

section

variable {k : Type} [CommRing k] {E B B' : SSet.{0}} {p : E ⟶ B} {e : E _⦋2⦌ → k} {r : k}
  {f : B' ⟶ B} {T : ∀ n, B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{0}) (n + 2)}

/-- The integral of a cochain vanishing over a simplicial subset of the base vanishes on the
simplices mapped into it. -/
theorem IsTransfer.integral_apply_eq_zero (hT : IsTransfer p e r f T) {A : B.Subcomplex} {n : ℕ}
    {η : E _⦋n + 2⦌ → k} (hη : ∀ x, p.app _ x ∈ A.obj _ → η x = 0) {σ : B' _⦋n⦌}
    (hσ : f.app _ σ ∈ A.obj _) : integral (T n) η σ = 0 := by
  rw [integral_apply, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  change T n σ s • η s.1 = 0
  rw [hη _ ?_, smul_zero]
  rw [(mem_over_iff p _ s).1 (hT.mem n σ hs)]
  exact A.map _ hσ

end

variable {p : C(X, Y)} {U : Set Y}
  {e : (TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) _⦋2⦌ → ℂ} {r : ℂ}
  {T : ∀ n, (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌ →
    Chains ℂ ((TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) ⊗ Δ[n] : SSet.{0}) (n + 2)}

/-- Integration followed by evaluation on a chain of `U` is evaluation on a chain of `X`. -/
theorem exists_chain_integral {n : ℕ} (c : singularChain U n) :
    ∃ y : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 2⦌ →₀ ℂ, ∀ u : singularCochain X ℂ (n + 2),
      Finsupp.linearCombination ℂ u y = Finsupp.linearCombination ℤ (integral (T n)
        (singularCochainMap ℂ ℂ (n + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) u)) c := by
  let g : ((TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) ⊗ Δ[n] : SSet.{0}) ⟶
      TopCat.toSSet.obj (TopCat.of X) :=
    fst _ _ ≫ TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict (p ⁻¹' U)))
  refine ⟨∑ σ ∈ c.support, (c σ : ℂ) • chainMap g (n + 2) (T n σ), fun u => ?_⟩
  rw [map_sum, Finsupp.linearCombination_apply (R := ℤ), Finsupp.sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, ← linearCombination_pullCochain, smul_eq_mul, zsmul_eq_mul, integral_apply]
  rfl

/-- A cochain of `U` vanishing over a set that contains the boundary of a chain has a coboundary
with the value zero on the chain. -/
theorem linearCombination_coboundary_eq_zero {m : ℕ} {S : Set Y} {c : singularChain U (m + 1)}
    (hc : singularChainBoundary Y (m + 1) (singularChainPush (m + 1)
      ((ContinuousMap.id Y).restrict U) c) ∈ singularChainsIn Y S m)
    {v : singularCochain U ℂ m} (hv : IsVanishingOn v (Subtype.val ⁻¹' S)) :
    Finsupp.linearCombination ℤ (singularCoboundary ℂ U ℂ m v) c = 0 := by
  refine (linearCombination_singularCoboundary_eq (R := ℂ) m v c).trans ?_
  rw [singularChainBoundary_singularChainPush] at hc
  refine hv.linearCombination_eq_zero ((mem_singularChainsIn_iff _).2 fun σ hσ t => ?_)
  have hmem : singularSimplexMap m ((ContinuousMap.id Y).restrict U) σ ∈
      (singularChainPush m ((ContinuousMap.id Y).restrict U)
        (singularChainBoundary U (m + 1) c)).support := by
    rw [Finsupp.mem_support_iff, singularChainPush, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply (singularSimplexMap_injective m Subtype.val_injective)]
    exact Finsupp.mem_support_iff.1 hσ
  exact (mem_singularChainsIn_iff _).1 hc _ hmem t

/-- **The chain of a transfer kills the coboundaries** of the cochains vanishing over the set that
contains the boundary of the chain. -/
theorem IsTransfer.linearCombination_integral_coboundary
    (hT : IsTransfer (restrictOver p U) e r (𝟙 _) T) {m : ℕ} {S : Set Y}
    {c : singularChain U (m + 1)}
    (hc : singularChainBoundary Y (m + 1) (singularChainPush (m + 1)
      ((ContinuousMap.id Y).restrict U) c) ∈ singularChainsIn Y S m)
    {η : singularCochain X ℂ (m + 2)} (hη : IsVanishingOn η (p ⁻¹' S)) :
    Finsupp.linearCombination ℤ (integral (T (m + 1))
      (singularCochainMap ℂ ℂ (m + 3) ((ContinuousMap.id X).restrict (p ⁻¹' U))
        (singularCoboundary ℂ X ℂ (m + 2) η))) c = 0 := by
  let η' := singularCochainMap ℂ ℂ (m + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) η
  rw [singularCochainMap_singularCoboundary,
    show (singularCoboundary ℂ (p ⁻¹' U) ℂ (m + 2) η' :
      singularCochain (p ⁻¹' U) ℂ (m + 3)) = SSet.coboundary η' from rfl,
    ← hT.coboundary_integral]
  exact linearCombination_coboundary_eq_zero hc fun σ hσ =>
    hT.integral_apply_eq_zero (A := simplicesIn (Subtype.val ⁻¹' S))
      (fun x hx => hη
        (singularSimplexMap (m + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) x) fun t => hx t) hσ

end StableMappingClass.FibreTransfer
