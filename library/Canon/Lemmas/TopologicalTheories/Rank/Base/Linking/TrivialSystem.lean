/-
The linking formula in the trivial system over a group algebra.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.TubePairing
import Canon.Lemmas.TopologicalTheories.Rank.Family.Small

/-!
# The linking formula in the trivial system

Scalar cochains placed at group elements give twisted cochains of the trivial system, and their
twisted products are the products of the scalars, the first conjugated, at the product of the
elements.  So the linking formula for tubes holds with values in a group algebra.

## Main results

* `FarTopology.Rank.Base.cupValue_trivial_single`: the products.
* `FarTopology.Rank.Base.exists_forall_cupValue_tubePairing`: the linking formula.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology GroupRing Knot Knot.HalfSolvable
open TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.InfiniteRank
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rank.Base

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {n : ℕ}

/-- Twisted coboundaries of scalars at a group element in the trivial system. -/
theorem equivariantCoboundary_trivial_single (g : Γ) (ξ : singularCochain X ℂ n) :
    equivariantCoboundary (fun _ => (1 : Γ)) (fun σ => MonoidAlgebra.single g (ξ σ)) =
      fun σ => MonoidAlgebra.single g (singularCoboundary ℂ X ℂ n ξ σ) := by
  funext σ
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_succ]
  simp only [equivariantCoboundary, edgeValue, MonoidAlgebra.single_mul_single, one_mul,
    Fin.val_zero, pow_zero, one_smul, MonoidAlgebra.single_add]
  congr 1
  rw [← MonoidAlgebra.singleAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd ((i : ℕ) + 1) with h | h <;> simp [h.neg_one_pow]

/-- **Products in the trivial system.** -/
theorem cupValue_trivial_single (p q : ℕ) (z : singularChain X n) (g h : Γ)
    (ξ : singularCochain X ℂ p) (η : singularCochain X ℂ q) :
    cupValue (fun _ => (1 : Γ)) p q n z (fun σ => MonoidAlgebra.single g (ξ σ))
        (fun σ => MonoidAlgebra.single h (η σ)) =
      MonoidAlgebra.single (g⁻¹ * h) (Finsupp.linearCombination ℤ (cochainCupAux
        (LinearMap.mul ℂ ℂ) p q n (fun σ => starRingEnd ℂ (ξ σ)) η) z) := by
  rw [cupValue_apply, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, ← MonoidAlgebra.singleAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [twistedCup, edgeFromZero, edgeValue, adjointElement_single,
    MonoidAlgebra.single_mul_single, one_mul, cochainCupAux_apply, LinearMap.mul_apply',
    MonoidAlgebra.singleAddHom_apply, zsmul_eq_mul]
  simp [MonoidAlgebra.intCast_def, MonoidAlgebra.single_mul_single]

/-- **The linking formula in the trivial system.** -/
theorem exists_forall_cupValue_tubePairing [T2Space X]
    [Subsingleton (singularCohomologyB ℚ X ℚ 1)] {O : singularChain X 3 → X → Prop}
    (hO : IsOrientation O) {e : C(EuclideanSpace ℝ (Fin 3), X)}
    (he : Topology.IsOpenEmbedding e) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Tube K)
      (T' : Tube K') (R R₁ R' R₁' : ℝ), 0 ≤ R → R < R₁ → 0 ≤ R' → R' < R₁' →
      Disjoint (tubeBall e T R) (tubeBall e T' R') →
      ∀ (w w' : singularCochain X ℂ 2) (A A' : singularChain (EuclideanSpace ℝ (Fin 3)) 2),
      singularCoboundary ℂ X ℂ 2 w = 0 → IsVanishingOn w (tubeBall e T R)ᶜ →
      singularChainBoundary _ 2 A = loopChain (meridianLoop T R₁) →
      singularCoboundary ℂ X ℂ 2 w' = 0 → IsVanishingOn w' (tubeBall e T' R')ᶜ →
      singularChainBoundary _ 2 A' = loopChain (meridianLoop T' R₁') →
      ∀ l : singularCochain X ℂ 1, singularCoboundary ℂ X ℂ 1 l = w →
      ∀ z : singularChain X 3, IsOrientedFundamentalChain O univ z →
      z ∈ singularChainsIn X (tubeBall e T R)ᶜ 3 ⊔ singularChainsIn X (tubeBall e T' R')ᶜ 3 →
      ∀ g h : Γ, cupValue (fun _ => (1 : Γ)) 1 2 3 z (fun σ => MonoidAlgebra.single g (l σ))
          (fun σ => MonoidAlgebra.single h (w' σ)) =
        MonoidAlgebra.single (g⁻¹ * h) ((k : ℂ) *
          (tubeSign T * starRingEnd ℂ (Finsupp.linearCombination ℤ w (singularChainPush 2 e A))) *
          (tubeSign T' * Finsupp.linearCombination ℤ w' (singularChainPush 2 e A')) *
          (curveLinkingNumber (K 0) (K' 0) : ℂ)) := by
  obtain ⟨k, hk, hkey⟩ := exists_forall_tubePairing hO he
  refine ⟨k, hk, fun K K' T T' R R₁ R' R₁' hR hR₁ hR' hR₁' hdisj w w' A A' hw hwZ hA hw' hwZ'
    hA' l hl z hz hzs g h => ?_⟩
  have hconj : ∀ {n : ℕ} (φ : singularCochain X ℂ n),
      singularCoboundary ℂ X ℂ n (fun σ => starRingEnd ℂ (φ σ)) =
        fun σ => starRingEnd ℂ (singularCoboundary ℂ X ℂ n φ σ) := fun φ =>
    singularCoboundary_comp_addMonoidHom_ringChange ℂ ℂ (starRingEnd ℂ).toAddMonoidHom φ
  rw [cupValue_trivial_single, hkey K K' T T' R R₁ R' R₁' hR hR₁ hR' hR₁' hdisj
    (fun σ => starRingEnd ℂ (w σ)) w' A A'
    (by rw [hconj, hw]; exact funext fun _ => map_zero _)
    (fun σ hσ => (congrArg (starRingEnd ℂ) (hwZ σ hσ)).trans (map_zero _)) hA hw' hwZ' hA' _
    (by rw [hconj, hl]) z hz hzs]
  congr 5
  exact linearCombination_comp_addMonoidHom (starRingEnd ℂ).toAddMonoidHom w _

end FarTopology.Rank.Base

end
