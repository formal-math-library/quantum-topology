import Canon.Combinatorics.RibbonGraph.SignedBollobasRiordan
import Canon.Lemmas.RibbonGraph.BoundaryBound
import Mathlib.Tactic.FieldSimp

/-!
# The signed Bollobás–Riordan polynomial for the opposite signs

At the point `x = B d / A`, `y = A d / B`, `z = 1 / d` of the Kauffman bracket, opposite signs of the
edges have the effect of exchanging `A` and `B`.

## Main result

* `Combinatorics.RibbonGraph.signedBollobasRiordan_compl`
-/

namespace Combinatorics.RibbonGraph

variable {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H) {K : Type*} [Field K]

/-- **Opposite signs of the edges exchange `A = a ^ 2` and `B = b ^ 2`** in the signed
Bollobás–Riordan polynomial at the point of the bracket. -/
theorem signedBollobasRiordan_compl (N : Set G.Edge) {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) :
    (a ^ 2) ^ G.underlyingGraph.rank Set.univ * (b ^ 2) ^ G.underlyingGraph.nullity Set.univ *
        ((G.signedBollobasRiordan Nᶜ).coeff.sum fun e m =>
          (m : K) * ((b * c / a) ^ e.1.1 * (a * c / b) ^ e.1.2 * (1 / c ^ 2) ^ e.2)) =
      (b ^ 2) ^ G.underlyingGraph.rank Set.univ * (a ^ 2) ^ G.underlyingGraph.nullity Set.univ *
        ((G.signedBollobasRiordan N).coeff.sum fun e m =>
          (m : K) * ((a * c / b) ^ e.1.1 * (b * c / a) ^ e.1.2 * (1 / c ^ 2) ^ e.2)) := by
  classical
  simp only [signedBollobasRiordan]
  let _ : Fintype G.Edge := Fintype.ofFinite G.Edge
  rw [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
    ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  simp only [AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  have key : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → ∀ (r n : ℕ) (i j : ℤ),
      (a ^ 2) ^ r * (b ^ 2) ^ n * ((b * c / a) ^ i * (a * c / b) ^ j) =
        a ^ (2 * r + j - i) * b ^ (2 * n + i - j) * c ^ (i + j) := fun {a b} ha hb r n i j => by
    rw [add_sub_assoc, add_sub_assoc, zpow_add₀ ha, zpow_add₀ hb, zpow_add₀ hc, zpow_sub₀ ha,
      zpow_sub₀ hb, div_zpow, div_zpow, mul_zpow, mul_zpow, zpow_mul, zpow_mul]
    simp only [zpow_natCast, zpow_ofNat]
    field_simp
  have h1 := G.nullity_add_rank ↑F
  have h2 := G.nullity_add_rank Set.univ
  have h3 : (↑F ∩ N).ncard + (↑F ∩ Nᶜ).ncard = (↑F : Set G.Edge).ncard := by
    rw [← Set.sdiff_eq, Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ F.finite_toSet]
  have h4 : (N \ ↑F).ncard + (Nᶜ \ ↑F).ncard + (↑F : Set G.Edge).ncard =
      (Set.univ : Set G.Edge).ncard := by
    rw [← Set.ncard_union_eq (by
        rw [Set.disjoint_left]; exact fun x hx hx' => hx'.1 hx.1), ← Set.union_sdiff_distrib,
      Set.union_compl_self, Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ _)]
  simp only [Int.cast_one, one_mul, ← mul_assoc]
  rw [mul_assoc (_ ^ _ * _ ^ _) (_ ^ _) (_ ^ _), mul_assoc (_ ^ _ * _ ^ _) (_ ^ _) (_ ^ _),
    key ha hb, key hb ha, mul_comm (b ^ _) (a ^ _)]
  congr 2
  · congr 2 <;> omega
  · congr 1; omega

end Combinatorics.RibbonGraph
