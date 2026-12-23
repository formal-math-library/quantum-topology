/-
Laurent polynomials without negative coefficients, in one cluster and in all of them.
-/
import Canon.Cluster.NonnegativeLaurent
import Canon.Lemmas.Cluster.LogCanonicalSeeds
import Canon.Lemmas.FockGoncharov.HoleRescaling

/-!
# Laurent polynomials without negative coefficients

The good positive Laurent polynomials of a positive space are the functions that are Laurent
polynomials without negative coefficients in every chart of its atlas.  The clusters of a cluster
algebra are the charts of such an atlas, because an exchange relation has no minus sign.

## Main results

* `SharedLemmasB.PositiveLaurent.mem_goodPositive_iff`: the comparison in any positive atlas.
* `SharedLemmasB.PositiveLaurent.isPositiveAtlas_clusters`: the clusters form a positive atlas.
* `SharedLemmasB.PositiveLaurent.mem_goodPositive_clusters_iff`: the comparison for them.
-/

open Cluster FockGoncharov SkewSymmetrizableSeed

namespace SharedLemmasB.PositiveLaurent

/-- The good positive Laurent polynomials of a positive atlas are the elements that are Laurent
polynomials with non-negative integer coefficients in each chart. -/
theorem mem_goodPositive_iff {ι E K : Type*} [Field K] {T : ι → E → K} (hT : IsPositiveAtlas T)
    {f : K} : f ∈ goodPositive T ↔ ∀ i, f ∈ nonnegativeLaurent (T i) := by
  rw [goodPositive_eq hT, Subsemiring.mem_iInf]
  rfl

variable {m : ℕ} {ex : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ}

/-- **Clusters are positive charts.**  The extended clusters of a cluster algebra of geometric type
in the field of rational functions form a positive atlas. -/
theorem isPositiveAtlas_clusters (hB : (principalPart B).IsSkewSymmetrizable) :
    IsPositiveAtlas fun T : {T // LabelledReachable
      ((coord : Fin m → FractionRing (MvPolynomial (Fin m) ℤ)), B) T} => T.1.1 := by
  have key : ∀ T, LabelledReachable
      ((coord : Fin m → FractionRing (MvPolynomial (Fin m) ℤ)), B) T →
      (principalPart T.2).IsSkewSymmetrizable ∧
        (∀ e, IsPositiveIn coord (T.1 e)) ∧ ∀ e, IsPositiveIn T.1 (coord e) := by
    intro T hT
    induction hT with
    | refl => exact ⟨hB, fun e => .coord e, fun e => .coord e⟩
    | @tail U V hU hs ih =>
      obtain ⟨k, rfl⟩ := hs
      obtain ⟨h1, h2, h3⟩ := ih
      have hkk : U.2 k k = 0 := by
        have := pos_iff_neg_of_isSkewSymmetrizable h1 k k
        omega
      -- the sum of the exchange relation is positive in both charts
      have hsum : ∀ {y : Fin m → FractionRing (MvPolynomial (Fin m) ℤ)},
          (∀ i, i ≠ (k : Fin m) → IsPositiveIn y (U.1 i)) →
          IsPositiveIn y (∏ i, U.1 i ^ (U.2 i k).toNat + ∏ i, U.1 i ^ (-U.2 i k).toNat) := by
        intro y hy
        have : ∀ a : Fin m → ℕ, a k = 0 → IsPositiveIn y (∏ i, U.1 i ^ a i) := fun a ha =>
          .prod fun i _ => by
            rcases eq_or_ne i (k : Fin m) with rfl | hi
            · rw [ha, pow_zero]
              exact .one
            · exact (hy i hi).pow _
        exact (this _ (by simp [hkk])).add (this _ (by simp [hkk]))
      set T := mutationAt k U.1 U.2 with hT
      have hne : ∀ i, i ≠ (k : Fin m) → T.1 i = U.1 i := fun i hi => Function.update_of_ne hi _ _
      have hk : T.1 k =
          (∏ i, U.1 i ^ (U.2 i k).toNat + ∏ i, U.1 i ^ (-U.2 i k).toNat) / U.1 k :=
        Function.update_self ..
      have hnew : ∀ e, IsPositiveIn coord (T.1 e) := fun e => by
        rcases eq_or_ne e (k : Fin m) with rfl | he
        · rw [hk]
          exact (hsum fun i _ => h2 i).div (h2 k)
        · rw [hne e he]
          exact h2 e
      have hold : ∀ e, IsPositiveIn T.1 (U.1 e) := fun e => by
        have hoth : ∀ i, i ≠ (k : Fin m) → IsPositiveIn T.1 (U.1 i) := fun i hi =>
          hne i hi ▸ .coord i
        rcases eq_or_ne e (k : Fin m) with rfl | he
        · rw [← div_div_cancel₀ (hsum fun i _ => h2 i).ne_zero_of_coord (b := U.1 k), ← hk]
          exact (hsum hoth).div (.coord _)
        · exact hoth e he
      refine ⟨?_, hnew, fun e => (h3 e).trans hold⟩
      exact principalPart_mutationAt U.2 k ▸ isSkewSymmetrizable_matrixMutation h1 k
  have : Nonempty {T // LabelledReachable
      ((coord : Fin m → FractionRing (MvPolynomial (Fin m) ℤ)), B) T} := ⟨⟨_, .refl⟩⟩
  exact isPositiveAtlas_of_coord (fun T => (key T.1 T.2).2.1) fun T => (key T.1 T.2).2.2

/-- The good positive Laurent polynomials of the atlas of all clusters are the elements that are
Laurent polynomials with non-negative integer coefficients in every extended cluster. -/
theorem mem_goodPositive_clusters_iff (hB : (principalPart B).IsSkewSymmetrizable)
    {f : FractionRing (MvPolynomial (Fin m) ℤ)} :
    f ∈ goodPositive (fun T : {T // LabelledReachable
        ((coord : Fin m → FractionRing (MvPolynomial (Fin m) ℤ)), B) T} => T.1.1) ↔
      ∀ T, LabelledReachable (coord, B) T → f ∈ nonnegativeLaurent T.1 :=
  (mem_goodPositive_iff (isPositiveAtlas_clusters hB)).trans Subtype.forall

end SharedLemmasB.PositiveLaurent
