/-
Cochains pushed forward along a map of infinite cyclic coverings.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.Transfer

/-!
# Cochains pushed forward along a map of infinite cyclic coverings

Let `D → X` and `E → X` be infinite cyclic coverings and `Φ : D → E` a map over `X` which turns the
deck transformation `k` into `d k`, where `d` is any integer.  The push-forward of a cochain of `D`
is the sum of its values over the simplices of `D` above a simplex of `E`.  For cochains of bounded
height it commutes with the coboundary and with the transfers, and there is a projection formula.

## Main definitions

* `MixedLemmas.HalfSolvable.pushCochain`: the push-forward.

## Main results

* `MixedLemmas.HalfSolvable.pushCochain_apply`: its values are sums over translates.
* `MixedLemmas.HalfSolvable.IsTurnHeight.singularCoboundary_pushCochain`: its coboundary.
* `MixedLemmas.HalfSolvable.IsTurnHeight.transfer_pushCochain`: its transfer.
* `MixedLemmas.HalfSolvable.pushCochain_cochainCupAux`: the projection formula.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {D E X : Type} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace X] {n : ℕ}

/-- The push-forward of a cochain: the sum of its values over the simplices above a simplex. -/
def pushCochain (Φ : C(D, E)) (φ : singularCochain D ℚ n) : singularCochain E ℚ n := fun σ =>
  ∑ᶠ τ ∈ {τ | singularSimplexMap n Φ τ = σ}, φ τ

/-- The push-forward vanishes off the image of a set off which the cochain does. -/
theorem isVanishingOn_pushCochain {Φ : C(D, E)} {φ : singularCochain D ℚ n} {K : Set D}
    (hφ : IsVanishingOn φ Kᶜ) : IsVanishingOn (pushCochain Φ φ) (Φ '' K)ᶜ := fun σ hσ =>
  finsum_mem_eq_zero_of_forall_eq_zero fun τ hτ => hφ τ fun t ht => hσ t
    ⟨_, ht, congrArg (fun τ => SingularSimplex.toMap τ t) (show _ = σ from hτ)⟩

variable [AddAction ℤ D] [AddAction ℤ E] {q : D → X} {p : E → X}
  (hq : IsAddQuotientCoveringMap q ℤ) (hp : IsAddQuotientCoveringMap p ℤ) {Φ : C(D, E)}
  (hΦ : ∀ x, p (Φ x) = q x) {d : ℤ} (hd : ∀ (k : ℤ) x, Φ (k +ᵥ x) = (d * k) +ᵥ Φ x)

include hd in
/-- The map on the translates of a simplex. -/
theorem singularSimplexMap_deck (k : ℤ) (τ : (TopCat.toSSet.obj (TopCat.of D)) _⦋n⦌) :
    singularSimplexMap n Φ (singularSimplexMap n (deck hq k) τ) =
      singularSimplexMap n (deck hp (d * k)) (singularSimplexMap n Φ τ) :=
  SingularSimplex.ext_toMap fun _ => hd k _

include hΦ in
/-- The map over the base on simplices. -/
theorem singularSimplexMap_proj_comp (τ : (TopCat.toSSet.obj (TopCat.of D)) _⦋n⦌) :
    singularSimplexMap n (proj hp) (singularSimplexMap n Φ τ) = singularSimplexMap n (proj hq) τ :=
  SingularSimplex.ext_toMap fun _ => hΦ _

include hΦ hq in
/-- Every simplex is a translate of the image of one. -/
theorem exists_deck_singularSimplexMap_eq (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    ∃ j τ, singularSimplexMap n (deck hp j) (singularSimplexMap n Φ τ) = σ := by
  obtain ⟨τ, hτ⟩ := CassonGordon.surjective_singularSimplexMap_proj hq
    (singularSimplexMap n (proj hp) σ)
  obtain ⟨j, hj, -⟩ := CassonGordon.existsUnique_deck_of_proj_eq hp
    (hτ.symm.trans (singularSimplexMap_proj_comp hq hp hΦ τ).symm)
  exact ⟨j, τ, hj⟩

include hΦ hd in
/-- The values of the push-forward are sums over translates. -/
theorem pushCochain_apply (φ : singularCochain D ℚ n) (j : ℤ)
    (τ : (TopCat.toSSet.obj (TopCat.of D)) _⦋n⦌) :
    pushCochain Φ φ (singularSimplexMap n (deck hp j) (singularSimplexMap n Φ τ)) =
      translateSum hq (fun k => if d * k = j then 1 else 0) φ τ := by
  have h1 : translateSum hq (fun k => if d * k = j then 1 else 0) φ τ =
      ∑ᶠ k ∈ {k | d * k = j}, φ (singularSimplexMap n (deck hq k) τ) := by
    rw [finsum_mem_def]
    exact finsum_congr fun k => by simp [indicator_apply]
  refine (h1.trans (finsum_mem_eq_of_bijOn (fun k => singularSimplexMap n (deck hq k) τ)
    ⟨fun k hk => ?_, fun k _ k' _ h => ?_, fun τ' hτ' => ?_⟩ fun k _ => rfl)).symm
  · exact (singularSimplexMap_deck hq hp hd k τ).trans (by rw [show d * k = j from hk])
  · exact (CassonGordon.existsUnique_deck_of_proj_eq hq
      (CassonGordon.singularSimplexMap_proj_deck hq k' τ)).unique h rfl
  · have h2 : singularSimplexMap n (proj hq) τ' = singularSimplexMap n (proj hq) τ := by
      rw [← singularSimplexMap_proj_comp hq hp hΦ, ← singularSimplexMap_proj_comp hq hp hΦ,
        show singularSimplexMap n Φ τ' = _ from hτ', CassonGordon.singularSimplexMap_proj_deck]
    obtain ⟨k, rfl, -⟩ := CassonGordon.existsUnique_deck_of_proj_eq hq h2
    refine ⟨k, (CassonGordon.existsUnique_deck_of_proj_eq hp
      (CassonGordon.singularSimplexMap_proj_deck hp j (singularSimplexMap n Φ τ))).unique ?_ rfl,
      rfl⟩
    exact (singularSimplexMap_deck hq hp hd k τ).symm.trans hτ'

include hΦ hd in
/-- The push-forward pulled back to a translate. -/
theorem singularCochainMap_pushCochain (φ : singularCochain D ℚ n) (j : ℤ) :
    singularCochainMap ℚ ℚ n ((deck hp j).comp Φ) (pushCochain Φ φ) =
      translateSum hq (fun k => if d * k = j then 1 else 0) φ :=
  funext fun τ => pushCochain_apply hq hp hΦ hd φ j τ

variable {θ : C(D, ℝ)} (hθ : IsTurnHeight θ) {K : Set D} (hK : Bornology.IsBounded (θ '' K))
  {φ : singularCochain D ℚ n} (hφ : IsVanishingOn φ Kᶜ)

include hq hp hΦ hd hθ hK hφ

/-- The push-forward commutes with the coboundary. -/
theorem IsTurnHeight.singularCoboundary_pushCochain :
    singularCoboundary ℚ E ℚ n (pushCochain Φ φ) =
      pushCochain Φ (singularCoboundary ℚ D ℚ n φ) := by
  funext σ
  obtain ⟨j, τ, rfl⟩ := exists_deck_singularSimplexMap_eq hq hp hΦ σ
  rw [pushCochain_apply hq hp hΦ hd, ← hθ.singularCoboundary_translateSum hq hK hφ,
    ← singularCochainMap_pushCochain hq hp hΦ hd, ← singularCochainMap_singularCoboundary]
  rfl

/-- The transfer of the push-forward. -/
theorem IsTurnHeight.transfer_pushCochain :
    transfer hp (pushCochain Φ φ) = transfer hq φ := by
  funext σ
  obtain ⟨τ, rfl⟩ := CassonGordon.surjective_singularSimplexMap_proj hq σ
  obtain ⟨T, hT⟩ := hθ.exists_translateSum_eq hq hK {τ}
  have h1 : ∀ c, translateSum hq c φ τ = ∑ k ∈ T, c k * φ (singularSimplexMap n (deck hq k) τ) :=
    fun c => hT T Finset.Subset.rfl φ hφ c τ (Finset.mem_singleton_self τ)
  have h2 : transfer hq φ (singularSimplexMap n (proj hq) τ) = translateSum hq 1 φ τ :=
    congrFun (singularCochainMap_transfer hq φ) τ
  rw [h2, h1, ← singularSimplexMap_proj_comp hq hp hΦ, transfer_apply]
  simp only [pushCochain_apply hq hp hΦ hd, h1]
  rw [finsum_sum_comm _ _ fun k _ => ?_]
  · refine Finset.sum_congr rfl fun k _ => (finsum_eq_single _ (d * k) fun j hj => ?_).trans ?_
    · rw [if_neg hj.symm, zero_mul]
    · rw [if_pos rfl, Pi.one_apply]
  · exact (finite_singleton (d * k)).subset fun j hj => by
      by_contra h0
      exact hj (by dsimp only; rw [if_neg (Ne.symm h0), zero_mul])

omit hθ hK hφ

/-- **The projection formula.** -/
theorem pushCochain_cochainCupAux {j q : ℕ} (ψ : singularCochain E ℚ j)
    (φ : singularCochain D ℚ q) :
    pushCochain Φ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n (singularCochainMap ℚ ℚ j Φ ψ) φ) =
      cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ (pushCochain Φ φ) := by
  funext σ
  obtain ⟨i, τ, rfl⟩ := exists_deck_singularSimplexMap_eq hq hp hΦ σ
  have hb : (TopCat.toSSet.obj (TopCat.of E)).map (backFace q n).op
      (singularSimplexMap n (deck hp i) (singularSimplexMap n Φ τ)) =
        singularSimplexMap q (deck hp i) (singularSimplexMap q Φ
          ((TopCat.toSSet.obj (TopCat.of D)).map (backFace q n).op τ)) := rfl
  rw [pushCochain_apply hq hp hΦ hd, cochainCupAux_apply, hb, pushCochain_apply hq hp hΦ hd,
    LinearMap.mul_apply', ← smul_eq_mul, translateSum, translateSum, smul_finsum]
  refine finsum_congr fun k => ?_
  split_ifs with h
  · subst h
    rw [one_mul, one_mul]
    refine (cochainCupAux_apply ..).trans (congrArg (· * φ _) (congrArg ψ ?_))
    exact singularSimplexMap_deck hq hp hd k
      ((TopCat.toSSet.obj (TopCat.of D)).map (frontFace j n).op τ)
  · rw [zero_mul, zero_mul, smul_zero]

end MixedLemmas.HalfSolvable
