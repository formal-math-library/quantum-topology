import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.FusionRules
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPairing

/-!
# Multiplicities in a row of petals

The image in the semisimplification of the idempotent of a row of petals is the product of each
colour twice, so by the truncated Clebsch–Gordan rule the multiplicities of the simple objects in
it follow a recursion on the number of petals.

## Main results

* `Canon.TL.finrank_hom_petalIdem`
-/

noncomputable section

universe u

namespace Canon.TL

open CategoryTheory CategoryTheory.Idempotents Module Polynomial MonoidalCategory

/-- The multiplicity of the colour `c` in a row of petals of given colours at level `k`, by the
truncated Clebsch–Gordan rule. -/
def petalMultiplicity (k : ℕ) : ∀ {g : ℕ}, (Fin g → ℕ) → ℕ → ℕ
  | 0, _, c => if c = 0 then 1 else 0
  | g + 1, a, c => ∑ e : Fin (k + 1), (∑ d : Fin (k + 1),
      petalMultiplicity k (fun j => a j.castSucc) d * truncatedCG k d (a (Fin.last g)) e) *
        truncatedCG k e (a (Fin.last g)) c

variable {K : Type u} [Field K] {δ : K} {k : ℕ}
  (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Chebyshev.S K j).eval δ ≠ 0)
  (h0 : (Chebyshev.S K (k + 1 : ℕ)).eval δ = 0) {P : ℕ → Karoubi (TLCat δ)}
  (hP : ∀ (j : ℕ) (hj : j ≤ k + 1), P j = idempotentObj (jonesWenzl δ j)
    (isJonesWenzl_jonesWenzl_of_le hu hj).isIdempotentElem)
include hu h0 hP

/-- Multiplicities in a product with one more colour. -/
theorem finrank_hom_tensor_right (hk : 1 ≤ k) (X : Karoubi (TLCat δ)) {a c : ℕ} (ha : a ≤ k)
    (hc : c ≤ k) :
    finrank K ((imageFunctor δ).obj (P c) ⟶ (imageFunctor δ).obj (X ⊗ P a)) =
      ∑ d : Fin (k + 1),
        finrank K ((imageFunctor δ).obj (P d) ⟶ (imageFunctor δ).obj X) *
          truncatedCG k d a c := by
  have fam := isSplittingFamily_semisimplification_jonesWenzl hu h0 hP
  have hright := fam.finrank_hom_map
    (tensorRight ((semisimplificationFunctor δ).obj ((karoubiEmbedding δ).obj (P a))))
    (Z := (imageFunctor δ).obj (P c))
    (fun d => fam.finite_hom ⟨c, Nat.lt_succ_of_le hc⟩ _) ((imageFunctor δ).obj X)
  refine (finrank_hom_imageFunctor_tensor _ _ _).symm.trans
    (hright.trans (Finset.sum_congr rfl fun d _ => congrArg₂ (· * ·) rfl ?_))
  exact (finrank_hom_imageFunctor_tensor _ _ _).trans
    (finrank_hom_tensor hu h0 hP hk (Nat.le_of_lt_succ d.isLt) a ha c hc)

/-- Multiplicities in a row of petals. -/
theorem finrank_hom_petalIdem (hk : 1 ≤ k) : ∀ {g : ℕ} {a : Fin g → ℕ} (ha : ∀ j, a j ≤ k) {c : ℕ},
    c ≤ k →
    finrank K ((imageFunctor δ).obj (P c) ⟶ (imageFunctor δ).obj
      ⟨TLCat.of δ (PlanarMatching.petalSize a), petalIdem δ a, petalIdem_comp_self hu ha⟩) =
        petalMultiplicity k a c
  | 0, a, ha, c, hc => by
    have e : (⟨TLCat.of δ (PlanarMatching.petalSize a), petalIdem δ a,
        petalIdem_comp_self hu ha⟩ : Karoubi (TLCat δ)) = P 0 := (hP 0 (by omega)).symm
    rw [e, finrank_hom_jonesWenzl hu h0 hP (by omega) hc, petalMultiplicity]
  | g + 1, a, ha, c, hc => by
    set X : Karoubi (TLCat δ) := ⟨TLCat.of δ (PlanarMatching.petalSize fun j => a j.castSucc),
      petalIdem δ fun j => a j.castSucc, petalIdem_comp_self hu fun j => ha j.castSucc⟩ with hX
    have hlast : a (Fin.last g) ≤ k + 1 := by have := ha (Fin.last g); omega
    have e : (⟨TLCat.of δ (PlanarMatching.petalSize a), petalIdem δ a,
        petalIdem_comp_self hu ha⟩ : Karoubi (TLCat δ)) =
          (X ⊗ P (a (Fin.last g))) ⊗ P (a (Fin.last g)) := by
      rw [hP _ hlast]
      rfl
    rw [e, finrank_hom_tensor_right hu h0 hP hk _ (ha _) hc, petalMultiplicity]
    refine Finset.sum_congr rfl fun e _ => congrArg (· * _) ?_
    rw [finrank_hom_tensor_right hu h0 hP hk _ (ha _) (Nat.le_of_lt_succ e.isLt)]
    exact Finset.sum_congr rfl fun d _ => congrArg (· * _)
      (finrank_hom_petalIdem hk (fun j => ha j.castSucc) (Nat.le_of_lt_succ d.isLt))

end Canon.TL

end
