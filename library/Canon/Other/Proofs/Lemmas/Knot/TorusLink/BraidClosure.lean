import Canon.Other.Proofs.Lemmas.Braid.TorusBraid
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.TorusLink.OddEven

/-!
# Torus links as closed braids on as many strands as turns along the core

For `p > 0` the torus link of type `(p, q)` is a closure of the `q`-th power of the product of all
generators of the braid group on `p` strands in increasing order.

## Main results

* `Canon.BraidGroup.isClosure_ascending_pow`
* `Canon.BraidGroup.isClosure_halfTwist_sq_of_pos`
-/

noncomputable section

namespace Canon

namespace BraidWord

open BraidGroup

variable {p : ℕ}

lemma ofWord_parityBlock (p s : ℕ) :
    ofWord (parityBlock p s) = parityProd p s (p - 1) := by
  rw [parityProd, ← List.map_coe_finRange_eq_range, List.filter_map, List.map_map, parityBlock,
    ofWord, List.map_map]
  simp [Function.comp_def, natGen_val]

lemma ofWord_oddEvenWord (p q : ℕ) :
    ofWord (oddEvenWord p q) = (parityProd p 0 (p - 1) * parityProd p 1 (p - 1)) ^ q := by
  induction q with
  | zero => simp [oddEvenWord]
  | succ q ih =>
    have h : oddEvenWord p (q + 1) = parityBlock p 0 ++ parityBlock p 1 ++ oddEvenWord p q := by
      have hb : ∀ s, parityBlock p (s + 2) = parityBlock p s := fun s => by
        simp [parityBlock, Nat.add_mod_right]
      simp only [oddEvenWord, show 2 * (q + 1) = 2 * q + 1 + 1 from rfl, List.ofFn_succ,
        List.flatten_cons, List.append_assoc]
      simp [hb, Nat.mod_eq_of_lt (show 1 < 2 * (q + 1) by omega)]
    rw [h, ofWord_append, ofWord_append, ofWord_parityBlock, ofWord_parityBlock, ih, pow_succ']

end BraidWord

namespace BraidGroup

open BraidWord

/-- A link isotopic to a closed word is a closure of every braid conjugate to that word's. -/
theorem isClosure_of_isConj {n : ℕ} {L : Link} {w : BraidWord n} {β : BraidGroup n}
    (hL : L.IsIsotopic w.closedLink) (hc : IsConj (ofWord w) β) : IsClosure β L := by
  obtain ⟨g, hg⟩ := isConj_iff.1 hc
  obtain ⟨w', rfl⟩ := ofWord_surjective β
  exact ⟨w', rfl, w'.closedLink,
    hL.trans (isIsotopic_closedLink_conj g⁻¹ (by rw [inv_inv]; exact hg.symm)),
    w'.isProjectionOf_closedLink⟩

/-- For `p > 0` the torus link of type `(p, q)` is a closure of every braid conjugate to the
`q`-th power of the product of the even and then the odd generators. -/
theorem isClosure_of_isConj_parityProd_pow {p q : ℕ} (hp : 0 < p) {β : BraidGroup p}
    (hc : IsConj ((parityProd p 0 (p - 1) * parityProd p 1 (p - 1)) ^ q) β) :
    IsClosure β (Link.torusLink p q) := by
  have : NeZero p := ⟨hp.ne'⟩
  exact isClosure_of_isConj (Link.isIsotopic_closedLink_oddEvenWord p q)
    (by rwa [ofWord_oddEvenWord])

/-- The closure of `(σ 0 ⋯ σ (p - 2)) ^ q` is the torus link of type `(p, q)`, for `p > 0`. -/
theorem isClosure_ascending_pow {p : ℕ} (hp : 0 < p) (q : ℕ) :
    IsClosure ((List.ofFn fun i : Fin (p - 1) => σ i).prod ^ q) (Link.torusLink p q) :=
  isClosure_of_isConj_parityProd_pow hp
    (IsConj.pow q (isConj_parityProd_ascending p))

/-- The closure of the full twist is the torus link of type `(n, n)`, for `n > 0`. -/
theorem isClosure_halfTwist_sq_of_pos {n : ℕ} (hn : 0 < n) :
    IsClosure (halfTwist n ^ 2) (Link.torusLink n n) := by
  rw [halfTwist_sq_eq_ascending_pow]
  exact isClosure_ascending_pow hn n

end BraidGroup

end Canon
