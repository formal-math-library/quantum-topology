import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.CartanType.Dimension
import Canon.Lemmas.Links3.Proofs.Hopf.DiagonalBraiding
import Canon.Published3.Nichols.RootProduct

/-!
# The product over the roots of a word

The proofs on pointed Hopf algebras form the product over the roots of a word with the reflections
of one braiding.  For a braiding of Cartan type these are the reflections of all reflected braidings
as well, and the product is the published one.

## Main results

* `Published3.Links.RootProduct.hasSameDiagram_reflect`: reflections keep the diagram of a braiding
  of Cartan type.
* `Published3.Links.RootProduct.wordFactor_eq`: the two products agree.
-/

namespace Published3.Links.RootProduct

open GarsideBaxter.FiniteGeneration.Pointed (HasSameDiagram IsCartanBraiding geomSum
  reflectDegree stringLength wordFactor)

open GarsideBaxter.FiniteGeneration Published3.DiagonalBraiding

section Diagram

variable {I k : Type*} [Field k] {q f : I → I → k}

/-- At an edge of Cartan type the string gives the edge. -/
theorem edge_eq {a : Matrix I I ℤ} (h : IsCartanBraiding q a) {i j : I} (hij : i ≠ j)
    (h0 : q i i ≠ 0) (h1 : q i i ≠ 1) :
    q i j * q j i = q i i ^ (-(stringLength q i j : ℤ)) := by
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 (h.off_diag i j hij))
  have he : q i j * q j i = q i i ^ (-(c : ℤ)) := by
    rw [h.edge, ← hc, neg_neg]
  have hmem : c ∈ {n | ∑ r ∈ Finset.range (n + 1), q i i ^ r = 0 ∨
      q i i ^ n * (q i j * q j i) = 1} := by
    refine Or.inr ?_
    rw [he, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ h0)]
  rcases Nat.sInf_mem ⟨c, hmem⟩ with hs | hs
  · have hd := (Pointed.geom_sum_eq_zero_iff_orderOf_dvd h1).1 hs
    have hN : 0 < orderOf (q i i) := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
    have he' : q i j * q j i = q i i ^ (-((c % orderOf (q i i) : ℕ) : ℤ)) := by
      rw [he, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_mod_orderOf]
    rw [Pointed.stringLength_eq_of_edge h1 h0 (Nat.mod_lt _ hN) he', he']
  · rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_right hs

variable [DecidableEq I] [Fintype I]

/-- The reflections of a braiding of Cartan type have the same diagram. -/
theorem hasSameDiagram_reflect {a : Matrix I I ℤ} (h : IsCartanBraiding q a)
    (h0 : ∀ i j, q i j ≠ 0) (h1 : ∀ i, q i i ≠ 1) (i : I) :
    HasSameDiagram (Pointed.reflect q i) q := by
  have he (j : I) (hj : j ≠ i) : q i j * q j i = q i i ^ (-(stringLength q i j : ℤ)) :=
    edge_eq h hj.symm (h0 i i) (h1 i)
  have hd (j : I) : Pointed.reflect q i j j = q j j := by
    by_cases hj : j = i
    · rw [hj, Pointed.reflect_diag]
    · exact Pointed.reflect_diag_of_edge h0 hj (he j hj)
  refine ⟨hd, fun j l => ?_⟩
  by_cases hj : j = i
  · subst hj
    by_cases hl : l = j
    · rw [hl, hd]
    · exact Pointed.reflect_edge_eq h0 hl (he l hl)
  by_cases hl : l = i
  · subst hl
    rw [mul_comm, mul_comm (q j l)]
    exact Pointed.reflect_edge_eq h0 hj (he j hj)
  have hs (c : I) (hc : c ≠ i) : q i c * q c i * q i i ^ stringLength q i c = 1 := by
    rw [he c hc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (h0 i i))]
  calc Pointed.reflect q i j l * Pointed.reflect q i l j
      = q j l * q l j * (q i l * q l i * q i i ^ stringLength q i l) ^ stringLength q i j *
        (q i j * q j i * q i i ^ stringLength q i j) ^ stringLength q i l := by
        rw [Pointed.reflect_apply h0 hj hl, Pointed.reflect_apply h0 hl hj]
        simp only [mul_pow, ← pow_mul]
        ring
    _ = q j l * q l j := by rw [hs j hj, hs l hl, one_pow, one_pow, mul_one, mul_one]

/-- Braidings with the same diagram have the same product. -/
theorem wordFactor_eq_of_hasSameDiagram (h : HasSameDiagram f q) (w : List I) :
    wordFactor f w = wordFactor q w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [wordFactor, wordFactor, ih, h.1, h.reflectDegree_eq]

end Diagram

variable {I k : Type*} [Field k] [DecidableEq I] [Fintype I] (q : I → I → kˣ)

/-- The reflections of the two parts of the library agree on all degrees. -/
theorem reflectDegree_eq (i : I) (v : I → ℤ) :
    reflectDegree (fun i j => (q i j : k)) i v = reflection q i v := by
  change ∑ j, v j • Pointed.reflectBasis (fun i j => (q i j : k)) i j = _
  simp only [DiagonalBraiding.reflectBasis_eq, ← map_smul, ← map_sum]
  congr 1
  exact (pi_eq_sum_univ' v).symm

omit [DecidableEq I] in
/-- The height of a root is the order of the value of the bicharacter, if this is not `1`. -/
theorem rootHeight_eq {v : I → ℤ} (h : (bicharacter q v v : k) ≠ 1) :
    rootHeight q v = orderOf (bicharacter q v v : k) := by
  simp only [rootHeight, Pointed.geom_sum_eq_zero_iff_orderOf_dvd h]
  rcases Nat.eq_zero_or_pos (orderOf (bicharacter q v v : k)) with h0 | h0
  · simp only [h0, zero_dvd_iff, Nat.sInf_eq_zero]
    exact Or.inr (Set.eq_empty_of_forall_notMem fun N hN => hN.1.ne' hN.2)
  · exact le_antisymm (Nat.sInf_le ⟨h0, dvd_rfl⟩)
      (le_csInf ⟨_, h0, dvd_rfl⟩ fun N hN => Nat.le_of_dvd hN.1 hN.2)

/-- The height of a root of the reflected braiding. -/
theorem rootHeight_reflection (i : I) (v : I → ℤ) :
    rootHeight q (reflection q i v) = rootHeight (reflect q i) v := by
  have h : bicharacter (reflect q i) v v =
      bicharacter q (reflection q i v) (reflection q i v) := by
    refine Units.ext ?_
    rw [← DiagonalBraiding.bichar_eq, ← DiagonalBraiding.bichar_eq, ← reflectDegree_eq,
      ← Pointed.bichar_reflect fun i j => (q i j).ne_zero]
    congr 1
    funext a b
    exact (DiagonalBraiding.reflect_eq q i a b).symm
  simp only [rootHeight, h]

omit [DecidableEq I] [Fintype I] in
/-- The geometric sums of the two parts of the library agree. -/
theorem geomSum_eq (v : I → ℤ) (N : ℕ) :
    geomSum v N = ∑ m ∈ Finset.range N, AddMonoidAlgebra.single (m • v) 1 := by
  simp [geomSum]

/-- **The product over the roots of a word.** For a braiding of Cartan type whose diagonal entries
are not `1`, the product of the proofs is the published one. -/
theorem wordFactor_eq {a : Matrix I I ℤ} (h : IsCartanBraiding (fun i j => (q i j : k)) a)
    (h1 : ∀ i, q i i ≠ 1) (w : List I) :
    wordFactor (fun i j => (q i j : k)) w = rootProduct q w := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih =>
    have hr : Pointed.reflect (fun i j => (q i j : k)) i = fun j l => (reflect q i j l : k) :=
      funext₂ (DiagonalBraiding.reflect_eq q i)
    have hd : HasSameDiagram (fun j l => (reflect q i j l : k)) fun j l => (q j l : k) :=
      hr ▸ hasSameDiagram_reflect h (fun i j => (q i j).ne_zero)
        (fun i => Units.val_eq_one.not.2 (h1 i)) i
    have hw := ih (reflect q i) ⟨h.diag, h.off_diag, h.eq_zero, fun j l =>
      (hd.2 j l).trans ((h.edge j l).trans (congrArg (· ^ a j l) (hd.1 j).symm))⟩
        fun j hj => h1 j (Units.ext ((hd.1 j).symm.trans (congrArg Units.val hj)))
    have hi : (bicharacter q (Pi.single i 1) (Pi.single i 1) : k) = q i i := by
      rw [← DiagonalBraiding.bichar_eq, Pointed.bichar_single_single]
    rw [wordFactor, ← wordFactor_eq_of_hasSameDiagram hd, hw, rootProduct, rootProduct, wordRoots,
      List.map_cons, List.prod_cons, List.map_map, map_list_prod, List.map_map, geomSum_eq,
      rootHeight_eq q (hi ▸ Units.val_eq_one.not.2 (h1 i)), hi]
    congr 3
    funext v
    rw [Function.comp_apply, Function.comp_apply, ← geomSum_eq, ← geomSum_eq,
      Pointed.mapDomain_geomSum, reflectDegree_eq, rootHeight_reflection]

end Published3.Links.RootProduct
