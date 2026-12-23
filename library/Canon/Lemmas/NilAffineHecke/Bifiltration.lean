/-
Lemmas on the bifiltration of the nil affine Hecke algebra.
-/
import Canon.RingTheory.NilHecke.Affine
import Canon.Lemmas.NilAffineHecke.Grading
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# The bifiltration of the nil affine Hecke algebra: lemmas

For the pieces `F^{≤(i,j)}` (`NilAffineHecke.bifiltration n i j`) of the bifiltration of the nil
affine Hecke algebra `⁰H_{n+1}` this file proves:

* a description through the basis `P T_w`: an element `∑_w P_w T_w` lies in `F^{≤(i,j)}` exactly
  when every `P_w` that is not zero has degree at most `i`, the variables having degree `2`, and
  belongs to a permutation with `2 ℓ(w) ≤ j` (`mem_bifiltration_iff`);
* the pieces are a bifiltration of the ring: they grow with both indices, degrees add under
  multiplication, and their union is everything (`bifiltration_mono`, `mul_mem_bifiltration`,
  `exists_mem_bifiltration`);
* the form `t` vanishes on `F^{≤(i,j)}` when `i < (n + 1) n` or `j < (n + 1) n`
  (`frobeniusForm_eq_zero_of_mem_bifiltration`).
-/

noncomputable section

open MvPolynomial Equiv Garside.Perm NilAffineHeckeRing NilAffineHecke

namespace ComplementaryLemmas.NilAffineBifiltration

variable {n : ℕ} {i j k l : ℤ}

/-- The pieces of the bifiltration grow with both indices. -/
theorem bifiltration_mono (hik : i ≤ k) (hjl : j ≤ l) :
    bifiltration n i j ≤ bifiltration n k l := by
  refine AddSubgroup.closure_mono ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, ha.trans hik, by omega, rfl⟩

/-- The product of the `T_j` along a word is zero, or the element `T_w` of a permutation whose
length is that of the word. -/
theorem wordElement_eq_zero_or (u : List (Fin n)) :
    wordElement u = 0 ∨ ∃ w, wordElement u = permElement w ∧ invCount w = u.length := by
  induction u with
  | nil => exact Or.inr ⟨1, by simp, by simp⟩
  | cons a u ih =>
    rcases ih with h | ⟨w, hw, hlen⟩
    · exact Or.inl (by rw [wordElement_cons, h, mul_zero])
    · rcases lt_trichotomy (w⁻¹ a.castSucc) (w⁻¹ a.succ) with h | h | h
      · refine Or.inr ⟨adjSwap a * w, ?_, ?_⟩
        · rw [wordElement_cons, hw, T_mul_permElement_of_lt h]
        · rw [invCount_adjSwap_mul_of_lt h, hlen, List.length_cons]
      · simp [Fin.ext_iff] at h
      · exact Or.inl (by rw [wordElement_cons, hw, T_mul_permElement_of_gt h])

/-- The product of the `X_i` along a list is the polynomial that is the product of the variables.
-/
theorem prod_map_X (a : List (Fin (n + 1))) :
    (a.map X).prod = (ofPoly (a.map MvPolynomial.X).prod : NilAffineHeckeRing n) := by
  rw [map_list_prod, List.map_map]
  congr 2
  funext k
  exact (ofPoly_X k).symm

/-- A product of variables has degree at most the number of its factors. -/
theorem totalDegree_prod_map_X_le (a : List (Fin (n + 1))) :
    ((a.map MvPolynomial.X).prod : MvPolynomial (Fin (n + 1)) ℤ).totalDegree ≤ a.length := by
  refine (totalDegree_list_prod _).trans ?_
  rw [List.map_map]
  refine (List.sum_le_card_nsmul _ 1 ?_).trans (by simp)
  intro d hd
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hd
  exact (totalDegree_X k).le

/-- For a polynomial `P` and a permutation `w` whose degrees obey the two bounds, `P T_w` lies in
the piece with these bounds. -/
theorem ofPoly_mul_permElement_mem_bifiltration {p : MvPolynomial (Fin (n + 1)) ℤ}
    {w : Perm (Fin (n + 1))} (hp : 2 * (p.totalDegree : ℤ) ≤ i)
    (hw : 2 * (invCount w : ℤ) ≤ j) : ofPoly p * permElement w ∈ bifiltration n i j := by
  rw [← support_sum_monomial_coeff p, map_sum, Finset.sum_mul]
  refine AddSubgroup.sum_mem _ fun m hm => ?_
  have hdeg : (Finsupp.toMultiset m).toList.length ≤ p.totalDegree := by
    rw [Multiset.length_toList]
    exact (Finsupp.card_toMultiset m).trans_le (le_totalDegree hm)
  have hmon : (monomial m (coeff m p) : MvPolynomial (Fin (n + 1)) ℤ) =
      coeff m p • (((Finsupp.toMultiset m).toList.map MvPolynomial.X).prod) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
      Finsupp.prod_toMultiset, monomial_eq, smul_eq_C_mul]
    congr 1
    rw [Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]
  have hc := (exists_isReduced w).choose_spec
  have hlen := hc.2
  rw [Garside.Perm.IsReduced, hc.1] at hlen
  have hmem : ((Finsupp.toMultiset m).toList.map X).prod * permElement w ∈ bifiltration n i j :=
    AddSubgroup.subset_closure ⟨_, (exists_isReduced w).choose, by omega, by omega, rfl⟩
  rw [hmon, map_zsmul, ← prod_map_X, zsmul_eq_mul, mul_assoc, ← zsmul_eq_mul]
  exact AddSubgroup.zsmul_mem _ hmem _

/-- **The pieces through the basis.** An element `∑_w P_w T_w` of the nil affine Hecke algebra
lies in `F^{≤(i,j)}` exactly when every `P_w` that is not zero has degree at most `i`, the
variables having degree `2`, and `2 ℓ(w) ≤ j`. -/
theorem mem_bifiltration_iff {h : NilAffineHeckeRing n} :
    h ∈ bifiltration n i j ↔ ∀ w, coords h w ≠ 0 →
      2 * ((coords h w).totalDegree : ℤ) ≤ i ∧ 2 * (invCount w : ℤ) ≤ j := by
  constructor
  · intro hh
    induction hh using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      intro v hv
      change coords (_ * wordElement b) v ≠ 0 at hv
      change 2 * ((coords (_ * wordElement b) v).totalDegree : ℤ) ≤ i ∧ _
      rw [prod_map_X] at hv ⊢
      rcases wordElement_eq_zero_or b with h0 | ⟨w, hw, hlen⟩
      · exact absurd (by rw [h0, mul_zero, map_zero, Pi.zero_apply]) hv
      · rw [hw, coords_ofPoly_mul_permElement] at hv ⊢
        by_cases hvw : v = w
        · subst hvw
          rw [Pi.single_eq_same]
          have := totalDegree_prod_map_X_le a
          omega
        · exact absurd (Pi.single_eq_of_ne hvw _) hv
    | zero =>
      intro w hw
      exact absurd (by rw [map_zero, Pi.zero_apply]) hw
    | add x y _ _ hx hy =>
      intro w hw
      rw [map_add, Pi.add_apply] at hw ⊢
      have hdeg := totalDegree_add (coords x w) (coords y w)
      by_cases h1 : coords x w = 0
      · rw [h1, zero_add] at hw ⊢
        exact hy w hw
      by_cases h2 : coords y w = 0
      · rw [h2, add_zero]
        exact hx w h1
      have h3 := hx w h1
      have h4 := hy w h2
      refine ⟨?_, h3.2⟩
      rcases le_max_iff.1 hdeg with h5 | h5 <;> omega
    | neg x _ hx =>
      intro w hw
      rw [map_neg, Pi.neg_apply] at hw ⊢
      rw [totalDegree_neg]
      exact hx w (neg_ne_zero.1 hw)
  · intro hh
    rw [← polyPermSum_coords h, polyPermSum_apply]
    refine AddSubgroup.sum_mem _ fun w _ => ?_
    by_cases hw : coords h w = 0
    · rw [hw, map_zero, zero_mul]
      exact AddSubgroup.zero_mem _
    · exact ofPoly_mul_permElement_mem_bifiltration (hh w hw).1 (hh w hw).2

/-- For a non-zero polynomial `P`, the element `P T_w` lies in `F^{≤(i,j)}` exactly when `P` has
degree at most `i`, the variables having degree `2`, and `2 ℓ(w) ≤ j`. -/
theorem ofPoly_mul_permElement_mem_bifiltration_iff {p : MvPolynomial (Fin (n + 1)) ℤ}
    (hp : p ≠ 0) {w : Perm (Fin (n + 1))} : ofPoly p * permElement w ∈ bifiltration n i j ↔
      2 * (p.totalDegree : ℤ) ≤ i ∧ 2 * (invCount w : ℤ) ≤ j := by
  refine ⟨fun h => ?_, fun h => ofPoly_mul_permElement_mem_bifiltration h.1 h.2⟩
  have h1 := mem_bifiltration_iff.1 h w
  rw [coords_ofPoly_mul_permElement, Pi.single_eq_same] at h1
  exact h1 hp

/-- The unit lies in `F^{≤(i,j)}` exactly when both indices are at least `0`. -/
theorem one_mem_bifiltration_iff : (1 : NilAffineHeckeRing n) ∈ bifiltration n i j ↔
    0 ≤ i ∧ 0 ≤ j := by
  have h := ofPoly_mul_permElement_mem_bifiltration_iff (i := i) (j := j)
    (p := (1 : MvPolynomial (Fin (n + 1)) ℤ)) one_ne_zero (w := 1)
  simpa using h

/-- The generator `X_a` lies in `F^{≤(i,j)}` exactly when `i ≥ 2` and `j ≥ 0`. -/
theorem X_mem_bifiltration_iff (a : Fin (n + 1)) : X a ∈ bifiltration n i j ↔ 2 ≤ i ∧ 0 ≤ j := by
  have h := ofPoly_mul_permElement_mem_bifiltration_iff (i := i) (j := j)
    (MvPolynomial.X_ne_zero a) (w := (1 : Perm (Fin (n + 1))))
  simpa using h

/-- The generator `T_a` lies in `F^{≤(i,j)}` exactly when `i ≥ 0` and `j ≥ 2`. -/
theorem T_mem_bifiltration_iff (a : Fin n) : T a ∈ bifiltration n i j ↔ 0 ≤ i ∧ 2 ≤ j := by
  have h := ofPoly_mul_permElement_mem_bifiltration_iff (i := i) (j := j)
    (p := (1 : MvPolynomial (Fin (n + 1)) ℤ)) one_ne_zero (w := adjSwap a)
  have h1 : invCount (adjSwap a) = 1 := by
    simpa using invCount_adjSwap_mul_of_lt (v := (1 : Perm (Fin (n + 1)))) (i := a) (by simp)
  simpa [h1, permElement_adjSwap] using h

/-- Multiplication by `X_a` on the left raises the first index by `2`. -/
theorem X_mul_mem_bifiltration (a : Fin (n + 1)) {h : NilAffineHeckeRing n}
    (hh : h ∈ bifiltration n i j) : X a * h ∈ bifiltration n (2 + i) j := by
  induction hh using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨u, v, hu, hv, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨a :: u, v, ?_, hv, ?_⟩
    · rw [List.length_cons]
      push_cast
      omega
    · rw [List.map_cons, List.prod_cons, mul_assoc]
  | zero =>
    rw [mul_zero]
    exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx =>
    have h1 := AddSubgroup.neg_mem _ hx
    convert h1 using 1
    exact mul_neg (X a) x

/-- A divided difference that does not kill a polynomial lowers its degree. -/
theorem totalDegree_demazure_lt {a : Fin n} {p : MvPolynomial (Fin (n + 1)) ℤ}
    (h0 : NilAffineHeckeRing.demazure a p ≠ 0) :
    (NilAffineHeckeRing.demazure a p).totalDegree < p.totalDegree := by
  have hX : (MvPolynomial.X a.succ - MvPolynomial.X a.castSucc :
      MvPolynomial (Fin (n + 1)) ℤ) ≠ 0 :=
    sub_ne_zero.2 fun h => Fin.castSucc_lt_succ.ne' (X_injective h)
  have h1 : (MvPolynomial.X a.succ - MvPolynomial.X a.castSucc) *
      NilAffineHeckeRing.demazure a p = p - rename (swap a.succ a.castSucc) p :=
    Soergel.demazure_spec a.succ a.castSucc p
  have h2 := totalDegree_mul_of_isDomain hX h0
  rw [h1, ((isHomogeneous_X ℤ _).sub (isHomogeneous_X ℤ _)).totalDegree hX] at h2
  have h3 := (totalDegree_sub p (rename (swap a.succ a.castSucc) p)).trans
    (max_le le_rfl (totalDegree_rename_le _ p))
  omega

/-- Multiplication by `T_a` on the left raises the second index by `2`. -/
theorem T_mul_mem_bifiltration (a : Fin n) {h : NilAffineHeckeRing n}
    (hh : h ∈ bifiltration n i j) : T a * h ∈ bifiltration n i (2 + j) := by
  rw [← polyPermSum_coords h, polyPermSum_apply, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun w _ => ?_
  by_cases hw : coords h w = 0
  · rw [hw, map_zero, zero_mul, mul_zero]
    exact AddSubgroup.zero_mem _
  obtain ⟨h1, h2⟩ := mem_bifiltration_iff.1 hh w hw
  rw [← mul_assoc, T_mul_ofPoly, add_mul, mul_assoc]
  refine AddSubgroup.add_mem _ ?_ ?_
  · have h3 := totalDegree_rename_le (swap a.succ a.castSucc) (coords h w)
    rcases lt_trichotomy (w⁻¹ a.castSucc) (w⁻¹ a.succ) with hlt | heq | hgt
    · rw [T_mul_permElement_of_lt hlt]
      refine ofPoly_mul_permElement_mem_bifiltration (by omega) ?_
      rw [invCount_adjSwap_mul_of_lt hlt]
      push_cast
      omega
    · simp [Fin.ext_iff] at heq
    · rw [T_mul_permElement_of_gt hgt, mul_zero]
      exact AddSubgroup.zero_mem _
  · by_cases h0 : NilAffineHeckeRing.demazure a (coords h w) = 0
    · rw [h0, map_zero, zero_mul]
      exact AddSubgroup.zero_mem _
    · have h3 := totalDegree_demazure_lt h0
      exact ofPoly_mul_permElement_mem_bifiltration (by omega) (by omega)

/-- **The pieces respect products**: `F^{≤(i,j)} F^{≤(k,l)} ⊆ F^{≤(i+k,j+l)}`. -/
theorem mul_mem_bifiltration {g h : NilAffineHeckeRing n} (hg : g ∈ bifiltration n i j)
    (hh : h ∈ bifiltration n k l) : g * h ∈ bifiltration n (i + k) (j + l) := by
  induction hg using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨u, v, hu, hv, rfl⟩ := hx
    have hT : ∀ v : List (Fin n), (v.map T).prod * h ∈
        bifiltration n k (2 * (v.length : ℤ) + l) := by
      intro v
      induction v with
      | nil => simpa using hh
      | cons b v ih =>
        rw [List.map_cons, List.prod_cons, mul_assoc]
        exact bifiltration_mono le_rfl (by rw [List.length_cons]; push_cast; omega)
          (T_mul_mem_bifiltration b ih)
    have hX : ∀ u : List (Fin (n + 1)), (u.map X).prod * ((v.map T).prod * h) ∈
        bifiltration n (2 * (u.length : ℤ) + k) (2 * (v.length : ℤ) + l) := by
      intro u
      induction u with
      | nil => simpa using hT v
      | cons b u ih =>
        rw [List.map_cons, List.prod_cons, mul_assoc]
        exact bifiltration_mono (by rw [List.length_cons]; push_cast; omega) le_rfl
          (X_mul_mem_bifiltration b ih)
    rw [mul_assoc]
    exact bifiltration_mono (by omega) (by omega) (hX u)
  | zero =>
    rw [zero_mul]
    exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx =>
    have h1 := AddSubgroup.neg_mem _ hx
    convert h1 using 1
    exact neg_mul x h

/-- **The pieces exhaust the algebra**: every element lies in one of them. -/
theorem exists_mem_bifiltration (h : NilAffineHeckeRing n) : ∃ i j, h ∈ bifiltration n i j := by
  refine ⟨∑ w, 2 * ((coords h w).totalDegree : ℤ),
    ∑ w : Perm (Fin (n + 1)), 2 * (invCount w : ℤ), mem_bifiltration_iff.2 fun w _ => ⟨?_, ?_⟩⟩
  · exact Finset.single_le_sum (f := fun w => 2 * ((coords h w).totalDegree : ℤ))
      (fun _ _ => by positivity) (Finset.mem_univ w)
  · exact Finset.single_le_sum (f := fun w : Perm (Fin (n + 1)) => 2 * (invCount w : ℤ))
      (fun _ _ => by positivity) (Finset.mem_univ w)

/-! ### The form `t` on the pieces -/

/-- A composite of divided differences that does not kill a polynomial lowers its degree by at
least the number of its factors. -/
theorem totalDegree_wordOp_le (u : List (Fin n)) {p : MvPolynomial (Fin (n + 1)) ℤ}
    (h0 : wordOp u p ≠ 0) : (wordOp u p).totalDegree + u.length ≤ p.totalDegree := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [wordOp_cons, Module.End.mul_apply] at h0 ⊢
    have h1 := ih fun h => h0 (by rw [h, map_zero])
    have h2 := totalDegree_demazure_lt h0
    rw [List.length_cons]
    omega

/-- The longest permutation of `n + 1` letters has `(n + 1) n / 2` inversions. -/
theorem two_mul_invCount_revPerm (n : ℕ) :
    2 * invCount (Fin.revPerm : Perm (Fin (n + 1))) = (n + 1) * n := by
  have h1 : invCount (Fin.revPerm : Perm (Fin (n + 1))) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), if a < b then 1 else 0 := by
    rw [invCount, inversions, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp [Fin.rev_lt_rev]
  have h2 : ∀ a b : Fin (n + 1),
      ((if a < b then 1 else 0) + if b < a then 1 else 0) = if a = b then 0 else 1 := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · rw [if_pos h, if_neg h.asymm, if_neg h.ne]
    · simp [h]
    · rw [if_neg h.asymm, if_pos h, if_neg h.ne']
  rw [two_mul]
  conv_lhs => rw [h1]; arg 2; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, h2]
  simp [Finset.sum_ite, Finset.filter_ne]

/-- **The form `t` on the pieces**: it vanishes on `F^{≤(i,j)}` as soon as one of `i`, `j` is less
than `(n + 1) n`, twice the length of the longest permutation. -/
theorem frobeniusForm_eq_zero_of_mem_bifiltration {h : NilAffineHeckeRing n}
    (hh : h ∈ bifiltration n i j) (hij : i < (n + 1) * n ∨ j < (n + 1) * n) :
    frobeniusForm n h = 0 := by
  have hlen : 2 * (invCount (Fin.revPerm : Perm (Fin (n + 1))) : ℤ) = (n + 1) * n := by
    exact_mod_cast two_mul_invCount_revPerm n
  rw [frobeniusForm_apply]
  by_cases h0 : coords h Fin.revPerm = 0
  · rw [h0, map_zero]
  obtain ⟨h1, h2⟩ := mem_bifiltration_iff.1 hh _ h0
  have hc := (exists_isReduced (Fin.revPerm : Perm (Fin (n + 1)))).choose_spec
  have hred := hc.2
  rw [Garside.Perm.IsReduced, hc.1] at hred
  by_contra h3
  rw [permElement, polynomialRep_wordElement] at h3
  have h4 := totalDegree_wordOp_le _ h3
  omega

end ComplementaryLemmas.NilAffineBifiltration
