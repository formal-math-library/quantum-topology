import Canon.Other.Proofs.Lemmas.Knot.Cable.Circles
import Canon.Other.Proofs.Lemmas.Knot.GridCable.Erasure
import Canon.Other.Proofs.Lemmas.Knot.ResolutionSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GrowthBridge

/-!
# Extreme degrees of coloured Jones polynomials of link diagrams

In colour `n` only the cable with `n - 1` parallels of every component reaches the exponent
`(n - 1)² c + 2 (n - 1) s_A` of the coloured bracket, so an `A`-adequate link diagram has exactly
that top exponent. For knot diagrams the exponent is a bound, met only through the top cable, and
no coloured
Jones polynomial vanishes, as its value at `A = 1` is `± n`.
-/

noncomputable section

namespace Canon

open LaurentPolynomial Finset

namespace LinkDiagram

variable {D : LinkDiagram}

/-- The highest term of the coloured bracket of an `A`-adequate link diagram with all components
of colour `N`. -/
theorem hasTopTerm_coloredBracket (hA : D.IsAAdequate) (N : ℕ) :
    HasTopTerm (D.coloredBracket fun _ => (N : ℤ))
      ((N : ℤ) ^ 2 * D.numCrossings + 2 * N * D.stateCircles ∅)
      ((-1) ^ (N * D.stateCircles ∅)) := by
  classical
  obtain ⟨hm, hdeg⟩ := chebyshevS_monic_and_natDegree ℤ N
  have hlead : (Polynomial.Chebyshev.S ℤ (N : ℤ)).coeff N = 1 := by
    have h := hm.coeff_natDegree
    rwa [hdeg] at h
  have hterm : ∀ j ∈ Fintype.piFinset fun _ : D.Component =>
      (Polynomial.Chebyshev.S ℤ (N : ℤ)).support,
      HasTopTerm (C (∏ i, (Polynomial.Chebyshev.S ℤ (N : ℤ)).coeff (j i)) *
          (D.cable j).kauffmanBracket)
        ((N : ℤ) ^ 2 * D.numCrossings + 2 * N * D.stateCircles ∅)
        (if j = fun _ => N then (-1) ^ (N * D.stateCircles ∅) else 0) := by
    intro j hj
    rw [Fintype.mem_piFinset] at hj
    have hle : ∀ i, j i ≤ N := fun i =>
      (Polynomial.le_natDegree_of_mem_supp _ (hj i)).trans hdeg.le
    by_cases hjN : j = fun _ => N
    · subst hjN
      rw [if_pos rfl]
      simpa [hlead] using hasTopTerm_kauffmanBracket_cable hA N
    · rw [if_neg hjN]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hjN
      have hi' : j i < N := lt_of_le_of_ne (hle i) hi
      have hN : 2 ≤ N := by
        by_contra hlt
        obtain rfl : N = 1 := by omega
        have hz : j i = 0 := by omega
        have := hj i
        rw [hz] at this
        simp at this
      obtain ⟨a, ha⟩ :=
        UnorientedDiagram.exists_hasTopTerm_kauffmanBracket (D.cable j).toUnorientedDiagram
      have hC := (hasTopTerm_C_mul_T (∏ i, (Polynomial.Chebyshev.S ℤ (N : ℤ)).coeff (j i)) 0).mul ha
      simp only [T_zero, mul_one, zero_add] at hC
      exact hC.of_lt (by exact_mod_cast cable_exponent_lt hN hle hi')
  have hmem : (fun _ => N) ∈ Fintype.piFinset fun _ : D.Component =>
      (Polynomial.Chebyshev.S ℤ (N : ℤ)).support :=
    Fintype.mem_piFinset.2 fun _ => Polynomial.mem_support_iff.2 (by rw [hlead]; exact one_ne_zero)
  have h := hasTopTerm_sum _ hterm
  rwa [sum_ite_eq', if_pos hmem] at h

/-- The highest term of the coloured Jones polynomial of an `A`-adequate link diagram. -/
theorem hasTopTerm_coloredJones (hA : D.IsAAdequate) {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℤ, a ≠ 0 ∧ HasTopTerm (D.coloredJones n)
      (-(((n : ℤ) ^ 2 - 1) * D.writhe) + (((n - 1 : ℕ) : ℤ) ^ 2 * D.numCrossings +
        2 * ((n - 1 : ℕ) : ℤ) * D.stateCircles ∅)) a := by
  have hN : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  refine ⟨_, mul_ne_zero (Units.ne_zero (((n : ℤ) - 1) * (1 + D.writhe)).negOnePow)
    (pow_ne_zero ((n - 1) * D.stateCircles ∅) (by decide : (-1 : ℤ) ≠ 0)), ?_⟩
  rw [coloredJones, hN]
  exact (hasTopTerm_C_mul_T _ _).mul (hasTopTerm_coloredBracket hA (n - 1))

/-- The lowest degree in `q` of an `A`-adequate link diagram, exactly. -/
theorem minQDegree_coloredJones_of_isAAdequate (hA : D.IsAAdequate) {n : ℕ} (hn : 1 ≤ n) :
    minQDegree (D.coloredJones n) = -(D.numNegative : ℚ) / 2 * (n : ℚ) ^ 2 +
      ((D.numCrossings : ℚ) - D.stateCircles ∅) / 2 * n +
      ((D.stateCircles ∅ : ℚ) - D.numPositive) / 2 := by
  obtain ⟨a, ha, h⟩ := hasTopTerm_coloredJones hA hn
  rw [minQDegree, h.degree_eq ha, WithBot.unbotD_coe]
  have hw : (D.writhe : ℚ) = D.numPositive - D.numNegative := by
    rw [writhe_eq_sub]; push_cast; rfl
  have hc : (D.numPositive : ℚ) + D.numNegative = D.numCrossings := by
    exact_mod_cast D.numPositive_add_numNegative
  push_cast [Nat.cast_sub hn]
  rw [hw]
  linear_combination (((n : ℚ) ^ 2) / 4 + 1 / 4) * hc

/-- The mirror image is `A`-adequate exactly when the diagram is `B`-adequate. -/
theorem isAAdequate_mirror_iff : D.mirror.IsAAdequate ↔ D.IsBAdequate := by
  let k : Fin D.numCrossings → Fin 4 := fun c => if D.isPositive c then 3 else 1
  have hk : ∀ d, k d = 1 ∨ k d = 3 := fun d => by
    cases h : D.isPositive d <;> simp [k, h]
  have hedge : ∀ y, D.rotateSlots k (D.mirror.edge y) = D.edge (D.rotateSlots k y) := fun y =>
    (D.rotateSlots k).apply_symm_apply _
  have hsmooth : ∀ y : Fin D.numCrossings × Fin 4,
      D.rotateSlots k (D.mirror.smoothPartner ∅ y) =
        D.smoothPartner univ (D.rotateSlots k y) := by
    rintro ⟨d, s⟩
    show (d, (if d ∈ (∅ : Finset (Fin D.numCrossings)) then ![3, 2, 1, 0] s
        else ![1, 0, 3, 2] s) + k d) =
      (d, if d ∈ univ then ![3, 2, 1, 0] (s + k d) else ![1, 0, 3, 2] (s + k d))
    rw [if_pos (mem_univ d), if_neg (notMem_empty d)]
    refine congrArg (Prod.mk d) ?_
    rcases hk d with h | h <;> rw [h] <;> revert s <;> decide
  have hrel : ∀ x y, D.mirror.stateSetoid ∅ x y ↔
      D.stateSetoid univ (D.rotateSlots k x) (D.rotateSlots k y) := by
    intro x y
    constructor
    · intro h
      refine Setoid.eqvGen_le (s := (D.stateSetoid univ).comap (D.rotateSlots k)) ?_ h
      rintro u _ (rfl | rfl)
      · exact .rel _ _ (Or.inl (hedge u).symm)
      · exact .rel _ _ (Or.inr (hsmooth u).symm)
    · intro h
      suffices key : D.stateSetoid univ ≤
          (D.mirror.stateSetoid ∅).comap (D.rotateSlots k).symm by
        have e : D.mirror.stateSetoid ∅ ((D.rotateSlots k).symm (D.rotateSlots k x))
            ((D.rotateSlots k).symm (D.rotateSlots k y)) := key h
        erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e
        exact e
      refine Setoid.eqvGen_le ?_
      rintro u _ (rfl | rfl)
      · refine .rel _ _ (Or.inl ?_)
        exact (D.rotateSlots k).injective ((hedge _).trans
          (by erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
      · refine .rel _ _ (Or.inr ?_)
        exact (D.rotateSlots k).injective ((hsmooth _).trans
          (by erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
  have h03 : ∀ c, D.stateSetoid univ (c, 0) (c, 3) := fun c =>
    .rel _ _ (Or.inr (congrArg (Prod.mk c) (if_pos (mem_univ c))))
  have h12 : ∀ c, D.stateSetoid univ (c, 1) (c, 2) := fun c =>
    .rel _ _ (Or.inr (congrArg (Prod.mk c) (if_pos (mem_univ c))))
  have hsame : ∀ c : Fin D.numCrossings,
      D.mirror.stateSetoid ∅ (c, 0) (c, 2) ↔ D.stateSetoid univ (c, 0) (c, 2) := fun c => by
    refine (hrel _ _).trans ?_
    show D.stateSetoid univ (c, 0 + k c) (c, 2 + k c) ↔ _
    rcases hk c with h | h <;> rw [h]
    · exact ⟨fun e => .trans _ _ _ (h03 c) (.trans _ _ _ (.symm _ _ e) (h12 c)),
        fun e => .trans _ _ _ (h12 c) (.trans _ _ _ (.symm _ _ e) (h03 c))⟩
    · exact ⟨fun e => .trans _ _ _ (h03 c) (.trans _ _ _ e (h12 c)),
        fun e => .trans _ _ _ (.symm _ _ (h03 c)) (.trans _ _ _ e (.symm _ _ (h12 c)))⟩
  constructor
  · intro h c hc
    exact h c ((mem_closureUnder_iff D.mirror.edge_injective
      (D.mirror.smoothPartner_involutive _).injective).2 ((hsame c).2
        ((mem_closureUnder_iff D.edge_injective (D.smoothPartner_involutive _).injective).1 hc)))
  · intro h (c : Fin D.numCrossings) hc
    exact h c ((mem_closureUnder_iff D.edge_injective
      (D.smoothPartner_involutive _).injective).2 ((hsame c).1
        ((mem_closureUnder_iff D.mirror.edge_injective
          (D.mirror.smoothPartner_involutive _).injective).1 hc)))

/-- The mirror image has a negative crossing for each positive one. -/
theorem numNegative_mirror (D : LinkDiagram) : D.mirror.numNegative = D.numPositive := by
  rw [numNegative, numPositive, Finset.card_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun (c : Fin D.numCrossings) _ => by
    show (if (!D.isPositive c) = false then 1 else 0) = _
    cases D.isPositive c <;> rfl

/-- The mirror image has a positive crossing for each negative one. -/
theorem numPositive_mirror (D : LinkDiagram) : D.mirror.numPositive = D.numNegative := by
  rw [numNegative, numPositive, Finset.card_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun (c : Fin D.numCrossings) _ => by
    show (if (!D.isPositive c) = true then 1 else 0) = _
    cases D.isPositive c <;> rfl

/-- The all-`A` circles of the mirror image are the all-`B` circles. -/
theorem stateCircles_mirror_empty (D : LinkDiagram) :
    D.mirror.stateCircles ∅ = D.stateCircles univ :=
  UnorientedDiagram.stateCircles_rotate (D := D.toUnorientedDiagram) _ ∅ univ fun c => by
    cases h : D.isPositive c <;> simp [Xor]

/-- The highest degree in `q` of a `B`-adequate link diagram, exactly. -/
theorem maxQDegree_coloredJones_of_isBAdequate (hB : D.IsBAdequate) {n : ℕ} (hn : 1 ≤ n) :
    maxQDegree (D.coloredJones n) = (D.numPositive : ℚ) / 2 * (n : ℚ) ^ 2 +
      ((D.stateCircles univ : ℚ) - D.numCrossings) / 2 * n +
      ((D.numNegative : ℚ) - D.stateCircles univ) / 2 := by
  have h := minQDegree_coloredJones_of_isAAdequate (isAAdequate_mirror_iff.2 hB) hn
  rw [coloredJones_mirror, minQDegree_invert, numNegative_mirror, numPositive_mirror,
    stateCircles_mirror_empty] at h
  have hc : D.mirror.numCrossings = D.numCrossings := rfl
  rw [hc] at h
  linarith

/-- The coloured Jones polynomials of an `A`-adequate link diagram are non-zero. -/
theorem coloredJones_ne_zero_of_isAAdequate (hA : D.IsAAdequate) {n : ℕ} (hn : 1 ≤ n) :
    D.coloredJones n ≠ 0 :=
  let ⟨_, ha, h⟩ := hasTopTerm_coloredJones hA hn
  h.ne_zero ha

/-- The coloured Jones polynomials of a `B`-adequate link diagram are non-zero. -/
theorem coloredJones_ne_zero_of_isBAdequate (hB : D.IsBAdequate) {n : ℕ} (hn : 1 ≤ n) :
    D.coloredJones n ≠ 0 := fun h =>
  coloredJones_ne_zero_of_isAAdequate (isAAdequate_mirror_iff.2 hB) hn
    (by rw [coloredJones_mirror, h, map_zero])

/-- The reduced coloured Jones polynomial is non-zero when the unreduced one is. -/
theorem reducedColoredJones_ne_zero {n : ℕ} (hn : 1 ≤ n) (h : D.coloredJones n ≠ 0) :
    D.reducedColoredJones n ≠ 0 := by
  rw [reducedColoredJones]
  exact div_ne_zero ((map_ne_zero_iff _ QHolonomicity.intLaurentToRatFunc_injective).2 h)
    ((map_ne_zero_iff _ QHolonomicity.intLaurentToRatFunc_injective).2
      ((hasTopTerm_bracketQInt hn).ne_zero one_ne_zero))

/-- A cable with `m` parallels of a knot diagram has the bracket `((-1) ^ c (-2)) ^ m` at `A = 1`,
`c` the number of crossings of the diagram. -/
theorem eval₂_one_kauffmanBracket_cable (hD : D.IsKnotDiagram) (m : ℕ) :
    eval₂ (RingHom.id ℤ) 1 (D.cable fun _ => m).kauffmanBracket =
      ((-1) ^ D.numCrossings * (-2)) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [cable_zero_kauffmanBracket, map_one, pow_zero]
  have : NeZero m := ⟨hm.ne'⟩
  have h := D.isGridCable_cable m
  have hn := h.numCrossings_eq
  obtain ⟨hfree, φ, hport, hgrid⟩ := h
  have hcomp : (D.cable fun _ => m).numComponents = m := by
    rw [UnorientedDiagram.numComponents_gridCable hfree hport hgrid,
      show D.numComponents = 1 from hD, mul_one]
  simp only [UnorientedDiagram.kauffmanBracket, circleValue, map_sum, map_mul, map_pow, map_sub,
    map_neg, eval₂_T, one_zpow, Units.val_one, one_mul]
  rw [show (-(1 : ℤ) - 1) = -2 by norm_num,
    (D.cable fun _ => m).sum_neg_two_pow_stateCircles, hcomp, hn, mul_pow, ← pow_mul]
  congr 1
  rw [neg_one_pow_congr]
  rcases Nat.even_or_odd m with he | ho
  · simp [he, Nat.even_pow]
  · simp [Nat.not_even_iff_odd.2 ho, Nat.even_mul, Nat.even_pow]

/-- The coloured Jones polynomial of a knot diagram in a positive colour is not zero. -/
theorem coloredJones_ne_zero (hD : D.IsKnotDiagram) {n : ℕ} (hn : 1 ≤ n) :
    D.coloredJones n ≠ 0 := by
  intro h0
  have h := congrArg (eval₂ (RingHom.id ℤ) 1) h0
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [coloredJones, map_mul, map_mul, eval₂_C, eval₂_T, map_zero,
    show ((N + 1 : ℕ) : ℤ) - 1 = N by push_cast; ring, coloredBracket_eq_sum_cable hD,
    Polynomial.sum_def, map_sum] at h
  simp only [map_mul, eval₂_C, eval₂_one_kauffmanBracket_cable hD, RingHom.id_apply, one_zpow,
    Units.val_one, mul_one] at h
  have he : ∀ x : ℤ, (Polynomial.Chebyshev.S ℤ (N : ℤ)).eval x =
      ∑ m ∈ (Polynomial.Chebyshev.S ℤ (N : ℤ)).support,
        (Polynomial.Chebyshev.S ℤ (N : ℤ)).coeff m * x ^ m := fun x => by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [← he] at h
  rcases neg_one_pow_eq_or ℤ D.numCrossings with hc | hc <;> rw [hc] at h
  · rw [one_mul, Polynomial.Chebyshev.S_eval_neg_two] at h
    simp only [Int.cast_id, mul_eq_zero, Units.ne_zero, false_or] at h
    omega
  · rw [show (-1 : ℤ) * -2 = 2 by norm_num, Polynomial.Chebyshev.S_eval_two] at h
    simp only [Int.cast_id, mul_eq_zero, Units.ne_zero, false_or] at h
    omega

section Knot

variable (hK : D.IsKnotDiagram)
include hK

/-- No exponent of the coloured Jones polynomial of a knot diagram is above that of an adequate
one, and the coefficient there is, up to sign, that of the top cable. -/
theorem hasTopTerm_coloredJones_le {n : ℕ} (hn : 1 ≤ n) :
    HasTopTerm (D.coloredJones n)
      (-(((n : ℤ) ^ 2 - 1) * D.writhe) + (((n - 1 : ℕ) : ℤ) ^ 2 * D.numCrossings +
        2 * ((n - 1 : ℕ) : ℤ) * D.stateCircles ∅))
      ((((n : ℤ) - 1) * (1 + D.writhe)).negOnePow *
        (D.cable fun _ => n - 1).kauffmanBracket.coeff
          (((n - 1 : ℕ) : ℤ) ^ 2 * D.numCrossings +
            2 * ((n - 1 : ℕ) : ℤ) * D.stateCircles ∅)) := by
  have hN : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  have htop : ∀ m : ℕ, HasTopTerm (D.cable fun _ => m).kauffmanBracket
      (m ^ 2 * D.numCrossings + 2 * m * D.stateCircles ∅ : ℤ)
      ((D.cable fun _ => m).kauffmanBracket.coeff
        (m ^ 2 * D.numCrossings + 2 * m * D.stateCircles ∅ : ℤ)) := by
    intro m
    refine ⟨fun e he => ?_, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [cable_zero_kauffmanBracket]
      have h := (hasTopTerm_C_mul_T (1 : ℤ) 0).1 e (by simpa using he)
      simpa using h
    · have : NeZero m := ⟨hm.ne'⟩
      have h := D.isGridCable_cable m
      obtain ⟨a, ha⟩ := UnorientedDiagram.exists_hasTopTerm_kauffmanBracket
        (D.cable fun _ => m).toUnorientedDiagram
      refine ha.1 e ?_
      rw [h.stateCircles_empty, h.numCrossings_eq]
      push_cast
      linarith
  have hsum := hasTopTerm_chebyshev_sum (d := fun m : ℕ =>
      ((m : ℤ) ^ 2 * D.numCrossings + 2 * m * D.stateCircles ∅ : ℤ)) (n - 1)
    (fun m _ => htop m) fun m hm => ?_
  · rw [← coloredBracket_eq_sum_cable hK] at hsum
    rw [coloredJones, hN]
    exact (hasTopTerm_C_mul_T _ _).mul hsum
  · have h1 : (m : ℤ) < (n - 1 : ℕ) := by exact_mod_cast hm
    have h2 : (1 : ℤ) ≤ D.stateCircles ∅ := by
      exact_mod_cast one_le_stateCircles_of_isKnotDiagram hK ∅
    have h3 : (m : ℤ) ^ 2 * D.numCrossings ≤ ((n - 1 : ℕ) : ℤ) ^ 2 * D.numCrossings :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1.le 2) (by positivity)
    nlinarith

end Knot

end LinkDiagram

end Canon

end
