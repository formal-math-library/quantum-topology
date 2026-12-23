import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Satellite
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.TorusBraidWord
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.TorusTrace

/-!
# The coloured Jones polynomial of a closed torus braid

The coloured bracket of the closure of `(0 1 ⋯ (n - 1)) ^ q` is the weighted trace of the crossings
in descending order, which by cyclicity is that of the ascending order. So `A² - A⁻²` times its
coloured Jones polynomial is Morton's sum.

## Main results

* `Canon.TorusKnotJones.trace_mul_descProd_pow`
* `Canon.TorusKnotJones.coloredJones_torusWord`
-/

noncomputable section

open Matrix Finset LaurentPolynomial Canon.QHolonomicity Canon.QHolonomicity.WeightModule

namespace Canon.TorusKnotJones

section Cyclic

variable {G R : Type*} [Monoid G] (s : ℕ → G) (t : G → R) (F : G) {n : ℕ}

/-- Under a trace, a weight that commutes with the factors and far commutation make the descending
and the ascending product of the same factors interchangeable in every power. -/
theorem trace_mul_descProd_pow (ht : ∀ x y, t (x * y) = t (y * x))
    (hF : ∀ i < n, Commute F (s i))
    (hfar : ∀ i j, i + 2 ≤ j → j < n → Commute (s i) (s j)) (q : ℕ) :
    t (F * descProd s 0 n ^ q) = t (F * ascProd s 0 n ^ q) := by
  suffices ∀ k, k ≤ n → t (F * (descProd s 0 k * ascProd s k (n - k)) ^ q) =
      t (F * ascProd s 0 n ^ q) by
    simpa using this n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih (by omega)]
    set x := descProd s 0 k
    set w := s k * ascProd s (k + 1) (n - (k + 1))
    have hxF : Commute F x := commute_descProd s fun i _ hi => hF i (by omega)
    have hxz : Commute x (ascProd s (k + 1) (n - (k + 1))) :=
      commute_ascProd s fun j hj hj' =>
        (commute_descProd s (x := s j) fun i _ hi => (hfar i j (by omega) (by omega)).symm).symm
    have hold : descProd s 0 k * ascProd s k (n - k) = x * w := by
      rw [show n - k = 1 + (n - (k + 1)) by omega, ascProd_add, ascProd_succ, ascProd_zero, one_mul,
        add_zero]
    have hnew : descProd s 0 (k + 1) * ascProd s (k + 1) (n - (k + 1)) = w * x := by
      rw [descProd_succ, zero_add, mul_assoc, hxz.eq, ← mul_assoc]
    rw [hold, hnew]
    cases q with
    | zero => simp
    | succ r =>
      have hslide : ∀ r, (x * w) ^ (r + 1) = x * ((w * x) ^ r * w) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih => rw [pow_succ', ih, pow_succ' (w * x) r]; simp only [mul_assoc]
      rw [hslide, ← mul_assoc F, hxF.eq, mul_assoc x, ht x, mul_assoc, mul_assoc,
        pow_succ]
      simp only [w, mul_assoc]

end Cyclic

variable (N n q : ℕ)

/-- Reversing the weights does not change the weighted trace of the torus braid. -/
theorem sum_zpow_neg_labelWeight (a : (ℤ[T;T⁻¹])ˣ) :
    ∑ w, ((a ^ (-labelWeight N n w) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
        (colourProd laurentVariable N n ^ q) w w =
      ∑ w, ((a ^ labelWeight N n w : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
        (colourProd laurentVariable N n ^ q) w w := by
  set S : Finset ℤ := univ.image (labelWeight N n) ∪ univ.image fun w => -labelWeight N n w
  have h₁ : ∀ w : Fin (n + 1) → Fin N, labelWeight N n w ∈ S := fun w =>
    mem_union_left _ (mem_image_of_mem _ (mem_univ w))
  have h₂ : ∀ w : Fin (n + 1) → Fin N, -labelWeight N n w ∈ S := fun w =>
    mem_union_right _ (mem_image_of_mem (fun w => -labelWeight N n w) (mem_univ w))
  rw [← sum_fiberwise_of_maps_to (fun w _ => h₁ w)
      (fun w => ((a ^ labelWeight N n w : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) * _),
    ← sum_fiberwise_of_maps_to (fun w _ => h₂ w)
      (fun w => ((a ^ (-labelWeight N n w) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) * _)]
  refine sum_congr rfl fun μ _ => ?_
  have hl : ∀ w ∈ univ.filter (fun w => -labelWeight N n w = μ),
      ((a ^ (-labelWeight N n w) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
          (colourProd laurentVariable N n ^ q) w w =
        ((a ^ μ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) * (colourProd laurentVariable N n ^ q) w w :=
    fun w hw => by rw [(mem_filter.1 hw).2]
  have hr : ∀ w ∈ univ.filter (fun w => labelWeight N n w = μ),
      ((a ^ labelWeight N n w : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
          (colourProd laurentVariable N n ^ q) w w =
        ((a ^ μ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) * (colourProd laurentVariable N n ^ q) w w :=
    fun w hw => by rw [(mem_filter.1 hw).2]
  rw [sum_congr rfl hl, sum_congr rfl hr, ← mul_sum, ← mul_sum]
  congr 1
  refine Eq.trans ?_ (fiberTrace_neg N n q μ)
  rw [fiberTrace]
  exact sum_congr (filter_congr fun w _ => by omega) fun w _ => rfl

variable {n q}

/-- The coloured bracket of the closed torus word is the framing factor times the weighted trace
of the Laurent form of the torus braid. -/
theorem coloredBracket_torusWord (hn : 1 ≤ n) (hq : Nat.Coprime q (n + 1)) :
    ((torusWord n q).closureDiagram.coloredBracket fun _ => (N : ℤ) - 1) =
      T (((N : ℤ) ^ 2 - 1) * ((n * q : ℕ) : ℤ)) *
        ∑ w, (((-laurentVariable ^ 2) ^ labelWeight N n w : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
          (colourProd laurentVariable N n ^ q) w w := by
  set A := QHolonomicity.bracketUnit
  set M := irreducible A N
  have hinj := QHolonomicity.bracketUnit_zpow_inj
  rw [← sum_zpow_neg_labelWeight]
  apply intLaurentToRatFunc_injective
  rw [CableFormula.coloredBracket_closureDiagram (by omega) (isKnotDiagram_torusWord hq)
    (isAscending_torusWord n q) N]
  set F : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) (RatFunc ℚ) :=
    diagonal fun t => (((-A ^ 2) ^ (-(M.power A (n + 1)).wt t) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
  have hF : ∀ i, Commute F (crossingOp A N n i) := fun i => by
    ext x y
    rw [diagonal_mul, mul_diagonal]
    by_cases h : crossingOp A N n i x y = 0
    · simp [h]
    · rw [preservesWeight_crossingOp i h, mul_comm]
  have hact : CableFormula.windowAction A M (n + 1) (CableFormula.natLetters (torusWord n q)) =
      descProd (crossingOp A N n) 0 n ^ q := by
    rw [CableFormula.windowAction_natLetters, CableFormula.braidAction, torusWord,
      List.reverse_flatten, List.map_replicate, List.reverse_replicate, List.map_flatten,
      List.map_replicate, List.prod_flatten, List.map_replicate, List.prod_replicate, descProd]
    congr 1
    rw [List.map_reverse]
    congr 2
    rw [List.map_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have hi : (i : ℕ) < n := by have := i.isLt; omega
    simp only [Function.comp_apply, zero_add, crossingOp, dif_pos hi]
    rfl
  have htr : ∀ X : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) (RatFunc ℚ),
      ∑ s, (((-A ^ 2) ^ (-∑ p, M.wt (s p)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * X s s =
        (F * X).trace := fun X => by
    simp [F, Matrix.trace, diagonal_mul, wt_power]
  rw [hact, htr, trace_mul_descProd_pow _ _ _ (fun x y => trace_mul_comm x y) (fun i _ => hF i)
    (fun i j h _ => crossingOp_commute_of_le i j h), ← htr, map_mul, map_sum, mul_sum,
    intLaurentToRatFunc_T, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  refine sum_congr rfl fun w _ => ?_
  have hd := torusMatrix_pow_diag (A := A) N n hinj q w
  rw [show ascProd (crossingOp A N n) 0 n = torusMatrix A N n from rfl, hd, map_mul,
    show A = Units.map intLaurentToRatFunc.toMonoidHom laurentVariable from
      map_laurentVariable.symm, ← colourProd_map, ← map_pow intLaurentToRatFunc.mapMatrix,
    mul_left_comm]
  rw [show Units.map intLaurentToRatFunc.toMonoidHom laurentVariable = QHolonomicity.bracketUnit
    from map_laurentVariable]
  congr 2
  change _ = ((Units.map intLaurentToRatFunc.toMonoidHom
    ((-laurentVariable ^ 2) ^ (-labelWeight N n w))) : (RatFunc ℚ)ˣ).val
  rw [map_zpow, ← wt_power, wt_power_irreducible]
  congr 2
  exact Units.ext (by simp [← map_laurentVariable])

/-- `A² - A⁻²` times the coloured Jones polynomial of the closed torus word is Morton's sum. -/
theorem coloredJones_torusWord (hn : 1 ≤ n) (hq : Nat.Coprime q (n + 1)) :
    (T 2 - T (-2)) * (torusWord n q).closureDiagram.coloredJones N =
      mortonSum ((n + 1 : ℕ) : ℤ) q N := by
  have ha : (T 2 - T (-2) : ℤ[T;T⁻¹]) = -(((-laurentVariable ^ 2 : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) -
      (((-laurentVariable ^ 2)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])) := by
    have h1 := val_negSq_zpow 1
    have h2 := val_negSq_zpow (-1)
    rw [zpow_one] at h1
    rw [zpow_neg_one] at h2
    rw [h1, h2]
    simp
    ring
  rw [LinkDiagram.coloredJones, writhe_torusWord, coloredBracket_torusWord N hn hq, mul_assoc,
    ← mul_assoc (T _) (T _), ← T_add, show -(((N : ℤ) ^ 2 - 1) * ((n * q : ℕ) : ℤ)) +
      ((N : ℤ) ^ 2 - 1) * ((n * q : ℕ) : ℤ) = 0 by ring, T_zero, one_mul, mul_left_comm, ha,
    neg_mul, quantumTrace_eq_mortonSum N n q hq, mul_neg, zsmul_eq_mul,
    ← map_intCast (C : ℤ →+* ℤ[T;T⁻¹]),
    ← mul_assoc, ← map_mul, ← neg_mul, ← map_neg, Int.cast_id]
  rw [show -((((((N : ℤ) - 1) * (1 + ((n * q : ℕ) : ℤ))).negOnePow : ℤˣ) : ℤ) *
      ((((((n : ℤ) + 1) * ((N : ℤ) - 1) + 1).negOnePow : ℤˣ)) : ℤ)) = 1 from ?_]
  · simp
  rw [← Units.val_mul, ← Int.negOnePow_add, ← Units.val_neg, Units.val_eq_one]
  obtain ⟨k, hk⟩ : Even (((n * q : ℕ) : ℤ) + n) := by
    rw [show ((n * q : ℕ) : ℤ) + n = ((n * (q + 1) : ℕ) : ℤ) by push_cast; ring,
      Int.even_coe_nat, Nat.even_mul]
    rcases Nat.even_or_odd n with h | h
    · exact Or.inl h
    · refine Or.inr (Odd.add_odd ?_ odd_one)
      by_contra hq2
      rw [Nat.not_odd_iff_even] at hq2
      have h2 : 2 ∣ Nat.gcd q (n + 1) :=
        Nat.dvd_gcd hq2.two_dvd (h.add_one).two_dvd
      rw [hq.gcd_eq_one] at h2
      omega
  rw [show ((N : ℤ) - 1) * (1 + ((n * q : ℕ) : ℤ)) + (((n : ℤ) + 1) * ((N : ℤ) - 1) + 1) =
    2 * (((N : ℤ) - 1) * (k + 1)) + 1 by linear_combination ((N : ℤ) - 1) * hk,
    Int.negOnePow_two_mul_add_one, neg_neg]

end Canon.TorusKnotJones

end
