import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredBracketKink
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspSpin

/-!
# The coloured bracket of a double

If the cables of a diagram are the cables of a cut diagram with the cabled clasp in the box, its
coloured bracket is a combination of the even coloured brackets of the closure, the coefficients
being differences of clasp traces on an irreducible module.

## Main results

* `Canon.WhiteheadDouble.coloredBracket_eq_sum`
* `Canon.WhiteheadDouble.coloredJones_eq_sum`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon.WhiteheadDouble

open QHolonomicity QHolonomicity.WeightModule

variable {F : Type*} [Field F] (A : Fˣ)

theorem tensorPower_raise_pow_eq_zero {j L : ℕ} (h : j < L) :
    (tensorPower A j).raise ^ L = 0 := by
  ext x y
  by_contra h0
  have h1 := (tensorPower A j).wt_raise_pow L x y h0
  rw [wt_tensorPower, wt_tensorPower] at h1
  have := (wordWeight_mem_Icc x).2
  have := (wordWeight_mem_Icc y).1
  omega

/-- The clasp trace vanishes on odd weights. -/
theorem claspTrace_of_odd {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) (M : WeightModule F ι)
    {μ : ℤ} (hμ : Odd μ) : claspTrace A L M μ = 0 := by
  rw [claspTrace, filter_false_of_mem fun kl _ h => ?_, sum_empty]
  obtain ⟨m, hm⟩ := hμ
  omega

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (h : ∀ k, Odd k → f k = 0) (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), f k = ∑ c ∈ range (n + 1), f (2 * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ (n + 1), h (2 * n + 1) ⟨n, rfl⟩, add_zero,
      show 2 * n + 1 + 1 = 2 * (n + 1) by ring]

variable {φ : ℤ[T;T⁻¹] →+* F}

/-- The coloured bracket of a double is a combination of the even coloured brackets of the
companion. -/
theorem coloredBracket_eq_sum (hφ : Function.Injective φ) (ha : φ (T 1) = A)
    {D D' : LinkDiagram} (hD : D.IsKnotDiagram) (hD' : D'.IsKnotDiagram) (K : CutDiagram)
    (ψ : Fin K.numCrossings ≃ Fin D.numCrossings)
    (hψ : ∀ x, D.edge (Prod.map ψ id x) = Prod.map ψ id (K.closeEdge x)) (σ : Bool)
    (hcable : ∀ j : ℕ, φ (D'.cable fun _ => j).kauffmanBracket =
      K.eval (A : F) ((A⁻¹ : Fˣ) : F) (modelLoop A) (j + 0 + j)
        (claspTangle (A : F) ((A⁻¹ : Fˣ) : F) (modelLoop A) σ j))
    {n L : ℕ} (hL : n < L) :
    φ (D'.coloredBracket fun _ => (n : ℤ)) = ∑ c ∈ range (n + 1),
      (claspTrace (if σ then A⁻¹ else A) L (irreducible (if σ then A⁻¹ else A) (n + 1)) (2 * c) -
        claspTrace (if σ then A⁻¹ else A) L (irreducible (if σ then A⁻¹ else A) (n + 1))
          (2 * c + 2)) *
      φ (D.coloredBracket fun _ => ((2 * c : ℕ) : ℤ)) := by
  set B := if σ then A⁻¹ else A with hB
  have hT : ∀ m : ℕ, φ (T (m : ℤ)) = (A : F) ^ m := fun m => by
    rw [← ha, ← map_pow, T_pow, mul_one]
  have hA : ∀ m : ℕ, m ≠ 0 → (A : F) ^ m ≠ 1 := fun m hm h => by
    rw [← hT, ← map_one φ] at h
    have := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (m : ℤ)) (hφ h)
    simp only [← T_zero (R := ℤ), T_apply] at this
    rw [if_pos trivial, if_neg (by omega)] at this
    exact one_ne_zero this
  have hb : φ (T (-1)) = ((A⁻¹ : Fˣ) : F) := by
    refine eq_inv_of_mul_eq_one_left ?_ |>.trans (Units.val_inv_eq_inv_val A).symm
    rw [← ha, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
  have hd : φ circleValue = modelLoop A := by
    rw [show circleValue = -(T 1 ^ 2) - T (-1) ^ 2 by rw [circleValue, T_pow, T_pow]; rfl,
      map_sub, map_neg, map_pow, map_pow, ha, hb, modelLoop, loopValue_forms]
  have hu : ∀ k : ℕ, IsUnit ((Polynomial.Chebyshev.S F k).eval (modelLoop A)) := fun k => by
    rw [← hd, ← Polynomial.Chebyshev.map_S φ, Polynomial.eval_map, Polynomial.eval₂_hom]
    exact ((map_ne_zero_iff _ hφ).2 (chebyshevS_eval_circleValue_ne_zero k)).isUnit
  have hab : (A : F) * ((A⁻¹ : Fˣ) : F) = 1 := A.mul_inv
  have hd' : modelLoop A + (A : F) ^ 2 + ((A⁻¹ : Fˣ) : F) ^ 2 = 0 := by
    rw [modelLoop, loopValue_forms]; ring
  have hF := fun m (p : Fin (m + 1))
      (u : TLCat.of (modelLoop A) (m + 2) ⟶ TLCat.of (modelLoop A) m) =>
    K.eval_comp_cupAt p hab hd' u
  have hJ : ∀ k : ℕ, K.eval (A : F) ((A⁻¹ : Fˣ) : F) (modelLoop A) k
      (TL.jonesWenzl (modelLoop A) k).asHom = φ (D.coloredBracket fun _ => (k : ℤ)) := fun k =>
    (K.coloredBracket_eq_eval hD ψ hψ φ ha hb hd fun i _ _ => hu i).symm
  set f : ℕ → ℤ → F := fun j k => if σ then
      claspTrace A⁻¹ L (tensorPower A j).dual (-k) -
        claspTrace A⁻¹ L (tensorPower A j).dual (-(k + 2))
    else claspTrace A L (tensorPower A j) k - claspTrace A L (tensorPower A j) (k + 2) with hf
  have hmult : ∀ j ≤ n, ∀ k : ℤ, multiplicityTrace A (j + 0 + j) k
      (claspTangle (A : F) ((A⁻¹ : Fˣ) : F) (modelLoop A) σ j) = f j k := fun j hj k => by
    have hLj := tensorPower_raise_pow_eq_zero A (lt_of_le_of_lt hj hL)
    cases σ
    · exact multiplicityTrace_claspTangle_false A hA hLj k
    · exact multiplicityTrace_claspTangle_true A hA hLj k
  have hexp : ∀ j ≤ n, φ (D'.cable fun _ => j).kauffmanBracket =
      ∑ k ∈ range (2 * n + 1), f j k * φ (D.coloredBracket fun _ => (k : ℤ)) := fun j hj => by
    rw [hcable, eq_sum_multiplicityTrace A hA
      (fun m => K.eval (A : F) ((A⁻¹ : Fˣ) : F) (modelLoop A) m) hF fun i _ _ => hu i]
    rw [sum_subset (range_mono (by omega : j + 0 + j + 1 ≤ 2 * n + 1)) fun k _ hk => by
      rw [multiplicityTrace_eq_zero A (by simp only [mem_range] at hk; omega),
        LinearMap.zero_apply, zero_mul]]
    exact sum_congr rfl fun k _ => by rw [hmult j hj, hJ]
  have hcheb : ∀ k : ℤ, ∑ j ∈ (Polynomial.Chebyshev.S ℤ (n : ℤ)).support,
      ((Polynomial.Chebyshev.S ℤ (n : ℤ)).coeff j : F) * f j k =
      claspTrace B L (irreducible B (n + 1)) k -
        claspTrace B L (irreducible B (n + 1)) (k + 2) := fun k => by
    simp only [hf, hB]
    cases σ <;> simp only [Bool.false_eq_true, if_false, if_true, mul_sub, sum_sub_distrib]
    · exact congrArg₂ (· - ·) (sum_coeff_chebyshev_mul_claspTrace hA L n k)
        (sum_coeff_chebyshev_mul_claspTrace hA L n (k + 2))
    · exact congrArg₂ (· - ·)
        ((sum_coeff_chebyshev_mul_claspTrace_dual hA L n (-k)).trans
          (claspTrace_irreducible_neg _ L _ k))
        ((sum_coeff_chebyshev_mul_claspTrace_dual hA L n (-(k + 2))).trans
          (claspTrace_irreducible_neg _ L _ (k + 2)))
  have hdeg : ∀ j ∈ (Polynomial.Chebyshev.S ℤ (n : ℤ)).support, j ≤ n := fun j hj =>
    (Polynomial.le_natDegree_of_mem_supp j hj).trans_eq (chebyshevS_monic_and_natDegree ℤ n).2
  rw [LinkDiagram.coloredBracket_eq_sum_cable hD', Polynomial.sum_def, map_sum,
    sum_congr rfl fun j hj => by
      rw [map_mul, hexp j (hdeg j hj), mul_sum, show φ (LaurentPolynomial.C
        ((Polynomial.Chebyshev.S ℤ (n : ℤ)).coeff j)) =
          ((Polynomial.Chebyshev.S ℤ (n : ℤ)).coeff j : F) from
        RingHom.congr_fun (RingHom.ext_int (φ.comp LaurentPolynomial.C) (Int.castRingHom F)) _],
    Finset.sum_comm]
  simp only [← mul_assoc, ← sum_mul, hcheb]
  rw [sum_range_two_mul _ (fun k hk => ?_) n]
  · push_cast
    rfl
  · have h1 : Odd (k : ℤ) := by exact_mod_cast hk
    rw [claspTrace_of_odd B L _ h1, claspTrace_of_odd B L _ (by simpa [parity_simps] using h1),
      sub_zero, zero_mul]

/-- The coloured Jones polynomials of a double are combinations of those of the odd colours of the
companion, with the clasp traces of the irreducible modules as coefficients. -/
theorem coloredJones_eq_sum (hφ : Function.Injective φ) (ha : φ (T 1) = A)
    {D D' : LinkDiagram} (hD : D.IsKnotDiagram) (hD' : D'.IsKnotDiagram) (K : CutDiagram)
    (ψ : Fin K.numCrossings ≃ Fin D.numCrossings)
    (hψ : ∀ x, D.edge (Prod.map ψ id x) = Prod.map ψ id (K.closeEdge x)) (σ : Bool)
    (hcable : ∀ j : ℕ, φ (D'.cable fun _ => j).kauffmanBracket =
      K.eval (A : F) ((A⁻¹ : Fˣ) : F) (modelLoop A) (j + 0 + j)
        (claspTangle (A : F) ((A⁻¹ : Fˣ) : F) (modelLoop A) σ j))
    (hw : D.writhe = 0) (hw' : D'.writhe = if σ then -2 else 2) {N : ℕ} (hN : N ≠ 0)
    (g : ℕ → ℤ[T;T⁻¹])
    (hg : ∀ c < N, claspTrace (if σ then A⁻¹ else A) N (irreducible (if σ then A⁻¹ else A) N)
        (2 * c) - claspTrace (if σ then A⁻¹ else A) N (irreducible (if σ then A⁻¹ else A) N)
        (2 * c + 2) =
      (-1) ^ (N - 1) * φ (T ((if σ then -2 else 2) * ((N : ℤ) ^ 2 - 1)) * g c)) :
    D'.coloredJones N = ∑ c ∈ range N, g c * D.coloredJones ((2 * c + 1 : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  apply hφ
  have h := coloredBracket_eq_sum A hφ ha hD hD' K ψ hψ σ hcable (Nat.lt_succ_self n)
  have heven : Even ((((n + 1 : ℕ) : ℤ) - 1) * D'.writhe) := by
    rw [hw']; split_ifs <;> exact Even.mul_left (by decide) _
  rw [LinkDiagram.coloredJones, map_mul, map_mul, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by
    push_cast; ring, h, mul_sum, map_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [hg c (mem_range.1 hc), LinkDiagram.coloredJones, hw, map_mul, map_mul,
    show (((2 * c + 1 : ℕ) : ℤ) - 1) * (1 + 0) = 2 * (c : ℤ) by push_cast; ring,
    show ((2 * c + 1 : ℕ) : ℤ) - 1 = ((2 * c : ℕ) : ℤ) by push_cast; ring,
    Int.negOnePow_two_mul, Units.val_one, map_one, one_mul, mul_zero, neg_zero, T_zero, one_mul,
    show ((n : ℤ) * (1 + D'.writhe)).negOnePow = (n : ℤ).negOnePow by
      rw [Int.negOnePow_eq_iff, mul_add, mul_one, add_sub_cancel_left]
      simpa using heven]
  have hsign : φ (LaurentPolynomial.C ((n : ℤ).negOnePow : ℤ)) * (-1) ^ n = 1 := by
    rw [Int.coe_negOnePow_natCast, map_pow, map_pow, map_neg, map_one, map_neg, map_one,
      ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hT : φ (T (-((((n + 1 : ℕ) : ℤ) ^ 2 - 1) * D'.writhe))) *
      φ (T ((if σ then -2 else 2) * (((n + 1 : ℕ) : ℤ) ^ 2 - 1))) = 1 := by
    rw [← map_mul, ← T_add, hw', mul_comm (((n + 1 : ℕ) : ℤ) ^ 2 - 1), neg_add_cancel, T_zero,
      map_one]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hsign hT ⊢
  linear_combination (φ (g c) * φ (D.coloredBracket fun _ => ((2 * c : ℕ) : ℤ))) *
    (φ (LaurentPolynomial.C ((n : ℤ).negOnePow : ℤ)) * (-1) ^ n * hT + hsign)

end Canon.WhiteheadDouble
