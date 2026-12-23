import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.ColourCoefficient
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspIrreducible
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.DoubleBracket

/-!
# The coloured Jones polynomials of a Whitehead double

The scalars of the clasp on irreducible modules are the colour coefficients of a Whitehead double,
so the coloured Jones polynomial of a double in colour `N` is the combination of those of the
companion in the colours `2 * c + 1`, `c < N`, with these coefficients, inverted for the negative
clasp.

## Main results

* `Canon.WhiteheadDouble.map_colourCoeff`
* `Canon.WhiteheadDouble.coloredJones_eq_sum_colourCoeff`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon.WhiteheadDouble

open QHolonomicity QHolonomicity.WeightModule

variable {F : Type*} [Field F]

theorem qBraceProd_self {R : Type*} [CommRing R] (v : Rˣ) :
    ∀ m : ℕ, qBraceProd v m m = ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ m * qFactorial v m
  | 0 => by simp [qFactorial_zero]
  | m + 1 => by
    rw [qBraceProd_succ', show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring, qBraceProd_self v m,
      qBrace_natCast, qFactorial_succ]
    ring

theorem map_T_eq_zpow {ψ : ℤ[T;T⁻¹] →+* F} {B : Fˣ} (hB : ψ (T 1) = B) (z : ℤ) :
    ψ (T z) = ((B ^ z : Fˣ) : F) := by
  have hu : Units.map (ψ : ℤ[T;T⁻¹] →* F) (isUnit_T (R := ℤ) 1).unit = B :=
    Units.ext (by simpa using hB)
  have hT : ∀ z : ℤ, ((((isUnit_T (R := ℤ) 1).unit ^ z : ℤ[T;T⁻¹]ˣ)) : ℤ[T;T⁻¹]) = T z := by
    intro z
    induction z with
    | zero => simp
    | succ n ih => rw [_root_.zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
    | pred n ih =>
      rw [_root_.zpow_sub_one, Units.val_mul, ih, show (((isUnit_T (R := ℤ) 1).unit⁻¹ :
        ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) from Units.inv_eq_of_mul_eq_one_right (by
          rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]), ← T_add, sub_eq_add_neg]
  rw [← hT, ← hu, ← map_zpow]
  rfl

/-- The colour coefficients are the scalars of the clasp on irreducible modules. -/
theorem map_colourCoeff {ψ : ℤ[T;T⁻¹] →+* F} {B : Fˣ} (hB : ψ (T 1) = B)
    (hB' : ∀ k : ℤ, B ^ k = 1 → k = 0) (N c : ℕ) : ψ (colourCoeff N c) = claspCoeff B N c := by
  have hv : Units.map (ψ : ℤ[T;T⁻¹] →* F) squareUnit = quantumUnit B := Units.ext (by
    simp [val_squareUnit, map_T_eq_zpow hB])
  have hne := fun m => qFactorial_quantumUnit_ne_zero hB' m
  rw [colourCoeff, claspCoeff, map_mul, map_sum, map_T_eq_zpow hB]
  rw [mul_assoc (((B ^ _ : Fˣ)) : F)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have h1 := qBinom_mul_qFactorial (quantumUnit B) i c
  have h2 := qBinom_mul_qFactorial (quantumUnit B) c (N - 1 - c - i)
  rw [show c + (N - 1 - c - i) = N - 1 - i by omega] at h2
  rw [show i + c = c + i by omega] at h1
  rw [map_mul, map_mul, map_T_eq_zpow hB, map_qBinom, map_qBraceProd, hv,
    qBraceProd_eq_qBinom_mul, qBraceProd_self,
    show (quantumUnit B : F) - ((quantumUnit B)⁻¹ : Fˣ) = (B : F) ^ 2 - ((B⁻¹ : Fˣ) : F) ^ 2 by
      rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val],
    show -(4 * (N : ℤ) * i) = -4 * (N : ℤ) * i by ring, ← h1, ← h2]
  field_simp [hne c, hne i, hne (N - 1 - c - i)]

/-- If the cables of a diagram are those of a cut diagram of writhe zero with the cabled clasp in
the box, its coloured Jones polynomials are the combinations of those of the companion with the
colour coefficients. -/
theorem coloredJones_eq_sum_colourCoeff (φ : ℤ[T;T⁻¹] →+* F) (hφ : Function.Injective φ)
    (A : Fˣ) (ha : φ (T 1) = A) {D D' : LinkDiagram} (hD : D.IsKnotDiagram)
    (hD' : D'.IsKnotDiagram) (K : CutDiagram) (ψ : Fin K.numCrossings ≃ Fin D.numCrossings)
    (hψ : ∀ x, D.edge (Prod.map ψ id x) = Prod.map ψ id (K.closeEdge x)) (σ : Bool)
    (hcable : ∀ j : ℕ, φ (D'.cable fun _ => j).kauffmanBracket =
      K.eval (A : F) ((A⁻¹ : Fˣ) : F) (modelLoop A) (j + 0 + j)
        (claspTangle (A : F) ((A⁻¹ : Fˣ) : F) (modelLoop A) σ j))
    (hw : D.writhe = 0) (hw' : D'.writhe = if σ then -2 else 2) {N : ℕ} (hN : N ≠ 0) :
    D'.coloredJones N = ∑ c ∈ range N,
      (if σ then invert (colourCoeff N c) else colourCoeff N c) *
        D.coloredJones ((2 * c + 1 : ℕ) : ℤ) := by
  have hA : ∀ k : ℤ, A ^ k = 1 → k = 0 := fun k hk => by
    have h := congrArg Units.val hk
    rw [← map_T_eq_zpow ha, Units.val_one, ← map_one φ] at h
    have := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff k) (hφ h)
    simp only [← T_zero (R := ℤ), T_apply] at this
    by_contra hne
    rw [if_pos trivial, if_neg (Ne.symm hne)] at this
    exact one_ne_zero this
  refine coloredJones_eq_sum A hφ ha hD hD' K ψ hψ σ hcable hw hw' hN _ fun c hc => ?_
  rw [map_mul, map_T_eq_zpow ha, ← mul_assoc]
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    rw [claspTrace_irreducible_sub hA le_rfl hc, map_colourCoeff ha hA]
  · simp only [if_true]
    have hA' : ∀ k : ℤ, A⁻¹ ^ k = 1 → k = 0 := fun k hk =>
      neg_eq_zero.1 (hA (-k) (by rwa [_root_.inv_zpow'] at hk))
    rw [claspTrace_irreducible_sub hA' le_rfl hc,
      ← map_colourCoeff (ψ := φ.comp invert.toRingEquiv.toRingHom) (B := A⁻¹) ?_ hA',
      _root_.inv_zpow', show -(2 * ((N : ℤ) ^ 2 - 1)) = -2 * ((N : ℤ) ^ 2 - 1) by ring]
    · rfl
    · simp [map_T_eq_zpow ha]

end Canon.WhiteheadDouble
