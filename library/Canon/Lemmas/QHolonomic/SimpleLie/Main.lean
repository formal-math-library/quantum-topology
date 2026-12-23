/-
The quantum invariants of a knot, as a function of the highest weight, for a simple Lie algebra:
existence, integrality, `q`-holonomicity and determination by finitely many values.
-/
import Canon.Lemmas.QHolonomic.Orthant.OrthantDetermination
import Canon.Lemmas.QHolonomic.SimpleLie.Assembly
import Canon.Lemmas.QHolonomic.SimpleLie.Endgame
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The quantum invariants of a knot as a function of the highest weight

Let `C` be the Cartan datum of a simple Lie algebra and `L` a framed knot in the 3-sphere.  This
file joins the two halves of the proof that the quantum invariants of `L`, as a function of the
coordinates of the highest weight in the fundamental weights, form a `q`-holonomic function:
the growth of the framed state sums on one braid word
(`QuantumGroup.exists_hasGrowth_wordTrace`) and the passage from the state sums on a braid word
to the quantum invariants (`QuantumInvariant.exists_word_forall_isLinkValue_eq_wordTrace`,
`QHolonomic.coloredJones_simpleLie_of_hasGrowth`).

## Main results

* `QHolonomic.exists_hasGrowth_forall_isLinkValue`: there is a function on the weight lattice,
  zero at the weights with a negative coordinate, whose spaces of shifts grow at most like
  `(m + 1) ^ r`, with `r` the rank, and whose value at every weight with non-negative
  coordinates is the quantum invariant of the knot coloured by that weight.
* `QHolonomic.coloredJones_simpleLie`: the knot has a function `J` of quantum invariants, and
  for every such function every `J n` is a Laurent polynomial in `X` with integer coefficients,
  `J` is `q`-holonomic, and `J` is determined by finitely many of its values among the functions
  whose recursion ideal contains the recursion ideal of `J`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold

noncomputable section

namespace QHolonomic

open QuantumInvariant QuantumGroup LaurentPolynomial

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The quantum invariants of a knot lie on a function with the growth of a `q`-holonomic
function.** Let `C` be the Cartan datum of a simple Lie algebra and `L` a framed knot in the
3-sphere.  There is a function `F` on the weight lattice with values in `ℚ(X)`, zero at every
weight with a negative coordinate, whose spaces of shifts, measured with `X`, grow at most like
`(m + 1) ^ r`, with `r` the rank, and whose value at every weight `n` with non-negative
coordinates is every value of the quantum invariant of `L` coloured by `n`. -/
theorem exists_hasGrowth_forall_isLinkValue (hC : C.IsSimple)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ F : (I → ℤ) → RatFunc ℚ,
      HasGrowth (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (Fintype.card I) F ∧
      (∀ x : I → ℤ, ¬ (∀ i, 0 ≤ x i) → F x = 0) ∧
      ∀ (n : I → ℕ) (x : RatFunc ℚ),
        IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L (fun _ i => (n i : ℤ)) x →
          x = F fun i => (n i : ℤ) := by
  classical
  have hX : ¬ IsOfFinOrder (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [← zpow_natCast] at h1
    exact hn.ne' (by exact_mod_cast ratFuncX_zpow_eq_one n h1)
  obtain ⟨m, u, hm, hcyc, hu⟩ := exists_word_forall_isLinkValue_eq_wordTrace C
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) L
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨w₀, hw₀⟩ := (CartanDatum.exists_isLongestWord_iff C).2 hC.1
  obtain ⟨F, hF, hF0, hFval⟩ := exists_hasGrowth_wordTrace hC.1 hX hw₀ u hcyc
  refine ⟨F, hF, hF0, fun n x hx => ?_⟩
  -- an irreducible module of highest weight `n`: a block of the module of the value `x`
  obtain ⟨hs, -, -, -, -, N, ρ₁, col, hρ₁, hcol, w₁, hw₁, -⟩ := id hx
  obtain ⟨ρ', -, hρ', -⟩ := exists_blockRep C _ ρ₁ (pow_index_pow_ne_one C _ hC.1 hs) col hρ₁
    fun i => (n i : ℤ)
  have : Nonempty {a : Fin N // col a = fun i => (n i : ℤ)} := by
    obtain ⟨a, ha⟩ := hcol 0
    exact ⟨⟨a, ha⟩⟩
  rw [hu _ x hx ρ' hρ' w₀ hw₀]
  exact hFval _ (fun i => Int.natCast_nonneg (n i)) ρ' hρ'

/-- **The quantum invariants of a knot as a function of the highest weight.** Let `C` be the
Cartan datum of a simple Lie algebra with determinant `D` of the Cartan matrix and `L` a framed
knot in the 3-sphere, and let `ℤ[q, q⁻¹]` act on `ℚ(X)` through `q ↦ X ^ (2 D)`.  Then `L` has a
function `J` of quantum invariants, and for every such function: every `J n` is a Laurent
polynomial in `X` with integer coefficients; `J` is `q`-holonomic; and there is a finite set of
colours such that `J` is the only function `g` that equals `J` on this set and whose recursion
ideal contains the recursion ideal of `J`. -/
theorem coloredJones_simpleLie (hC : C.IsSimple)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    letI : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
      (eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (2 * C.index))).toAlgebra
    (∃ J : (I → ℕ) → RatFunc ℚ, ∀ n : I → ℕ,
      IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L (fun _ i => (n i : ℤ)) (J n)) ∧
    ∀ J : (I → ℕ) → RatFunc ℚ,
      (∀ n : I → ℕ, IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L
        (fun _ i => (n i : ℤ)) (J n)) →
      (∀ n, ∃ p : ℤ[T;T⁻¹],
        J n = eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p) ∧
      IsQHolonomic (T 1 : ℤ[T;T⁻¹]) J ∧
      ∃ S : Finset (I → ℕ), ∀ g : (I → ℕ) → RatFunc ℚ,
        recursionIdeal (T 1 : ℤ[T;T⁻¹]) J ≤ recursionIdeal (T 1 : ℤ[T;T⁻¹]) g →
          (∀ n ∈ S, g n = J n) → g = J := by
  obtain ⟨F, hF, hF0, hval⟩ := exists_hasGrowth_forall_isLinkValue C hC L
  obtain ⟨hex, hall⟩ := coloredJones_simpleLie_of_hasGrowth C hC L hF hval
  refine ⟨hex, fun J hJ => ?_⟩
  obtain ⟨hint, hhol⟩ := hall J hJ
  refine ⟨hint, hhol, ?_⟩
  have hJF : J = fun n : I → ℕ => F fun i => (n i : ℤ) := funext fun n => hval n _ (hJ n)
  have hz : zeroExtend J = F := by
    rw [hJF]
    exact zeroExtend_natCast_of_forall hF0
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (2 * C.index))).toAlgebra
  have hT : algebraMap ℤ[T;T⁻¹] (RatFunc ℚ) (T 1) = RatFunc.X ^ (2 * C.index) := by
    change eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (2 * C.index)) (T 1) = _
    rw [eval₂_T, zpow_one, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  exact Orthant.exists_finset_forall_eq_ratFunc_of_recursionIdeal
    (mul_pos two_pos (C.index_pos hC.1)) hT J (by rw [hz]; exact hF)

end QHolonomic

end
