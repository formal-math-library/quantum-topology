import Canon.Other.Proofs.Lemmas.Category.BasedRing.CharacterBound
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Characters whose sum of squares is an integral multiple of the dimension

Let `φ` be a character of a fusion ring of integer dimension `D` with values in a field of
characteristic zero. If `∑ φ(b i) ^ 2` divided by `D` is a non-zero algebraic
integer, then each `φ(b i) ^ 2` is a rational number equal to the square of the Frobenius–Perron
dimension of `b i`, by Kronecker's theorem and the bound on complex characters.
-/

noncomputable section

namespace Canon

open Polynomial

variable {k : Type*} [Field k] [CharZero k]

/-- A non-zero algebraic integer all whose conjugates lie in the closed unit disc has all its
conjugates on the unit circle. -/
theorem norm_map_eq_one_of_forall_le_one {L : Type*} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] {x : L} (hx : x ≠ 0) (hxi : IsIntegral ℤ x)
    (hle : ∀ ψ : L →+* ℂ, ‖ψ x‖ ≤ 1) (ψ : L →+* ℂ) : ‖ψ x‖ = 1 := by
  let K := IntermediateField.adjoin ℚ ({x} : Set L)
  have : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField K := { }
  let y : K := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have hmin : minpoly ℚ y = minpoly ℚ x :=
    (minpoly.algebraMap_eq (algebraMap K L).injective y).symm
  have hy : ∀ φ : K →+* ℂ, ‖φ y‖ ≤ 1 := fun φ => by
    have hφ : φ y ∈ (minpoly ℚ y).rootSet ℂ :=
      (NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ y).le ⟨φ, rfl⟩
    rw [hmin, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ x] at hφ
    obtain ⟨θ, hθ⟩ := hφ
    exact hθ ▸ hle θ.toRingHom
  obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ
    (x := y) (fun h => hx (congrArg Subtype.val h))
    ((isIntegral_algebraMap_iff (algebraMap K L).injective).1 hxi) hy
  have hxn : x ^ n = 1 := congrArg Subtype.val hpow
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1
    (by rw [← norm_pow, ← map_pow, hxn, map_one, norm_one])

namespace BasedRing

open Module Finset

variable {ι A : Type*} [Ring A] [Fintype ι] {b : Basis ι ℤ A}

/-- If the sum of the squares of a character, divided by the integer dimension, is a non-zero
algebraic integer, its squares are rational and are the squares of the dimensions. -/
theorem exists_rat_sq_eq (h : IsFusionRing b) (φ : A →+* k) {N : ℕ} (hN : fpDimTotal b = N)
    (h0 : ∑ i, φ (b i) ^ 2 ≠ 0) (hdiv : _root_.IsIntegral ℤ ((∑ i, φ (b i) ^ 2) / (N : k)))
    (i : ι) : ∃ q : ℚ, φ (b i) ^ 2 = (q : k) ∧ fpDim b (b i) ^ 2 = (q : ℝ) := by
  classical
  obtain ⟨e, he⟩ := h.one_mem_basis
  have : Module.Finite ℤ A := Module.Finite.of_basis b
  let L := algebraicClosure ℚ k
  have hmem : ∀ x, φ x ∈ L := fun x => mem_algebraicClosure_iff.2
    (((IsIntegral.of_finite ℤ x).map φ.toIntAlgHom).tower_top).isAlgebraic
  have : Algebra.IsAlgebraic ℚ L := algebraicClosure.isAlgebraic ℚ k
  let φL : A →+* L := φ.codRestrict L hmem
  let x : L := (∑ j, φL (b j) ^ 2) / (N : L)
  have hxk : ((x : L) : k) = (∑ j, φ (b j) ^ 2) / (N : k) := by
    simp [x, φL]
  have hNpos : (0 : ℝ) < N := by
    rw [← hN]
    exact lt_of_lt_of_le (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨e⟩)) (card_le_fpDimTotal h)
  have hx0 : x ≠ 0 := fun h' => by
    rw [h', ZeroMemClass.coe_zero] at hxk
    exact div_ne_zero h0 (Nat.cast_ne_zero.2 (Nat.cast_pos.1 hNpos).ne') hxk.symm
  have hxi : _root_.IsIntegral ℤ x :=
    (isIntegral_algebraMap_iff (algebraMap L k).injective).1
        (by rwa [show algebraMap L k x = _ from hxk])
  have hsum : ∀ ψ : L →+* ℂ, ‖ψ x‖ ≤ 1 := fun ψ => by
    rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast, div_le_one hNpos, ← hN,
      fpDimTotal_eq_sum, map_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_fpDim h (ψ.comp φL) j) 2
  have key : ∀ ψ : L →+* ℂ, ψ (φL (b i) ^ 2) = ((fpDim b (b i) ^ 2 : ℝ) : ℂ) := fun ψ => by
    rw [map_pow, Complex.ofReal_pow]
    refine sq_eq_sq_of_norm_sum_sq (x := fun j => ψ (φL (b j))) (d := fun j => fpDim b (b j))
      (norm_le_fpDim h (ψ.comp φL)) ?_ (e := e) (by simp [he]) (by rw [he, fpDim_one h]) i
    have h1 := norm_map_eq_one_of_forall_le_one hx0 hxi hsum ψ
    rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast, div_eq_one_iff_eq hNpos.ne',
      ← hN, fpDimTotal_eq_sum, map_sum] at h1
    simpa only [map_pow] using h1
  set z := φL (b i) ^ 2
  have hrange : (minpoly ℚ z).rootSet ℂ = {((fpDim b (b i) ^ 2 : ℝ) : ℂ)} := by
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ z]
    have : Nonempty (L →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    exact Set.eq_singleton_iff_nonempty_unique_mem.2
      ⟨Set.range_nonempty _, fun _ ⟨θ, hθ⟩ => hθ ▸ key θ.toRingHom⟩
  have hzi : _root_.IsIntegral ℚ z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have hdeg : (minpoly ℚ z).natDegree = 1 := by
    rw [← card_rootSet_eq_natDegree (K := ℂ) (minpoly.irreducible hzi).separable
      (IsAlgClosed.splits _), Fintype.card_eq_nat_card, hrange, Nat.card_coe_set_eq,
      Set.ncard_singleton]
  obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.1 hdeg
  refine ⟨q, ?_, ?_⟩
  · have := congrArg (Subtype.val : L → k) hq
    simpa [z, φL] using this.symm
  · obtain ⟨θ⟩ : Nonempty (L →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    have := key θ.toRingHom
    rw [← hq] at this
    exact Complex.ofReal_injective (this.symm.trans (by simp))

end BasedRing

end Canon
