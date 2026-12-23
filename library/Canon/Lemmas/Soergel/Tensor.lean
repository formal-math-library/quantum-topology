import Mathlib.RingTheory.TensorProduct.Basic
import Canon.Soergel.Tensor

/-!
# Elements and graded pieces of a tensor product of complexes of graded bimodules

Membership of the classes of pure tensors in the graded pieces of
`Soergel.BimoduleComplex.tensor`, a criterion for a graded piece to vanish, and a criterion for
the class of a pure tensor to be nonzero.
-/

open TensorProduct

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The class of a pure tensor of homogeneous elements is homogeneous of the sum of their
bidegrees. -/
theorem mkQ_tmul_mem_piece (M N : BimoduleComplex k n) {p q p' q' : ℤ} {m : M.carrier}
    {m' : N.carrier} (hm : m ∈ M.piece p q) (hm' : m' ∈ N.piece p' q') :
    (tensorKer M N).mkQ (m ⊗ₜ[k] m') ∈ (M.tensor N).piece (p + p') (q + q') := by
  change _ ∈ tensorPiece M N (p + p') (q + q')
  refine Submodule.subset_span ⟨p, q, m, m', hm, ?_, rfl⟩
  rwa [add_sub_cancel_left, add_sub_cancel_left]

/-- A graded piece of a tensor product vanishes as soon as, in every pure tensor of homogeneous
elements of that bidegree, one of the two factors vanishes. -/
theorem tensor_piece_eq_bot (M N : BimoduleComplex k n) (a b : ℤ)
    (h : ∀ (p q : ℤ) (m : M.carrier) (m' : N.carrier), m ∈ M.piece p q →
      m' ∈ N.piece (a - p) (b - q) → m = 0 ∨ m' = 0) :
    (M.tensor N).piece a b = ⊥ := by
  change tensorPiece M N a b = ⊥
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨p, q, m, m', hm, hm', rfl⟩
  rcases h p q m m' hm hm' with rfl | rfl
  · rw [zero_tmul, map_zero]
  · rw [tmul_zero, map_zero]

/-- The class of a pure tensor `m ⊗ m'` in a tensor product over the polynomial ring is nonzero
as soon as two linear forms, one vanishing on the right multiples of the variables in the first
factor and one vanishing on the left multiples in the second, do not vanish at `m` and `m'`. -/
theorem mkQ_tmul_ne_zero (M N : BimoduleComplex k n) (c : M.carrier →ₗ[k] k)
    (c' : N.carrier →ₗ[k] k) (hc : ∀ i m, c (M.xr i m) = 0) (hc' : ∀ i m', c' (N.xl i m') = 0)
    (m : M.carrier) (m' : N.carrier) (h : c m * c' m' ≠ 0) :
    (tensorKer M N).mkQ (m ⊗ₜ[k] m') ≠ 0 := by
  intro h0
  have hker : tensorKer M N ≤ LinearMap.ker (LinearMap.mul' k k ∘ₗ TensorProduct.map c c') := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, x, y, rfl⟩
    simp [hc, hc']
  have hmem : m ⊗ₜ[k] m' ∈ tensorKer M N := by
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  have := hker hmem
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply] at this
  exact h this

/-- If the first factor vanishes in homological degrees above `hi` and the second in homological
degrees above `c`, the tensor product vanishes in homological degrees above `c + hi`. -/
theorem tensor_piece_eq_bot_of_lt (L X : BimoduleComplex k n) (hi c : ℤ)
    (hL : ∀ p q, hi < q → L.piece p q = ⊥) (hX : ∀ a b, c < b → X.piece a b = ⊥) (a b : ℤ)
    (hb : c + hi < b) : (L.tensor X).piece a b = ⊥ := by
  refine tensor_piece_eq_bot L X a b fun p q m m' hm hm' => ?_
  by_cases hq : hi < q
  · left
    rw [hL p q hq] at hm
    exact hm
  · right
    rw [hX (a - p) (b - q) (by omega)] at hm'
    exact hm'

/-- If the first factor vanishes in homological degrees below `lo` and the second in homological
degrees below `c`, the tensor product vanishes in homological degrees below `c + lo`. -/
theorem tensor_piece_eq_bot_of_gt (L X : BimoduleComplex k n) (lo c : ℤ)
    (hL : ∀ p q, q < lo → L.piece p q = ⊥) (hX : ∀ a b, b < c → X.piece a b = ⊥) (a b : ℤ)
    (hb : b < c + lo) : (L.tensor X).piece a b = ⊥ := by
  refine tensor_piece_eq_bot L X a b fun p q m m' hm hm' => ?_
  by_cases hq : q < lo
  · left
    rw [hL p q hq] at hm
    exact hm
  · right
    rw [hX (a - p) (b - q) (by omega)] at hm'
    exact hm'

end BimoduleComplex

end Soergel
