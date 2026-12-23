import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Algebra.Operations

/-!
# Two charts of the projective line

A module `N` of coefficients inside a commutative algebra `K` and a linear transition map `φ` of
Laurent polynomials over `K` describe a sheaf on the projective line: a section of the twist by `-1`
is a Laurent polynomial in `laurentAbove N 1` on the first chart whose image is in
`laurentBelow N D` on the second. We set up the bounds on exponents and the condition that the
two charts cover.

## Main definitions

* `Canon.laurentCoeffs N`, `laurentAbove N a₀`, `laurentBelow N D`: coefficients in `N`, bounded
  exponents.
* `Canon.Covers φ N D`: the charts of exponents `≥ 1` and `≤ D` cover.

## Main statements

* `Canon.Covers.exists_section`: covering extends every value at `0` to a section.
-/

noncomputable section

open LaurentPolynomial Submodule
open scoped Pointwise

namespace Canon

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {V W M N : Submodule R K}
  {φ φ₁ φ₂ : K[T;T⁻¹] →ₗ[R] K[T;T⁻¹]} {D : ℤ}

/-- The Laurent polynomials with coefficients in `N`. -/
def laurentCoeffs (N : Submodule R K) : Submodule R K[T;T⁻¹] :=
  span R {x | ∃ n ∈ N, ∃ a, x = C n * T a}

/-- The Laurent polynomials with coefficients in `N` and exponents at least `a₀`. -/
def laurentAbove (N : Submodule R K) (a₀ : ℤ) : Submodule R K[T;T⁻¹] :=
  span R {x | ∃ n ∈ N, ∃ a, a₀ ≤ a ∧ x = C n * T a}

/-- The Laurent polynomials with coefficients in `N` and exponents at most `D`. -/
def laurentBelow (N : Submodule R K) (D : ℤ) : Submodule R K[T;T⁻¹] :=
  span R {x | ∃ n ∈ N, ∃ a, a ≤ D ∧ x = C n * T a}

/-- The two charts cover: every Laurent polynomial over `N` is the image of one with exponents at
least `1` plus one with exponents at most `D`. -/
def Covers (φ : K[T;T⁻¹] →ₗ[R] K[T;T⁻¹]) (N : Submodule R K) (D : ℤ) : Prop :=
  laurentCoeffs N ≤ (laurentAbove N 1).map φ ⊔ laurentBelow N D

lemma C_mul_T_mem_laurentCoeffs {n : K} (hn : n ∈ N) (a : ℤ) : C n * T a ∈ laurentCoeffs N :=
  subset_span ⟨n, hn, a, rfl⟩

lemma C_mul_T_mem_laurentAbove {n : K} (hn : n ∈ N) {a a₀ : ℤ} (ha : a₀ ≤ a) :
    C n * T a ∈ laurentAbove N a₀ :=
  subset_span ⟨n, hn, a, ha, rfl⟩

lemma C_mul_T_mem_laurentBelow {n : K} (hn : n ∈ N) {a D : ℤ} (ha : a ≤ D) :
    C n * T a ∈ laurentBelow N D :=
  subset_span ⟨n, hn, a, ha, rfl⟩

lemma laurentAbove_le_laurentCoeffs (N : Submodule R K) (a₀ : ℤ) :
    laurentAbove N a₀ ≤ laurentCoeffs N :=
  span_mono fun _ ⟨n, hn, a, _, h⟩ => ⟨n, hn, a, h⟩

lemma laurentBelow_le_laurentCoeffs (N : Submodule R K) (D : ℤ) :
    laurentBelow N D ≤ laurentCoeffs N :=
  span_mono fun _ ⟨n, hn, a, _, h⟩ => ⟨n, hn, a, h⟩

lemma laurentBelow_mono {D' : ℤ} (hN : M ≤ N) (hD : D ≤ D') :
    laurentBelow M D ≤ laurentBelow N D' :=
  span_mono fun _ ⟨n, hn, a, ha, h⟩ => ⟨n, hN hn, a, ha.trans hD, h⟩

lemma laurentAbove_mono {a₀ b₀ : ℤ} (hN : M ≤ N) (h : b₀ ≤ a₀) :
    laurentAbove M a₀ ≤ laurentAbove N b₀ :=
  span_mono fun _ ⟨n, hn, a, ha, e⟩ => ⟨n, hN hn, a, h.trans ha, e⟩

/-- A `C`-linear image of a span. -/
lemma C_mem_of_mem_span {S : Set K} {P : Submodule R K[T;T⁻¹]} {b : ℤ}
    (h : ∀ n ∈ S, C n * T b ∈ P) {n : K} (hn : n ∈ span R S) : C n * T b ∈ P := by
  induction hn using span_induction with
  | mem n hn => exact h n hn
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [Algebra.smul_def, map_mul, mul_assoc, ← LaurentPolynomial.algebraMap_apply,
      ← Algebra.smul_def]
    exact smul_mem _ r hx

lemma laurentBelow_mul_le (a b : ℤ) :
    laurentBelow V a * laurentBelow W b ≤ laurentBelow (V * W) (a + b) := by
  rw [laurentBelow, laurentBelow, span_mul_span, span_le]
  rintro _ ⟨_, ⟨v, hv, i, hi, rfl⟩, _, ⟨w, hw, j, hj, rfl⟩, rfl⟩
  refine subset_span ⟨v * w, mul_mem_mul hv hw, i + j, add_le_add hi hj, ?_⟩
  simp only [map_mul, T_add]
  ring

lemma coeff_zero_of_mem_laurentAbove {P : K[T;T⁻¹]} (hP : P ∈ laurentAbove N 1) :
    P.coeff 0 = 0 := by
  induction hP using span_induction with
  | mem x hx =>
    obtain ⟨n, -, a, ha, rfl⟩ := hx
    rw [← single_eq_C_mul_T]
    exact Finsupp.single_eq_of_ne (by omega)
  | zero => rfl
  | add x y _ _ hx hy => rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
  | smul r x _ hx => rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx, smul_zero]

/-- A covering at `0` extends every value at the origin to a section. -/
theorem Covers.exists_section (h : Covers φ N 0) {n : K} (hn : n ∈ N)
    (hφn : φ (C n) ∈ laurentCoeffs N) :
    ∃ P ∈ laurentAbove N 0, P.coeff 0 = n ∧ φ P ∈ laurentBelow N 0 := by
  obtain ⟨_, ⟨p, hp, rfl⟩, q, hq, hpq⟩ := mem_sup.1 (h hφn)
  refine ⟨C n - p, sub_mem ?_ ?_, ?_, ?_⟩
  · simpa using C_mul_T_mem_laurentAbove hn (le_refl (0 : ℤ))
  · exact laurentAbove_mono le_rfl zero_le_one hp
  · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_zero_of_mem_laurentAbove hp]
    simp
  · rw [map_sub, ← hpq]
    simpa using hq

end Canon

end
