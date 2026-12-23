/-
The change of coefficients of the skein algebra of a marked surface is a homomorphism of rings,
and it keeps the quantum bracelets.
-/
import Canon.Lemmas.Skein.MullerBaseChangeMap
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Skein.Muller.QuantumBracelet

/-!
# The change of coefficients of the skein algebra of a marked surface and quantum bracelets

Let `f : R → R'` be a homomorphism of commutative rings that sends the unit `q` to the unit
`q'`.  The change of coefficients `Skein.MullerSkein.baseChange` of the skein module of a marked
surface keeps the classes of tangles.  The product of the skein algebra is the stacking of
tangles, so the change of coefficients is multiplicative.  It therefore sends a product of
bracelet factors of a weighted collection of curves to the product of the same factors, for the
same bands and with the same exponent, and the quantum bracelet of an integer lamination to its
quantum bracelet.

For `R = R'` and `q = q'` this gives a tool to show that an element is no quantum bracelet: a
quantum bracelet of a lamination is the only one, so every automorphism of the ground ring that
fixes `q` fixes all the quantum bracelets.

## Main statements

* `Skein.MullerSkein.baseChange_mul`, `Skein.MullerSkein.baseChange_one`: the change of
  coefficients is a homomorphism of rings.
* `Skein.MullerSkein.baseChange_aeval`: it commutes with the evaluation of polynomials.
* `Skein.MullerSkein.IsQuantumBracelet.baseChange`: it sends the quantum bracelet of a
  lamination to the quantum bracelet of the lamination.
* `Skein.MullerSkein.IsQuantumBracelet.baseChange_eq`: an endomorphism of the ground ring that
  fixes `q` fixes every quantum bracelet.
* `Skein.MullerSkein.IsBraceletClass.baseChange`: the change of coefficients along a
  homomorphism that sends the square root `v` of the parameter to `v'` sends the class of Muller
  of the bracelet of a lamination to the class of Muller of the bracelet of the lamination.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
  {q : Rˣ} {q' : R'ˣ} (f : R →+* R') (hq : f (q : R) = (q' : R'))

/-- The change of coefficients sends the unit to the unit. -/
theorem baseChange_one : baseChange o P f hq (1 : MullerSkein o P R q) = 1 := by
  rw [one_def, baseChange_mk, ← one_def]

/-- The change of coefficients is multiplicative. -/
theorem baseChange_mul (x y : MullerSkein o P R q) :
    baseChange o P f hq (x * y) = baseChange o P f hq x * baseChange o P f hq y := by
  induction x using induction_on with
  | hmk K =>
    induction y using induction_on with
    | hmk K' => rw [mk_mul_mk, baseChange_mk, baseChange_mk, baseChange_mk, mk_mul_mk]
    | hzero => rw [mul_zero, map_zero, mul_zero]
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul r y hy => rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, mul_smul_comm, hy]
  | hzero => rw [zero_mul, map_zero, zero_mul]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul r x hx => rw [smul_mul_assoc, map_smulₛₗ, map_smulₛₗ, smul_mul_assoc, hx]

/-- The change of coefficients commutes with powers. -/
theorem baseChange_pow (x : MullerSkein o P R q) (n : ℕ) :
    baseChange o P f hq (x ^ n) = baseChange o P f hq x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, baseChange_one]
  | succ n ih => rw [pow_succ, pow_succ, baseChange_mul, ih]

/-- The change of coefficients commutes with products of lists. -/
theorem baseChange_list_prod (l : List (MullerSkein o P R q)) :
    baseChange o P f hq l.prod = (l.map (baseChange o P f hq)).prod := by
  induction l with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil, baseChange_one]
  | cons y l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, baseChange_mul, ih]

/-- The change of coefficients commutes with the evaluation of polynomials: the coefficients of
the polynomial are changed along `f`. -/
theorem baseChange_aeval (x : MullerSkein o P R q) (p : Polynomial R) :
    baseChange o P f hq (Polynomial.aeval x p) =
      Polynomial.aeval (baseChange o P f hq x) (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, map_add, Polynomial.map_add, map_add, hp, hp']
  | monomial n r =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mul_assoc, one_mul, map_smulₛₗ, baseChange_pow]

include hq in
/-- A ring homomorphism that sends the unit `q` to the unit `q'` sends every integer power of
`q` to the same power of `q'`. -/
theorem map_val_zpow (m : ℤ) : f ((q ^ m : Rˣ) : R) = ((q' ^ m : R'ˣ) : R') := by
  have h : Units.map (f : R →* R') q = q' := Units.ext hq
  rw [← h, ← map_zpow]
  rfl

/-- The change of coefficients of an ordered product of bracelet factors is the product of the
same factors, for the same bands, over the other ring. -/
theorem baseChange_prod_ofFn (μ : Set S →₀ ℕ) {k : ℕ} (C : Fin k → Set S)
    (T : Fin k → MarkedTangle I P) :
    baseChange o P f hq (List.ofFn fun i => if C i ∩ P = ∅ then
        Polynomial.aeval (mk o P R q (T i)) (Polynomial.Chebyshev.C R (μ (C i)))
      else mk o P R q (T i) ^ μ (C i)).prod =
    (List.ofFn fun i => if C i ∩ P = ∅ then
        Polynomial.aeval (mk o P R' q' (T i)) (Polynomial.Chebyshev.C R' (μ (C i)))
      else mk o P R' q' (T i) ^ μ (C i)).prod := by
  classical
  rw [baseChange_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply]
  split_ifs
  · rw [baseChange_aeval, baseChange_mk, Polynomial.Chebyshev.map_C]
  · rw [baseChange_pow, baseChange_mk]

/-- **The change of coefficients sends the quantum bracelet to the quantum bracelet.**  The image
of the quantum bracelet of a lamination `μ` over `R` at `q`, under the change of coefficients
along a ring homomorphism that sends `q` to `q'`, is the quantum bracelet of `μ` at `q'`: every
product at `q'` is the image of the product of the same bands at `q`, the exponent of a product
does not depend on the ring, and `q ^ m` goes to `q' ^ m`. -/
theorem IsQuantumBracelet.baseChange {μ : Set S →₀ ℕ} {x : MullerSkein o P R q}
    (hx : IsQuantumBracelet o P R q μ x) :
    IsQuantumBracelet o P R' q' μ (Skein.MullerSkein.baseChange o P f hq x) := by
  obtain ⟨hPb, hμ, ⟨n, y, k, C, γ, η, r, T, hl, hT, hn, rfl⟩, h⟩ := hx
  refine ⟨hPb, hμ, ⟨n, _, k, C, γ, η, r, T, hl, hT, hn, rfl⟩, ?_⟩
  rintro n' m' y' ⟨k', C', γ', η', r', T', hl', hT', hn', rfl⟩ hnm'
  rw [h n' m' _ ⟨k', C', γ', η', r', T', hl', hT', hn', rfl⟩ hnm', map_smulₛₗ,
    map_val_zpow f hq, baseChange_prod_ofFn]

/-- **An endomorphism of the ground ring that fixes `q` fixes every quantum bracelet**: the image
of a quantum bracelet of a lamination is a quantum bracelet of the same lamination, and a
lamination has at most one. -/
theorem IsQuantumBracelet.baseChange_eq (g : R →+* R) (hg : g (q : R) = (q : R))
    {μ : Set S →₀ ℕ} {x : MullerSkein o P R q} (hx : IsQuantumBracelet o P R q μ x) :
    Skein.MullerSkein.baseChange o P g hg x = x := by
  have hx' := hx.baseChange o P g hg
  obtain ⟨-, -, ⟨n, y, hy⟩, h⟩ := hx
  exact (hx'.2.2.2 n (n / 2) y hy (by omega)).trans (h n (n / 2) y hy (by omega)).symm

/-- A ring homomorphism that sends the unit `v` to the unit `v'` sends the square of `v` to the
square of `v'`. -/
theorem map_val_sq {v : Rˣ} {v' : R'ˣ} (hv : f (v : R) = (v' : R')) :
    f ((v ^ 2 : Rˣ) : R) = ((v' ^ 2 : R'ˣ) : R') := by
  rw [Units.val_pow_eq_pow_val, map_pow, hv, Units.val_pow_eq_pow_val]

/-- **The change of coefficients sends the class of Muller to the class of Muller.**  Let the
ring homomorphism `f` send the square root `v` of the parameter to the square root `v'`.  The
image of the class of Muller of the bracelet of a lamination `μ`, over `R` at `v`, under the
change of coefficients along `f` is the class of Muller of the bracelet of `μ` over `R'` at
`v'`: every product at `v'` is the image of the product of the same bands at `v`, with the same
exponent `n`, and `v ^ n` goes to `v' ^ n`. -/
theorem IsBraceletClass.baseChange {v : Rˣ} {v' : R'ˣ} (hv : f (v : R) = (v' : R'))
    {μ : Set S →₀ ℕ} {x : MullerSkein o P R (v ^ 2)} (hx : IsBraceletClass o P R v μ x) :
    IsBraceletClass o P R' v' μ (Skein.MullerSkein.baseChange o P f (map_val_sq f hv) x) := by
  obtain ⟨hPb, hμ, ⟨n, y, k, C, γ, η, r, T, hl, hT, hn, rfl⟩, h⟩ := hx
  refine ⟨hPb, hμ, ⟨n, _, k, C, γ, η, r, T, hl, hT, hn, rfl⟩, ?_⟩
  rintro n' y' ⟨k', C', γ', η', r', T', hl', hT', hn', rfl⟩
  rw [h n' _ ⟨k', C', γ', η', r', T', hl', hT', hn', rfl⟩, map_smulₛₗ, map_val_zpow f hv,
    baseChange_prod_ofFn]

end Skein.MullerSkein
