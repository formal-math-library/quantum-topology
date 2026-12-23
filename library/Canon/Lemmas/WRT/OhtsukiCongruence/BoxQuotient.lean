/-
Surgery sums with diagonal linking as quotients of normalised box sums.
-/
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.WRT.OhtsukiCongruence.BoxSum
import Canon.Lemmas.WRT.OhtsukiCongruence.PSUNormalisation

/-!
# Surgery values as quotients of box sums

Let a surgery sum and the sums of the unknots framed by the signs be, up to a constant for each
component, sums over boxes of residues in which the framing `g` of a component weights the `j`-th
coordinate by the quadratic `g T j (a² + a)`. Then the normalised value times the power of the
Legendre symbol is the quotient of the box sums over their Gauss sums.

## Main results

* `CyclotomicAdic.jacobiSym_pow_mul_div_eq_boxSum_div`
* `CyclotomicAdic.jacobiSym_pow_mul_div_eq_boxSum_div_of_sum`
* `CyclotomicAdic.sum_piFinset_curry`
* `Matrix.pow_posInertia_mul_pow_negInertia_diagonal`
-/

noncomputable section

open Finset OhtsukiGauss

/-- One factor for each positive and another for each negative entry of a diagonal matrix without
zero entries, as a product over the entries. -/
theorem Matrix.pow_posInertia_mul_pow_negInertia_diagonal {n K : Type*} [Fintype n]
    [DecidableEq n] [CommMonoid K] {d : n → ℤ} (hd : ∀ i, d i ≠ 0) (u v : K) :
    u ^ (Matrix.diagonal fun i => (d i : ℝ)).posInertia *
        v ^ (Matrix.diagonal fun i => (d i : ℝ)).negInertia =
      ∏ i, if 0 < d i then u else v := by
  rw [Matrix.posInertia_diagonal, Matrix.negInertia_diagonal, Fintype.card_subtype,
    Fintype.card_subtype, prod_ite, prod_const, prod_const]
  congr 3 <;> ext i <;> simp only [mem_filter, mem_univ, true_and, Int.cast_pos,
    Int.cast_lt_zero]
  have := hd i
  omega

namespace CyclotomicAdic

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)

omit hp in
/-- A sum over one box for each component is the sum over the box of all coordinates. -/
theorem sum_piFinset_curry {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [AddCommMonoid M] (F : (ι → κ → ℕ) → M) :
    ∑ a : ι → κ → Fin p, F (fun i j => (a i j : ℕ)) =
      ∑ a ∈ Fintype.piFinset fun _ : ι × κ => range p, F (fun i j => a (i, j)) := by
  refine sum_bij (fun a _ x => (a x.1 x.2 : ℕ))
    (fun a _ => Fintype.mem_piFinset.2 fun x => mem_range.2 (a x.1 x.2).isLt)
    (fun a _ b _ h => funext fun i => funext fun j => Fin.ext (congrFun h (i, j)))
    (fun b hb => ⟨fun i j => ⟨b (i, j), mem_range.1 (Fintype.mem_piFinset.1 hb (i, j))⟩,
      mem_univ _, rfl⟩) fun a _ => rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {μ : ι → Type*} [∀ i, Unique (μ i)] [∀ i, DecidableEq (μ i)]

/-- **A surgery value with diagonal framings `g` is a quotient of box sums.**  Here `S` is the
surgery sum and `U i` the one of the unknot framed by the sign of `g i`, each a multiple of the sum
over the box of the quadratic character times `y`, resp. `z i`. -/
theorem jacobiSym_pow_mul_div_eq_boxSum_div (hp2 : p ≠ 2) {g : ι → ℤ} {T : κ → ℤ}
    (hg : ∀ i, (g i : ZMod p) ≠ 0) (hT : ∀ j, (T j : ZMod p) ≠ 0) {c : ℂ} (hc : c ≠ 0) {S : ℂ}
    {U : ι → ℂ} {y : (ι × κ → ℤ) → ℂ} {z : ∀ i, (μ i × κ → ℤ) → ℂ}
    (hS : c ^ Fintype.card ι * S = ∑ a ∈ Fintype.piFinset fun _ : ι × κ => range p,
      character hζ ((∑ x, (g x.1 * T x.2 * (a x : ℤ) ^ 2 + g x.1 * T x.2 * a x) : ℤ) : ZMod p) *
        y fun x => a x)
    (hU : ∀ i, c * U i = ∑ a ∈ Fintype.piFinset fun _ : μ i × κ => range p,
      character hζ ((∑ x, ((g i).sign * T x.2 * (a x : ℤ) ^ 2 + (g i).sign * T x.2 * a x) : ℤ) :
        ZMod p) * z i fun x => a x) :
    (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) ^ Fintype.card κ * (S / ∏ i, U i) =
      boxSum hζ (fun x : ι × κ => g x.1 * T x.2) (fun x => g x.1 * T x.2) y /
        ∏ i, boxSum hζ (fun x : μ i × κ => (g i).sign * T x.2)
          (fun x => (g i).sign * T x.2) (z i) := by
  have hcU : ∏ i, c * U i = c ^ Fintype.card ι * ∏ i, U i := by
    rw [prod_mul_distrib, prod_const, card_univ]
  have hdiv : S / ∏ i, U i = c ^ Fintype.card ι * S / ∏ i, c * U i := by
    rw [hcU, mul_div_mul_left _ _ (pow_ne_zero _ hc)]
  have h := jacobiSym_pow_mul_div_prod_eq hζ hp2 hg (t := fun j => (T j : ZMod p)) hT
    (c ^ Fintype.card ι * S) fun i => c * U i
  rw [hdiv, h]
  congr 1
  · rw [boxSum, ← hS, Fintype.prod_prod_type]
    simp only [Int.cast_mul]
  · refine prod_congr rfl fun i _ => ?_
    rw [boxSum, ← hU i, Fintype.prod_prod_type, univ_unique (α := μ i),
      prod_singleton]
    simp only [Int.cast_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- A function on the box is the quadratic character times its quotient by it. -/
theorem character_mul_character_neg_mul (m : ℤ) (x : ℂ) :
    character hζ (m : ZMod p) * (character hζ ((-m : ℤ) : ZMod p) * x) = x := by
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, Int.cast_neg, add_neg_cancel, AddChar.map_zero_eq_one,
    one_mul]

/-- The same with sums over one box for each component of arbitrary functions `G` and `G' i`: the
functions under the box sums are their quotients by the quadratic characters. -/
theorem jacobiSym_pow_mul_div_eq_boxSum_div_of_sum (hp2 : p ≠ 2) {g : ι → ℤ} {T : κ → ℤ}
    (hg : ∀ i, (g i : ZMod p) ≠ 0) (hT : ∀ j, (T j : ZMod p) ≠ 0) {c : ℂ} (hc : c ≠ 0) {S : ℂ}
    {U : ι → ℂ} {G : (ι → κ → ℤ) → ℂ} {G' : ∀ i, (μ i → κ → ℤ) → ℂ}
    (hS : c ^ Fintype.card ι * S = ∑ a : ι → κ → Fin p, G fun i j => ((a i j : ℕ) : ℤ))
    (hU : ∀ i, c * U i = ∑ a : μ i → κ → Fin p, G' i fun u j => ((a u j : ℕ) : ℤ)) :
    (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) ^ Fintype.card κ * (S / ∏ i, U i) =
      boxSum hζ (fun x : ι × κ => g x.1 * T x.2) (fun x => g x.1 * T x.2)
          (fun a => character hζ
              ((-∑ x, (g x.1 * T x.2 * a x ^ 2 + g x.1 * T x.2 * a x) : ℤ) : ZMod p) *
            G fun i j => a (i, j)) /
        ∏ i, boxSum hζ (fun x : μ i × κ => (g i).sign * T x.2) (fun x => (g i).sign * T x.2)
          (fun a => character hζ
              ((-∑ x, ((g i).sign * T x.2 * a x ^ 2 + (g i).sign * T x.2 * a x) : ℤ) : ZMod p) *
            G' i fun u j => a (u, j)) := by
  refine jacobiSym_pow_mul_div_eq_boxSum_div hζ hp2 hg hT hc ?_ fun i => ?_
  · rw [hS, sum_piFinset_curry fun a => G fun i j => (a i j : ℤ)]
    exact sum_congr rfl fun a _ => (character_mul_character_neg_mul hζ _ _).symm
  · rw [hU i, sum_piFinset_curry fun a => G' i fun u j => (a u j : ℤ)]
    exact sum_congr rfl fun a _ => (character_mul_character_neg_mul hζ _ _).symm

end CyclotomicAdic

end
