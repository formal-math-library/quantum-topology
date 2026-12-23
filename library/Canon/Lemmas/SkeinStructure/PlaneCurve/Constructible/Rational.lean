/-
Rational maps are regular; products of sets of coordinates.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Algebraic

/-!
# Rational maps and products of coordinates

A map given by polynomials over a denominator without zeros on `X` pulls an equation back to an
equation, after clearing the denominator, so it is regular on `X`.  Regular maps compose and
restrict.  The product of two sets of coordinates lies in the coordinates of the disjoint union.

## Main definitions

* `SkeinStructure.Constructible.coordProd`: the product of two sets of coordinates.

## Main results

* `SkeinStructure.Constructible.IsRegularOn.comp`: regular maps compose.
* `SkeinStructure.Constructible.isRegularOn_of_rational`: rational maps are regular.
-/

open Set MvPolynomial

namespace SkeinStructure.Constructible

variable {σ τ υ : Type}

/-- A map regular on a set is regular on every part of it. -/
theorem IsRegularOn.mono {f : (σ → ℝ) → τ → ℝ} {X Y : Set (σ → ℝ)} (hf : IsRegularOn f X)
    (hYX : Y ⊆ X) : IsRegularOn f Y := by
  refine ⟨hf.1.mono hYX, fun A hA => ?_⟩
  obtain ⟨B, hB, hXB⟩ := hf.2 A hA
  refine ⟨B, hB, ?_⟩
  rw [← inter_eq_self_of_subset_left hYX, inter_assoc, hXB, ← inter_assoc]

/-- Regular maps compose. -/
theorem IsRegularOn.comp {g : (τ → ℝ) → υ → ℝ} {f : (σ → ℝ) → τ → ℝ} {X : Set (σ → ℝ)}
    {Y : Set (τ → ℝ)} (hg : IsRegularOn g Y) (hf : IsRegularOn f X) (h : MapsTo f X Y) :
    IsRegularOn (g ∘ f) X := by
  refine ⟨hg.1.comp hf.1 h, fun A hA => ?_⟩
  obtain ⟨B, hB, hYB⟩ := hg.2 A hA
  obtain ⟨C, hC, hXC⟩ := hf.2 B hB
  refine ⟨C, hC, ?_⟩
  rw [← hXC]
  ext x
  exact and_congr_right fun hx => (and_iff_right (h hx)).symm.trans
    ((Set.ext_iff.1 hYB (f x)).trans (and_iff_right (h hx)))

/-- Clearing the denominators: where the coordinates of `y` times `q` are the values of `P`, some
power of `q` times the value of a polynomial at `y` is the value of a polynomial at `x`. -/
theorem exists_eval_eq_pow_mul (P : τ → MvPolynomial σ ℝ) (Q : MvPolynomial σ ℝ)
    (p : MvPolynomial τ ℝ) :
    ∃ (N : ℕ) (r : MvPolynomial σ ℝ), ∀ (x : σ → ℝ) (y : τ → ℝ),
      (∀ i, y i * eval x Q = eval x (P i)) → eval x r = eval x Q ^ N * eval y p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun x y _ => by simp⟩
  | add p p' ih ih' =>
    obtain ⟨N, r, hr⟩ := ih
    obtain ⟨N', r', hr'⟩ := ih'
    exact ⟨N + N', Q ^ N' * r + Q ^ N * r', fun x y h => by
      simp only [map_add, map_mul, map_pow, hr x y h, hr' x y h]
      ring⟩
  | mul_X p i ih =>
    obtain ⟨N, r, hr⟩ := ih
    exact ⟨N + 1, r * P i, fun x y h => by
      simp only [map_mul, eval_X, hr x y h, ← h i]
      ring⟩

/-- **Rational maps are regular** where their denominator does not vanish. -/
theorem isRegularOn_of_rational {f : (σ → ℝ) → τ → ℝ} {X : Set (σ → ℝ)}
    (P : τ → MvPolynomial σ ℝ) (Q : MvPolynomial σ ℝ) (hQ : ∀ x ∈ X, eval x Q ≠ 0)
    (hf : ∀ x ∈ X, ∀ i, f x i * eval x Q = eval x (P i)) : IsRegularOn f X := by
  refine ⟨continuousOn_pi.2 fun i => ?_, fun A ⟨p, hA⟩ => ?_⟩
  · exact ((MvPolynomial.continuous_eval (P i)).continuousOn.div
      (MvPolynomial.continuous_eval Q).continuousOn hQ).congr fun x hx =>
        eq_div_of_mul_eq (hQ x hx) (hf x hx i)
  · obtain ⟨N, r, hr⟩ := exists_eval_eq_pow_mul P Q p
    refine ⟨{x | eval x r = 0}, ⟨r, rfl⟩, ?_⟩
    ext x
    refine and_congr_right fun hx => ?_
    rw [hA, mem_preimage, mem_ofPred_eq, mem_ofPred_eq, hr x (f x) (hf x hx),
      mul_eq_zero, or_iff_right (pow_ne_zero N (hQ x hx))]

/-- A change or restriction of coordinates is regular. -/
theorem isRegularOn_coordMap (s : τ → σ) (X : Set (σ → ℝ)) :
    IsRegularOn (fun x : σ → ℝ => x ∘ s) X :=
  isRegularOn_of_polynomial (fun i => MvPolynomial.X (s i)) fun x _ i => by simp

/-- An algebraic set in some of the coordinates is algebraic. -/
theorem IsAlgebraic.preimage_coordMap {A : Set (τ → ℝ)} (hA : IsAlgebraic A) (s : τ → σ) :
    IsAlgebraic ((fun x : σ → ℝ => x ∘ s) ⁻¹' A) := by
  obtain ⟨p, rfl⟩ := hA
  exact ⟨rename s p, Set.ext fun x => by simp [eval_rename]⟩

/-- A constructible set in some of the coordinates is constructible. -/
theorem IsConstructible.preimage_coordMap {S : Set (τ → ℝ)} (hS : IsConstructible S)
    (s : τ → σ) : IsConstructible ((fun x : σ → ℝ => x ∘ s) ⁻¹' S) := by
  simpa using (isRegularOn_coordMap s univ).isConstructible_preimage isConstructible_univ hS

/-- The product of two sets of coordinates. -/
def coordProd (S : Set (σ → ℝ)) (T : Set (τ → ℝ)) : Set (σ ⊕ τ → ℝ) :=
  {z | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}

/-- A product of algebraic sets is algebraic. -/
theorem IsAlgebraic.coordProd {A : Set (σ → ℝ)} {B : Set (τ → ℝ)} (hA : IsAlgebraic A)
    (hB : IsAlgebraic B) : IsAlgebraic (coordProd A B) :=
  (hA.preimage_coordMap Sum.inl).inter (hB.preimage_coordMap Sum.inr)

/-- A product of constructible sets is constructible. -/
theorem IsConstructible.coordProd {S : Set (σ → ℝ)} {T : Set (τ → ℝ)} (hS : IsConstructible S)
    (hT : IsConstructible T) : IsConstructible (coordProd S T) :=
  (hS.preimage_coordMap Sum.inl).inter (hT.preimage_coordMap Sum.inr)

/-- Two rational maps give a regular map into the product. -/
theorem isRegularOn_sumElim_of_rational {f : (σ → ℝ) → τ → ℝ} {g : (σ → ℝ) → υ → ℝ}
    {X : Set (σ → ℝ)} (P : τ → MvPolynomial σ ℝ) (Q : MvPolynomial σ ℝ)
    (hQ : ∀ x ∈ X, eval x Q ≠ 0) (hf : ∀ x ∈ X, ∀ i, f x i * eval x Q = eval x (P i))
    (P' : υ → MvPolynomial σ ℝ) (Q' : MvPolynomial σ ℝ) (hQ' : ∀ x ∈ X, eval x Q' ≠ 0)
    (hg : ∀ x ∈ X, ∀ i, g x i * eval x Q' = eval x (P' i)) :
    IsRegularOn (fun x => Sum.elim (f x) (g x)) X := by
  refine isRegularOn_of_rational (Sum.elim (fun i => P i * Q') fun i => Q * P' i) (Q * Q')
    (fun x hx => by simpa using ⟨hQ x hx, hQ' x hx⟩) fun x hx i => ?_
  rcases i with i | i
  · simp only [Sum.elim_inl, map_mul, ← hf x hx i]
    ring
  · simp only [Sum.elim_inr, map_mul, ← hg x hx i]
    ring

end SkeinStructure.Constructible
