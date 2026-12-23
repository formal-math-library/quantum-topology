import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterVariables
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The terms of the complex of a letter

The terms of the complex of a letter are the bimodules of the crossing, with further variables.

## Main definitions

* `WebsterWilliamson.letterTerms`: the isomorphism.
-/

open TensorProduct Soergel Soergel.Singular Soergel.GradedBimoduleComplex Braid Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ} (k : Type) [CommRing k] (μ : Fin n → ℕ) (j : Fin (n - 1))

/-- The terms of the complex of a letter, for both signs. -/
def crossingTerms :
    CrossingModule k (μ (lo n j)) (μ (hi n j)) ⊗[k] MvPolynomial (OtherVar μ j) k ≃ₗ[k]
      ∀ i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1), LetterRing k μ j i :=
  TensorProduct.piLeft ..

/-- The terms of the complex of a letter. -/
def letterTerms : ∀ e : Bool, (letterComplex μ j k e).carrier ≃ₗ[k]
    ∀ i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1), LetterRing k μ j i
  | true => crossingTerms k μ j
  | false => crossingTerms k μ j

variable {k μ j}

theorem crossingTerms_tmul (v : CrossingModule k (μ (lo n j)) (μ (hi n j)))
    (g : MvPolynomial (OtherVar μ j) k) (i) : crossingTerms k μ j (v ⊗ₜ[k] g) i =
      LetterRing.square k μ j i (v i) * LetterRing.other k μ j i g := by
  refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul ..).symm
  rw [one_mul, mul_one]
  rfl

theorem crossingTerms_action {τ : Type} {u : τ → ∀ i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1),
      SquareRing k (μ (lo n j)) (μ (hi n j)) i} (y : τ ⊕ OtherVar μ j) (t) (i) :
    crossingTerms k μ j (Sum.elim (fun x ↦ TensorProduct.map (crossingMul k _ _ (u x)) .id)
      (fun s ↦ TensorProduct.map .id (LinearMap.mulLeft k (MvPolynomial.X s))) y t) i =
      Sum.elim (fun x ↦ LetterRing.square k μ j i (u x i))
        (fun x ↦ LetterRing.other k μ j i (MvPolynomial.X x)) y * crossingTerms k μ j t i := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v g =>
    cases y with
    | inl x =>
      refine (crossingTerms_tmul _ _ _).trans ?_
      rw [crossingTerms_tmul, Sum.elim_inl, ← mul_assoc, ← map_mul]
      rfl
    | inr x =>
      refine (crossingTerms_tmul _ _ _).trans ?_
      rw [crossingTerms_tmul, Sum.elim_inr, mul_left_comm, ← map_mul]
      rfl
  | add t t' h h' =>
    rw [map_add, map_add, Pi.add_apply, h, h', map_add, Pi.add_apply, mul_add]

theorem letterTerms_xl (e : Bool) (y : ColourVar μ) (m : (letterComplex μ j k e).carrier) (i) :
    letterTerms k μ j e ((letterComplex μ j k e).xl y m) i =
      LetterRing.leftVar k μ j i y * letterTerms k μ j e m i := by
  cases e
  all_goals exact crossingTerms_action (leftStrandVar μ j y) m i

theorem letterTerms_xr (e : Bool) (y : ColourVar (μ ∘ adjSwap n j))
    (m : (letterComplex μ j k e).carrier) (i) :
    letterTerms k μ j e ((letterComplex μ j k e).xr y m) i =
      LetterRing.rightVar k μ j i y * letterTerms k μ j e m i := by
  cases e
  all_goals exact crossingTerms_action (rightStrandVar μ j y) m i

/-! ### Degrees -/

variable (k μ j) in
/-- The part of one degree. -/
def LetterRing.piece (i : ℕ) (q : ℤ) : Submodule k (LetterRing k μ j i) :=
  .span k {z | ∃ q', ∃ x ∈ squarePiece k (μ (lo n j)) (μ (hi n j)) i q',
    ∃ g : MvPolynomial (OtherVar μ j) k,
      MvPolynomial.IsWeightedHomogeneous (fun y ↦ colourWeight μ y.1) g (q - q') ∧
        square k μ j i x * other k μ j i g = z}

/-- The homological degree of a term of the complex of a letter. -/
def letterDegree (e : Bool) (i : ℕ) : ℤ := if e then -i else i

theorem crossingTerms_mem {σ c : Fin (min (μ (lo n j)) (μ (hi n j)) + 1) → ℤ} {p b : ℤ} {t}
    (ht : t ∈ Internal.tensorPiece (fun p : ℤ × ℤ ↦ crossingPiece k _ _ σ c p.1 p.2)
      (fun p : ℤ × ℤ ↦ if p.2 = 0 then MvPolynomial.weightedHomogeneousSubmodule k
        (fun y : OtherVar μ j ↦ colourWeight μ y.1) p.1 else ⊥) (p, b)) (i) :
    (b = σ i → crossingTerms k μ j t i ∈ LetterRing.piece k μ j i (p + c i)) ∧
      (b ≠ σ i → crossingTerms k μ j t i = 0) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨⟨p', h'⟩, v, g, hv, hg, rfl⟩ := ht
    have hv' := Internal.mem_placedPiece.1 hv i
    rw [crossingTerms_tmul]
    change g ∈ ite (b - h' = 0) _ _ at hg
    by_cases hb : b - h' = 0
    · rw [if_pos hb, MvPolynomial.mem_weightedHomogeneousSubmodule] at hg
      obtain rfl := sub_eq_zero.1 hb
      refine ⟨fun h ↦ Submodule.subset_span ⟨p' + c i, v i, hv'.1 h, g, ?_, rfl⟩, fun h ↦ ?_⟩
      · rwa [add_sub_add_right_eq_sub]
      · rw [hv'.2 h, map_zero, zero_mul]
    · rw [if_neg hb, Submodule.mem_bot] at hg
      rw [hg, map_zero, mul_zero]
      exact ⟨fun _ ↦ zero_mem _, fun _ ↦ rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, Pi.add_apply]
    exact ⟨fun h ↦ add_mem (hx.1 h) (hy.1 h), fun h ↦ by rw [hx.2 h, hy.2 h, add_zero]⟩
  | smul r x _ hx =>
    rw [map_smul, Pi.smul_apply]
    exact ⟨fun h ↦ Submodule.smul_mem _ r (hx.1 h), fun h ↦ by rw [hx.2 h, smul_zero]⟩

/-- The degrees of the terms of the complex of a letter. -/
theorem letterTerms_mem (e : Bool) {m : (letterComplex μ j k e).carrier} {p b : ℤ}
    (hm : m ∈ (letterComplex μ j k e).piece p b)
    (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1)) :
    (b = letterDegree e i → letterTerms k μ j e m i ∈ LetterRing.piece k μ j i
      (p - ((i : ℤ) ^ 2 - μ (lo n j) * μ (hi n j) - letterDegree e i))) ∧
        (b ≠ letterDegree e i → letterTerms k μ j e m i = 0) := by
  cases e
  · exact ⟨fun h ↦ mem_of_eq ((crossingTerms_mem hm i).1 h) (by simp [letterDegree]; ring),
      (crossingTerms_mem hm i).2⟩
  · exact ⟨fun h ↦ mem_of_eq ((crossingTerms_mem hm i).1 h) (by simp [letterDegree]; ring),
      (crossingTerms_mem hm i).2⟩

/-- The sign of the complex of a letter. -/
theorem letterTerms_sign (e : Bool) (m : (letterComplex μ j k e).carrier)
    (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1)) :
    letterTerms k μ j e ((letterComplex μ j k e).sign m) i =
      (-1 : k) ^ (i : ℕ) • letterTerms k μ j e m i := by
  induction m using Internal.induction_of_isInternal _ (letterComplex μ j k e).isInternal with
  | zero => simp
  | mem q m hm =>
    rw [sign_of_mem _ hm, map_smul, Pi.smul_apply]
    by_cases hq : q.2 = letterDegree e i
    · congr 1
      rw [hq]
      cases e <;> simp [letterDegree, Int.negOnePow_neg]
    · rw [(letterTerms_mem e hm i).2 hq, smul_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy, smul_add]

/-! ### The differential -/

namespace LetterRing

theorem square_mul_other {i : ℕ} (x : SquareRing k (μ (lo n j)) (μ (hi n j)) i)
    (g : MvPolynomial (OtherVar μ j) k) :
    square k μ j i x * other k μ j i g = (x ⊗ₜ[k] g : SquareRing k _ _ i ⊗[k] _) := by
  refine (Algebra.TensorProduct.tmul_mul_tmul ..).trans ?_
  rw [one_mul, mul_one]

/-- Products of the two factors span. -/
theorem induction {i : ℕ} {motive : LetterRing k μ j i → Prop}
    (mul : ∀ x g, motive (square k μ j i x * other k μ j i g))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (z : LetterRing k μ j i) : motive z := by
  induction z using TensorProduct.induction_on with
  | zero =>
    have := mul 0 0
    rwa [map_zero, zero_mul] at this
  | tmul x g => exact square_mul_other x g ▸ mul x g
  | add x y hx hy => exact add x y hx hy

variable {i : ℕ} (ha : i < μ (lo n j)) (hb : i < μ (hi n j))

variable (k) in
/-- The map to the next level. -/
def up : LetterRing k μ j i →ₗ[k] LetterRing k μ j (i + 1) :=
  TensorProduct.map (squareUp k ha hb) .id

theorem up_mul (x g) : up k ha hb (square k μ j i x * other k μ j i g) =
    square k μ j (i + 1) (squareUp k ha hb x) * other k μ j (i + 1) g := by
  rw [square_mul_other, square_mul_other]
  rfl

variable (k) in
/-- The map to the level before. -/
def down : LetterRing k μ j (i + 1) →ₗ[k] LetterRing k μ j i :=
  TensorProduct.map (squareDown k ha hb) .id

theorem down_mul (x g) : down k ha hb (square k μ j (i + 1) x * other k μ j (i + 1) g) =
    square k μ j i (squareDown k ha hb x) * other k μ j i g := by
  rw [square_mul_other, square_mul_other]
  rfl

end LetterRing

theorem crossingTerms_negativeD_zero (t) :
    crossingTerms k μ j (TensorProduct.map (negativeD k _ _) .id t) 0 = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, Pi.zero_apply]
  | tmul v g =>
    rw [TensorProduct.map_tmul, crossingTerms_tmul, negativeD_zero, map_zero, zero_mul]
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, add_zero]

theorem crossingTerms_negativeD_succ (t) (i : Fin (min (μ (lo n j)) (μ (hi n j)))) :
    crossingTerms k μ j (TensorProduct.map (negativeD k _ _) .id t) i.succ =
      LetterRing.up k (i := i) (by omega) (by omega) (crossingTerms k μ j t i.castSucc) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v g =>
    rw [TensorProduct.map_tmul, crossingTerms_tmul, negativeD_succ, crossingTerms_tmul]
    exact (LetterRing.up_mul ..).symm
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply]
    exact (map_add _ _ _).symm

theorem crossingTerms_positiveD_last (t) :
    crossingTerms k μ j (TensorProduct.map (positiveD k _ _) .id t) (Fin.last _) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, Pi.zero_apply]
  | tmul v g =>
    rw [TensorProduct.map_tmul, crossingTerms_tmul, positiveD_last, map_zero, zero_mul]
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, add_zero]

theorem crossingTerms_positiveD_castSucc (t) (i : Fin (min (μ (lo n j)) (μ (hi n j)))) :
    crossingTerms k μ j (TensorProduct.map (positiveD k _ _) .id t) i.castSucc =
      LetterRing.down k (i := i) (by omega) (by omega) (crossingTerms k μ j t i.succ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v g =>
    rw [TensorProduct.map_tmul, crossingTerms_tmul, positiveD_castSucc, crossingTerms_tmul]
    exact (LetterRing.down_mul ..).symm
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply]
    exact (map_add _ _ _).symm

end WebsterWilliamson
