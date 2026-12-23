/-
The reaction term of the evolution of curvature on nonnegative curvature operators.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.SpaceTime
import Canon.Lemmas.Riemannian.Tensor.Inner

/-!
# The sign of the reaction on nonnegative curvature operators

A four-tensor `T` with the symmetries `TensorCalc.IsOperator` acts on antisymmetric matrices `U`
by the form `∑ T b c p q U b c U q p`. For a degenerate inverse metric `H` the square part of the
reaction is nonnegative, and the part from the Lie bracket is monotone between nonnegative
operators.

* `TensorCalc.quadForm`, `TensorCalc.IsNonnegOperator`: the form, and its sign.
* `TensorCalc.IsNonnegOperator.exists_gram`: a nonnegative operator is a sum of squares.
* `TensorCalc.wedge`: the operator of two bilinear forms, with `quadForm_wedge`.
* `TensorCalc.le_quadForm_reaction`: the lower bound of the reaction at a tensor that becomes
  nonnegative after adding a multiple of `wedge k k`.
-/

namespace TensorCalc

open Finset

variable {κ : Type*} [Fintype κ]

/-- The quadratic form of a four-tensor on matrices. -/
def quadForm (T : κ → κ → κ → κ → ℝ) (U : κ → κ → ℝ) : ℝ :=
  ∑ b, ∑ c, ∑ p, ∑ q, T b c p q * U b c * U q p

/-- The symmetries of a curvature operator, without the identity of Bianchi. -/
structure IsOperator {A : Type*} [Neg A] (T : κ → κ → κ → κ → A) : Prop where
  antisymm : ∀ i j k l, T i j k l = -T j i k l
  antisymm_right : ∀ i j k l, T i j k l = -T i j l k
  pair : ∀ i j k l, T i j k l = T k l i j

/-- A nonnegative curvature operator. -/
structure IsNonnegOperator (T : κ → κ → κ → κ → ℝ) : Prop extends IsOperator T where
  nonneg : ∀ U : κ → κ → ℝ, (∀ b c, U b c = -U c b) → 0 ≤ quadForm T U

theorem quadForm_add (T T' : κ → κ → κ → κ → ℝ) (U : κ → κ → ℝ) :
    quadForm (fun a b c d => T a b c d + T' a b c d) U = quadForm T U + quadForm T' U := by
  simp only [quadForm, add_mul, sum_add_distrib]

theorem quadForm_smul (r : ℝ) (T : κ → κ → κ → κ → ℝ) (U : κ → κ → ℝ) :
    quadForm (fun a b c d => r * T a b c d) U = r * quadForm T U := by
  simp only [quadForm, mul_sum, mul_assoc]

theorem quadForm_neg (T : κ → κ → κ → κ → ℝ) (U : κ → κ → ℝ) :
    quadForm (fun a b c d => -T a b c d) U = -quadForm T U := by
  simp only [quadForm, neg_mul, sum_neg_distrib]

/-- A fourfold sum in which the first two indices are exchanged. -/
theorem quadForm_swap (T : κ → κ → κ → κ → ℝ) {U : κ → κ → ℝ} (hU : ∀ b c, U b c = -U c b) :
    quadForm (fun b c p q => T c b p q) U = -quadForm T U := by
  simp only [quadForm, ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun q _ => by rw [hU b c]; ring

/-- A fourfold sum in which the last two indices are exchanged. -/
theorem quadForm_swap_right (T : κ → κ → κ → κ → ℝ) {U : κ → κ → ℝ} (hU : ∀ b c, U b c = -U c b) :
    quadForm (fun b c p q => T b c q p) U = -quadForm T U := by
  simp only [quadForm, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [hU p q]; ring

omit [Fintype κ] in
theorem IsOperator.add {T T' : κ → κ → κ → κ → ℝ} (hT : IsOperator T) (hT' : IsOperator T') :
    IsOperator fun a b c d => T a b c d + T' a b c d where
  antisymm i j k l := by rw [hT.antisymm, hT'.antisymm]; ring
  antisymm_right i j k l := by rw [hT.antisymm_right, hT'.antisymm_right]; ring
  pair i j k l := by rw [hT.pair, hT'.pair]

omit [Fintype κ] in
theorem IsOperator.smul {T : κ → κ → κ → κ → ℝ} (hT : IsOperator T) (r : ℝ) :
    IsOperator fun a b c d => r * T a b c d where
  antisymm i j k l := by rw [hT.antisymm]; ring
  antisymm_right i j k l := by rw [hT.antisymm_right]; ring
  pair i j k l := by rw [hT.pair]

/-- **A nonnegative curvature operator is a sum of squares** of antisymmetric matrices. -/
theorem IsNonnegOperator.exists_gram [DecidableEq κ] {T : κ → κ → κ → κ → ℝ}
    (hT : IsNonnegOperator T) :
    ∃ φ : κ × κ → κ → κ → ℝ, (∀ r b c, φ r b c = -φ r c b) ∧
      ∀ b c p q, T b c p q = ∑ r, φ r b c * φ r q p := by
  set M : κ × κ → κ × κ → ℝ := fun x y => T x.1 x.2 y.2 y.1 with hM
  have hMs : ∀ x y, M x y = M y x := fun x y => by
    simp only [hM]
    rw [hT.pair x.1 x.2 y.2 y.1, hT.antisymm, hT.antisymm_right y.1 y.2 x.1 x.2, neg_neg]
  have hpos : (Matrix.of M).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.ext fun x y => hMs y x) fun x => ?_
    let U : κ → κ → ℝ := fun b c => x (b, c) - x (c, b)
    have h := hT.nonneg U fun b c => by simp only [U, neg_sub]
    let F : (κ × κ → ℝ) → (κ × κ → ℝ) → ℝ := fun v w =>
      ∑ b, ∑ c, ∑ p, ∑ q, T b c p q * v (b, c) * w (q, p)
    have e : quadForm T U = 4 * F x x := by
      have e1 : quadForm T U = F x x - F x (fun z => x z.swap) - F (fun z => x z.swap) x +
          F (fun z => x z.swap) (fun z => x z.swap) := by
        simp only [quadForm, F, U, ← sum_sub_distrib, ← sum_add_distrib, Prod.swap_prod_mk]
        exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
          sum_congr rfl fun q _ => by ring
      have hl : ∀ w, F (fun z => x z.swap) w = -F x w := fun w => by
        simp only [F, ← sum_neg_distrib, Prod.swap_prod_mk]
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun p _ =>
          sum_congr rfl fun q _ => by rw [hT.antisymm b c p q]; ring
      have hr : ∀ v, F v (fun z => x z.swap) = -F v x := fun v => by
        simp only [F, ← sum_neg_distrib, Prod.swap_prod_mk]
        refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by
          rw [hT.antisymm_right b c p q]; ring
      rw [e1, hl x, hr x, hl (fun z => x z.swap), hr x]
      ring
    have e2 : star x ⬝ᵥ (Matrix.of M).mulVec x = F x x := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, F, mul_sum, star_trivial,
        Matrix.of_apply, hM]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    rw [e2]
    linarith
  obtain ⟨B, hB⟩ := isGram_of_posSemidef hpos
  refine ⟨fun r b c => (B r (b, c) - B r (c, b)) / 2, fun r b c => by ring, fun b c p q => ?_⟩
  have e : ∀ b c p q, T b c p q = ∑ r, B r (b, c) * B r (q, p) := fun b c p q => hB (b, c) (q, p)
  have h1 := e b c p q
  have h2 := e c b p q
  have h3 := e b c q p
  have h4 := e c b q p
  have h5 := hT.antisymm b c p q
  have h6 := hT.antisymm_right b c p q
  have h7 := hT.antisymm_right c b p q
  have hs : ∑ r, (B r (b, c) - B r (c, b)) / 2 * ((B r (q, p) - B r (p, q)) / 2) =
      (1 / 4) * ((∑ r, B r (b, c) * B r (q, p)) - (∑ r, B r (c, b) * B r (q, p)) -
        (∑ r, B r (b, c) * B r (p, q)) + ∑ r, B r (c, b) * B r (p, q)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun r _ => by ring
  rw [hs]
  linarith

/-- Two fourfold sums commute. -/
theorem sum_four_comm (F : κ → κ → κ → κ → κ → κ → κ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g, ∑ h, F a b c d e f g h =
      ∑ e, ∑ f, ∑ g, ∑ h, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d e f g h := by
  have h := Finset.sum_comm (s := (univ : Finset (κ × κ × κ × κ)))
    (t := (univ : Finset (κ × κ × κ × κ)))
    (f := fun x y => F x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2)
  simpa only [Fintype.sum_prod_type] using h

/-- The regrouping of the sums in a product of the reaction. -/
theorem sum_regroup (G : κ → κ → κ → κ → κ → κ → κ → κ → ℝ) :
    ∑ b, ∑ c, ∑ p, ∑ q, ∑ a, ∑ a', ∑ n, ∑ m, G a b a' c n p m q =
      ∑ x : κ × κ × κ × κ, ∑ y : κ × κ × κ × κ,
        G x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 := by
  let e : (κ × κ × κ × κ) × κ × κ × κ × κ ≃ (κ × κ × κ × κ) × κ × κ × κ × κ :=
    { toFun := fun z => ((z.2.1, z.1.1, z.2.2.1, z.1.2.1), z.2.2.2.1, z.1.2.2.1, z.2.2.2.2,
        z.1.2.2.2)
      invFun := fun w => ((w.1.2.1, w.1.2.2.2, w.2.2.1, w.2.2.2.2), w.1.1, w.1.2.2.1, w.2.1,
        w.2.2.2.1) }
  calc _ = ∑ z : (κ × κ × κ × κ) × κ × κ × κ × κ, G z.2.1 z.1.1 z.2.2.1 z.1.2.1 z.2.2.2.1
        z.1.2.2.1 z.2.2.2.2 z.1.2.2.2 := by simp only [Fintype.sum_prod_type]
    _ = _ := Fintype.sum_equiv e _
        (fun w => G w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
        fun z => rfl
    _ = _ := Fintype.sum_prod_type _

variable (H : κ → κ → ℝ) {U : κ → κ → ℝ} (hU : ∀ b c, U b c = -U c b)

include hU in
/-- The part from the Lie bracket is four times one of its products. -/
theorem quadForm_reactionSharp (T T' : κ → κ → κ → κ → ℝ) :
    quadForm (reactionSharp H T T') U = 4 * quadForm (reactionCross H T T') U := by
  set X := reactionCross H T T' with hX
  have e : quadForm (reactionSharp H T T') U = quadForm X U - quadForm (fun b c p q => X c b p q) U
      - quadForm (fun b c p q => X b c q p) U + quadForm (fun b c p q => X c b q p) U := by
    simp only [quadForm, reactionSharp, ← hX, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [e, quadForm_swap X hU, quadForm_swap_right X hU,
    quadForm_swap (fun b c p q => X b c q p) hU, quadForm_swap_right X hU]
  ring

include hU in
/-- The square part of the reaction is nonnegative. -/
theorem quadForm_reactionSq_nonneg (hH : IsGram H) {T : κ → κ → κ → κ → ℝ} (hT : IsOperator T) :
    0 ≤ quadForm (reactionSq H T T) U := by
  obtain ⟨B, hB⟩ := hH
  let X : κ → κ → ℝ := fun a n => ∑ b, ∑ c, T b c a n * U b c
  have e1 : ∀ a n, ∑ p, ∑ q, T a n p q * U q p = -X a n := fun a n => by
    simp only [X, ← sum_neg_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [hU q p, hT.pair a n p q]; ring
  have e2 : quadForm (reactionSq H T T) U =
      ∑ a, ∑ a', ∑ n, ∑ m, H a a' * H n m * (X a n * X a' m) := by
    calc quadForm (reactionSq H T T) U = -∑ b, ∑ c, ∑ p, ∑ q, ∑ a, ∑ a', ∑ n, ∑ m,
          H a a' * H n m * (T b c a n * U b c * (T a' m p q * U q p)) := by
          simp only [quadForm, reactionSq, neg_mul, sum_neg_distrib, sum_mul, mul_sum]
          exact congrArg Neg.neg (sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
            sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun a _ =>
            sum_congr rfl fun a' _ => sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring)
      _ = -∑ a, ∑ a', ∑ n, ∑ m, H a a' * H n m * (X a n * ∑ p, ∑ q, T a' m p q * U q p) := by
          rw [sum_four_comm]
          simp only [X, mul_sum, sum_mul]
          exact congrArg Neg.neg (sum_congr rfl fun a _ => sum_congr rfl fun a' _ =>
            sum_congr rfl fun n _ => sum_congr rfl fun m _ =>
              ((sum_congr rfl fun b _ => sum_comm).trans sum_comm).trans
                (sum_congr rfl fun p _ => (sum_congr rfl fun b _ => sum_comm).trans sum_comm))
      _ = _ := by simp only [e1, mul_neg, sum_neg_distrib, neg_neg]
  rw [e2]
  let W : κ × κ → κ × κ → ℝ := fun z x => B z.1 x.1 * B z.2 x.2
  calc (0 : ℝ) ≤ ∑ z, (∑ x, W z x * X x.1 x.2) ^ 2 := sum_nonneg fun z _ => sq_nonneg _
    _ = ∑ x, ∑ y, (∑ z, W z x * W z y) * (X x.1 x.2 * X y.1 y.2) := by
        simp only [sq, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    _ = _ := by
        simp only [Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun a' _ => sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
        simp only [W, hB, sum_mul_sum]
        exact congrArg (· * _) (sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring)

/-- The product from the Lie bracket is nonnegative between nonnegative operators, whatever the
matrix of contraction. -/
theorem quadForm_reactionCross_nonneg [DecidableEq κ] {T T' : κ → κ → κ → κ → ℝ}
    (hU : ∀ b c, U b c = -U c b) (hT : IsNonnegOperator T) (hT' : IsNonnegOperator T') :
    0 ≤ quadForm (reactionCross H T T') U := by
  obtain ⟨φ, hφ, hT₁⟩ := hT.exists_gram
  obtain ⟨ψ, hψ, hT₂⟩ := hT'.exists_gram
  let X : κ × κ → κ × κ → κ → κ → κ → κ → ℝ := fun r s a b a' c => φ r a b * H a a' * ψ s a' c * U b c
  have e : ∀ r s, ∑ n, ∑ p, ∑ m, ∑ q, φ r p n * H n m * ψ s q m * U q p =
      -∑ a, ∑ b, ∑ a', ∑ c, X r s a b a' c := fun r s => by
    simp only [X, ← sum_neg_distrib]
    exact sum_congr rfl fun n _ => sum_congr rfl fun p _ => sum_congr rfl fun m _ =>
      sum_congr rfl fun q _ => by rw [hφ r p n, hψ s q m, hU q p]; ring
  have e' : quadForm (reactionCross H T T') U = ∑ r, ∑ s,
      (∑ a, ∑ b, ∑ a', ∑ c, X r s a b a' c) *
        -∑ n, ∑ p, ∑ m, ∑ q, φ r p n * H n m * ψ s q m * U q p := by
    calc quadForm (reactionCross H T T') U
        = ∑ b, ∑ c, ∑ p, ∑ q, ∑ a, ∑ a', ∑ n, ∑ m,
            H a a' * H n m * (T a b p n * T' a' c m q) * (U b c * U q p) := by
          simp only [quadForm, reactionCross, mul_sum, sum_mul]
          exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
            sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_congr rfl fun a' _ =>
            sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring
      _ = ∑ x : κ × κ × κ × κ, ∑ y : κ × κ × κ × κ,
            H x.1 x.2.2.1 * H y.1 y.2.2.1 * (T x.1 x.2.1 y.2.1 y.1 *
              T' x.2.2.1 x.2.2.2 y.2.2.1 y.2.2.2) * (U x.2.1 x.2.2.2 * U y.2.2.2 y.2.1) :=
          sum_regroup fun a b a' c n p m q =>
            H a a' * H n m * (T a b p n * T' a' c m q) * (U b c * U q p)
      _ = ∑ x : κ × κ × κ × κ, ∑ y : κ × κ × κ × κ, ∑ r, ∑ s,
            X r s x.1 x.2.1 x.2.2.1 x.2.2.2 *
              -(φ r y.2.1 y.1 * H y.1 y.2.2.1 * ψ s y.2.2.2 y.2.2.1 * U y.2.2.2 y.2.1) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          simp only [hT₁ x.1 x.2.1 y.2.1 y.1, hT₂ x.2.2.1 x.2.2.2 y.2.2.1 y.2.2.2, mul_sum,
            sum_mul, X]
          rw [sum_comm]
          exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [hφ r y.1 y.2.1]; ring
      _ = ∑ r, ∑ s, (∑ x : κ × κ × κ × κ, X r s x.1 x.2.1 x.2.2.1 x.2.2.2) *
            -∑ y : κ × κ × κ × κ,
              φ r y.2.1 y.1 * H y.1 y.2.2.1 * ψ s y.2.2.2 y.2.2.1 * U y.2.2.2 y.2.1 := by
          simp only [← sum_neg_distrib, sum_mul_sum]
          refine ((sum_congr rfl fun x _ => sum_comm).trans sum_comm).trans
            (sum_congr rfl fun r _ => ?_)
          exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  rw [e']
  refine sum_nonneg fun r _ => sum_nonneg fun s _ => ?_
  rw [e, neg_neg]
  exact mul_self_nonneg _

/-- The operator of two bilinear forms. -/
def wedge {A : Type*} [CommRing A] (k k' : κ → κ → A) (a b c d : κ) : A :=
  k a d * k' b c - k a c * k' b d

/-- The form of two bilinear forms on antisymmetric matrices. -/
def pairForm (k k' : κ → κ → ℝ) (U : κ → κ → ℝ) : ℝ :=
  ∑ b, ∑ c, ∑ p, ∑ q, k b p * k' c q * U b c * U p q

include hU in
theorem quadForm_wedge (k k' : κ → κ → ℝ) : quadForm (wedge k k') U = 2 * pairForm k k' U := by
  have e : ∑ b, ∑ c, ∑ p, ∑ q, k b q * k' c p * (U b c * U q p) = pairForm k k' U := by
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  calc quadForm (wedge k k') U
      = (∑ b, ∑ c, ∑ p, ∑ q, k b q * k' c p * (U b c * U q p)) -
          ∑ b, ∑ c, ∑ p, ∑ q, -(k b p * k' c q * U b c * U p q) := by
        simp only [quadForm, wedge, sub_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
          sum_congr rfl fun q _ => by rw [hU q p]; ring
    _ = 2 * pairForm k k' U := by
        rw [e]
        simp only [sum_neg_distrib, pairForm]
        ring

theorem pairForm_nonneg {k k' : κ → κ → ℝ} (hk : IsGram k) (hk' : IsGram k') :
    0 ≤ pairForm k k' U := by
  obtain ⟨B, hB⟩ := hk
  obtain ⟨B', hB'⟩ := hk'
  have e : pairForm k k' U =
      ∑ r, ∑ s, (∑ b, ∑ c, B r b * B' s c * U b c) * ∑ p, ∑ q, B r p * B' s q * U p q := by
    calc pairForm k k' U
        = ∑ x : κ × κ, ∑ y : κ × κ, ∑ z : κ × κ,
            (B z.1 x.1 * B' z.2 x.2 * U x.1 x.2) * (B z.1 y.1 * B' z.2 y.2 * U y.1 y.2) := by
          simp only [pairForm, Fintype.sum_prod_type, hB, hB', mul_sum, sum_mul]
          exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
            sum_congr rfl fun q _ => sum_comm.trans
              (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring)
      _ = ∑ z : κ × κ, (∑ x : κ × κ, B z.1 x.1 * B' z.2 x.2 * U x.1 x.2) *
            ∑ y : κ × κ, B z.1 y.1 * B' z.2 y.2 * U y.1 y.2 := by
          simp only [sum_mul_sum]
          exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  rw [e]
  exact sum_nonneg fun r _ => sum_nonneg fun s _ => mul_self_nonneg _

omit [Fintype κ] in
theorem IsGram.symm [Fintype κ] {k : κ → κ → ℝ} (hk : IsGram k) (a b : κ) : k a b = k b a := by
  obtain ⟨B, hB⟩ := hk
  simp only [hB, mul_comm]

theorem pairForm_comm (hU : ∀ b c, U b c = -U c b) (k k' : κ → κ → ℝ) :
    pairForm k k' U = pairForm k' k U := by
  simp only [pairForm]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by rw [hU b c, hU p q]; ring

include hU in
/-- The product from the Lie bracket of `wedge k k` with itself, for a form `k` whose contraction
`π` is idempotent. -/
theorem quadForm_reactionCross_wedge {k π : κ → κ → ℝ} (hk : ∀ a b, k a b = k b a)
    (hH : ∀ a b, H a b = H b a)
    (hπ : ∀ b d, ∑ a, ∑ a', k b a * H a a' * k a' d = π b d)
    (hπ' : ∀ b d, ∑ a, ∑ a', π b a * H a a' * k a' d = π b d) :
    quadForm (reactionCross H (wedge k k) (wedge k k)) U =
      (∑ a, ∑ b, H a b * π a b) * pairForm k k U - 2 * pairForm k π U := by
  set N := ∑ a, ∑ b, H a b * π a b with hN
  have hπs : ∀ b d, π b d = π d b := fun b d => by
    rw [← hπ b d, ← hπ d b, sum_comm]
    exact sum_congr rfl fun a' _ => sum_congr rfl fun a _ => by
      rw [hk b a, hk a' d, hH a a']
      ring
  have h1 : ∀ c q, ∑ a, ∑ a', H a a' * ∑ n, ∑ m, H n m * (k a n * (k a' q * k c m)) = π c q := by
    intro c q
    rw [hπs c q, ← hπ' q c]
    simp only [← hπ q, sum_mul, mul_sum]
    calc _ = ∑ x : κ × κ, ∑ y : κ × κ, H x.1 x.2 * (H y.1 y.2 * (k x.1 y.1 * (k x.2 q * k c y.2))) :=
          by simp only [Fintype.sum_prod_type]
      _ = ∑ y : κ × κ, ∑ x : κ × κ, H x.1 x.2 * (H y.1 y.2 * (k x.1 y.1 * (k x.2 q * k c y.2))) :=
          sum_comm
      _ = _ := by
          simp only [Fintype.sum_prod_type]
          refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun a' _ => sum_congr rfl fun a _ => by
            rw [hk a n, hk a' q, hk c m, hH a a', hk n a]
            ring
  have h2 : ∑ a, ∑ a', H a a' * ∑ n, ∑ m, H n m * (k a n * k a' m) = N := by
    simp only [hN, ← hπ, mul_sum]
    calc _ = ∑ x : κ × κ, ∑ y : κ × κ, H x.1 x.2 * (H y.1 y.2 * (k x.1 y.1 * k x.2 y.2)) := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ y : κ × κ, ∑ x : κ × κ, H x.1 x.2 * (H y.1 y.2 * (k x.1 y.1 * k x.2 y.2)) := sum_comm
      _ = _ := by
          simp only [Fintype.sum_prod_type]
          exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => sum_congr rfl fun a _ =>
            sum_congr rfl fun a' _ => by rw [hk a n]; ring
  have h3 : ∀ p q b c, ∑ a, ∑ a', H a a' * ∑ n, ∑ m, H n m * (k a p * k a' q * (k b n * k c m)) =
      π p q * π b c := by
    intro p q b c
    rw [← hπ p q, ← hπ b c]
    simp only [sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by rw [hk p a, hk c m]; ring
  have h4 : ∀ p b, ∑ a, ∑ a', H a a' * ∑ n, ∑ m, H n m * (k a p * (k b n * k a' m)) = π b p := by
    intro p b
    rw [← h1 b p]
    refine (sum_congr rfl fun a _ => ?_).trans sum_comm
    refine sum_congr rfl fun a' _ => ?_
    rw [hH a a', sum_comm]
    exact congrArg _ (sum_congr rfl fun m _ => sum_congr rfl fun n _ => by
      rw [hH n m, hk a p, hk b n, hk a' m]
      ring)
  have e : ∀ b c p q, reactionCross H (wedge k k) (wedge k k) b c p q =
      k b p * π c q - N * (k b p * k c q) - π p q * π b c + π b p * k c q := by
    intro b c p q
    rw [← h3 p q b c, ← h4 p b, ← h1 c q, ← h2]
    simp only [reactionCross, wedge, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun n _ =>
      sum_congr rfl fun m _ => by ring
  have e3 : ∑ b, ∑ c, ∑ p, ∑ q, π p q * π b c * U b c * U q p = 0 := by
    have hz : ∑ b, ∑ c, π b c * U b c = 0 := by
      have h : ∑ b, ∑ c, π b c * U b c = -∑ b, ∑ c, π b c * U b c := by
        simp only [← sum_neg_distrib]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by rw [hπs c b, hU c b]; ring
      linarith
    calc _ = (∑ p, ∑ q, π p q * U q p) * ∑ b, ∑ c, π b c * U b c := by
          simp only [sum_mul, mul_sum]
          exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
            sum_congr rfl fun q _ => by ring
      _ = 0 := by rw [hz, mul_zero]
  calc quadForm (reactionCross H (wedge k k) (wedge k k)) U
      = -pairForm k π U + N * pairForm k k U -
          (∑ b, ∑ c, ∑ p, ∑ q, π p q * π b c * U b c * U q p) - pairForm π k U := by
        simp only [quadForm, pairForm, e, mul_sum, ← sum_neg_distrib, ← sum_add_distrib,
          ← sum_sub_distrib]
        exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
          sum_congr rfl fun q _ => by rw [hU q p]; ring
    _ = _ := by rw [e3, pairForm_comm hU π k]; ring

/-- The product from the Lie bracket at a combination. -/
theorem quadForm_reactionCross_bilin (T T' W W' : κ → κ → κ → κ → ℝ) (r r' : ℝ) :
    quadForm (reactionCross H (fun a b c d => T a b c d + r * W a b c d)
        fun a b c d => T' a b c d + r' * W' a b c d) U =
      quadForm (reactionCross H T T') U + r' * quadForm (reactionCross H T W') U +
        r * quadForm (reactionCross H W T') U + r * r' * quadForm (reactionCross H W W') U := by
  have e : ∀ b c p q, reactionCross H (fun a b c d => T a b c d + r * W a b c d)
      (fun a b c d => T' a b c d + r' * W' a b c d) b c p q =
      reactionCross H T T' b c p q + r' * reactionCross H T W' b c p q +
        (r * reactionCross H W T' b c p q + r * r' * reactionCross H W W' b c p q) := by
    intro b c p q
    simp only [reactionCross, mul_sum]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun n _ =>
      sum_congr rfl fun m _ => by ring
  have e' : ∀ X : κ → κ → κ → κ → ℝ, quadForm X U = quadForm (fun b c p q => X b c p q) U :=
    fun _ => rfl
  rw [e' (reactionCross H (fun a b c d => T a b c d + r * W a b c d) _)]
  simp only [e, quadForm_add, quadForm_smul]
  ring

omit [Fintype κ] in
theorem isOperator_wedge {k : κ → κ → ℝ} (hk : ∀ a b, k a b = k b a) :
    IsOperator (wedge k k) where
  antisymm i j p q := by simp only [wedge]; ring
  antisymm_right i j p q := by simp only [wedge]; ring
  pair i j p q := by
    simp only [wedge, hk p j, hk q i, hk p i, hk q j]
    ring

include hU in
theorem quadForm_wedge_nonneg {k : κ → κ → ℝ} (hk : IsGram k) :
    0 ≤ quadForm (wedge k k) U := by
  rw [quadForm_wedge hU]
  linarith [pairForm_nonneg (U := U) hk hk]

theorem isNonnegOperator_wedge {k : κ → κ → ℝ} (hk : IsGram k) :
    IsNonnegOperator (wedge k k) :=
  ⟨isOperator_wedge hk.symm, fun _ hU => quadForm_wedge_nonneg hU hk⟩

include hU in
/-- **The lower bound of the reaction** at a tensor `S` with `0 ≤ S + μ (k ∧ k) ≤ L (k ∧ k)`. -/
theorem le_quadForm_reaction [DecidableEq κ] (hH : IsGram H) {k π : κ → κ → ℝ} (hk : IsGram k)
    (hπp : IsGram π) (hπ : ∀ b d, ∑ a, ∑ a', k b a * H a a' * k a' d = π b d)
    (hπ' : ∀ b d, ∑ a, ∑ a', π b a * H a a' * k a' d = π b d)
    {S : κ → κ → κ → κ → ℝ} (hS : IsOperator S) {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (h₀ : IsNonnegOperator fun a b c d => S a b c d + μ * wedge k k a b c d)
    (h₁ : IsNonnegOperator fun a b c d => L * wedge k k a b c d -
      (S a b c d + μ * wedge k k a b c d)) :
    -8 * μ * L * (∑ a, ∑ b, H a b * π a b) * pairForm k k U ≤ quadForm (reaction H S S) U := by
  set W := wedge k k
  set S' : κ → κ → κ → κ → ℝ := fun a b c d => S a b c d + μ * W a b c d
  set N := ∑ a, ∑ b, H a b * π a b
  have e0 : quadForm (reaction H S S) U =
      quadForm (reactionSq H S S) U + 4 * quadForm (reactionCross H S S) U := by
    rw [← quadForm_reactionSharp H hU, ← quadForm_add]
    rfl
  have hS' : S = fun a b c d => S' a b c d + -μ * W a b c d := by
    funext a b c d
    simp only [S']
    ring
  have e1 : quadForm (reactionCross H S S) U =
      quadForm (reactionCross H S' S') U - μ * quadForm (reactionCross H S' W) U -
        μ * quadForm (reactionCross H W S') U + μ * μ * quadForm (reactionCross H W W) U := by
    conv_lhs => rw [hS', quadForm_reactionCross_bilin]
    ring
  have hW : IsNonnegOperator W := isNonnegOperator_wedge hk
  have key : ∀ T : κ → κ → κ → κ → ℝ, IsNonnegOperator T →
      quadForm (reactionCross H S' T) U ≤ L * quadForm (reactionCross H W T) U ∧
      quadForm (reactionCross H T S') U ≤ L * quadForm (reactionCross H T W) U := fun T hT => by
    have a1 := quadForm_reactionCross_nonneg H hU h₁ hT
    have a2 := quadForm_reactionCross_nonneg H hU hT h₁
    have b1 : quadForm (reactionCross H (fun a b c d => L * W a b c d - S' a b c d) T) U =
        L * quadForm (reactionCross H W T) U - quadForm (reactionCross H S' T) U := by
      simp only [quadForm, reactionCross, sub_mul, mul_sub, sum_mul, mul_sum, sum_sub_distrib,
        mul_assoc, mul_left_comm L]
    have b2 : quadForm (reactionCross H T fun a b c d => L * W a b c d - S' a b c d) U =
        L * quadForm (reactionCross H T W) U - quadForm (reactionCross H T S') U := by
      simp only [quadForm, reactionCross, sub_mul, mul_sub, sum_mul, mul_sum, sum_sub_distrib,
        mul_assoc, mul_left_comm L]
    constructor <;> linarith
  have hWW : quadForm (reactionCross H W W) U ≤ N * pairForm k k U := by
    rw [quadForm_reactionCross_wedge H hU hk.symm hH.symm hπ hπ']
    linarith [pairForm_nonneg (U := U) hk hπp]
  have h2 := (key W hW).1
  have h3 := (key W hW).2
  have h4 := quadForm_reactionCross_nonneg H hU h₀ h₀
  have h5 := quadForm_reactionCross_nonneg H hU hW hW
  have h6 := quadForm_reactionSq_nonneg H hU hH hS
  have h7 := mul_le_mul_of_nonneg_left hWW (mul_nonneg hμ hL)
  rw [e0, e1]
  nlinarith [mul_le_mul_of_nonneg_left h2 hμ, mul_le_mul_of_nonneg_left h3 hμ,
    mul_nonneg (mul_nonneg hμ hμ) h5]

end TensorCalc
