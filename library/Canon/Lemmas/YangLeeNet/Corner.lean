import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Corner weights of string nets with the golden fusion rule

String nets with two labels, `false` for the trivial one and `true` for `τ`, where `τ ⊗ τ = 1 ⊕ τ`.
The F-symbols are those of a parameter `s` with `s⁴ = s² + 1`: the only block that is not trivial
is `[[1/d, 1/s], [1/s, -1/d]]` with `d = s²`. Over the complex numbers `s = √φ` gives the
Fibonacci symbols and `s = i / √φ` those of Yang and Lee; everything here holds for both.

A loop with label `τ` fused into the boundary of a face changes the labels `x`, `y` of the two
sides at a corner with third leg `l` to `x'`, `y'`, with the weight `corner p l x y x' y'`.

* `corner_comp`, `corner_comp_expand`: two loops fused one after the other decompose at each
  corner through the channels of `τ ⊗ τ`.
* `corner_mirror`, `corner_reverse`: reversing the orientation, or the change, multiplies by a
  factor that cancels around a closed boundary.
-/

namespace YangLeeNet

/-- A parameter of golden string nets: a square root `s` of a root `d` of `d² = d + 1`. -/
structure Param (K : Type*) [CommRing K] where
  /-- The square root of the quantum dimension of `τ`. -/
  s : K
  s_pow_four : s ^ 4 = s ^ 2 + 1

/-- Whether three labels may meet at a vertex: the number of `τ` among them is not one. -/
def admissible (a b c : Bool) : Bool :=
  if a then b || c else !(xor b c)

/-- Admissibility does not depend on the order of the first two labels. -/
theorem admissible_swap_left (a b c : Bool) : admissible a b c = admissible b a c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Admissibility does not depend on the order of the last two labels. -/
theorem admissible_swap_right (a b c : Bool) : admissible a b c = admissible a c b := by
  cases a <;> cases b <;> cases c <;> rfl

variable {K : Type*} [CommRing K] (p : Param K)

namespace Param

/-- The quantum dimension `d = s²` of `τ`. -/
def d : K := p.s ^ 2

/-- The inverse `s³ - s` of `s`. -/
def sInv : K := p.s ^ 3 - p.s

theorem s_mul_sInv : p.s * p.sInv = 1 := by
  unfold sInv
  linear_combination p.s_pow_four

theorem sInv_mul_s : p.sInv * p.s = 1 := by rw [mul_comm, p.s_mul_sInv]

theorem d_sq : p.d ^ 2 = p.d + 1 := by
  unfold d
  linear_combination p.s_pow_four

/-- The inverse of `d` is `d - 1`. -/
theorem d_mul_d_sub_one : p.d * (p.d - 1) = 1 := by
  linear_combination p.d_sq

theorem isUnit_d : IsUnit p.d := IsUnit.of_mul_eq_one _ p.d_mul_d_sub_one

theorem sInv_sq : p.sInv ^ 2 = p.d - 1 := by
  unfold sInv d
  linear_combination (p.s ^ 2 - 1) * p.s_pow_four

end Param

/-- The block `[[1/d, 1/s], [1/s, -1/d]]` of the F-symbols. -/
def block (m n : Bool) : K :=
  if m then (if n then -(p.d - 1) else p.sInv) else (if n then p.sInv else p.d - 1)

/-- The square root of the dimension of a label. -/
def rootDim (a : Bool) : K := if a then p.s else 1

/-- The inverse of the square root of the dimension of a label. -/
def rootDimInv (a : Bool) : K := if a then p.sInv else 1

/-- The weight of a corner with leg `l` whose sides change from `x`, `y` to `x'`, `y'` when a
`τ` loop is fused into them. -/
def corner (l x y x' y' : Bool) : K :=
  if admissible l x y && admissible l x' y' && (x || x') && (y || y') then
    if l && y && x' then block p x y' else 1
  else 0

/-- The coefficient of the channel `c` of two `τ` loops that carry the label of a side from `x`
through `a` to `x''`. -/
def channel (x x'' a c : Bool) : K :=
  if admissible x true a && admissible a true x'' && admissible true true c &&
      admissible x c x'' then
    if x && x'' then block p a c else 1
  else 0

/-- The weight of a corner for a loop with the label `c`: with the trivial label nothing
changes. -/
def labelledCorner (c l x y x' y' : Bool) : K :=
  if c then corner p l x y x' y'
  else if admissible l x y && x == x' && y == y' then 1 else 0

/-- Two loops fused one after the other, at one corner: the channels diagonalise the product. -/
theorem corner_comp (l x y x'' y'' a c : Bool) :
    ∑ b, corner p l x y a b * corner p l a b x'' y'' * channel p y y'' b c =
      channel p x x'' a c * labelledCorner p c l x y x'' y'' := by
  have h1 := p.s_pow_four
  cases l <;> cases x <;> cases y <;> cases x'' <;> cases y'' <;> cases a <;> cases c <;>
    simp [corner, channel, labelledCorner, admissible, block, Param.d, Param.sInv] <;> grind

/-- The product of two corner weights in terms of the channels. -/
theorem corner_comp_expand (l x y x'' y'' a b : Bool) :
    corner p l x y a b * corner p l a b x'' y'' =
      ∑ c, channel p x x'' a c * labelledCorner p c l x y x'' y'' * channel p y y'' b c := by
  have h1 := p.s_pow_four
  cases l <;> cases x <;> cases y <;> cases x'' <;> cases y'' <;> cases a <;> cases b <;>
    simp [corner, channel, labelledCorner, admissible, block, Param.d, Param.sInv] <;> grind

/-- Reversing the orientation of a corner multiplies its weight by a quotient of side factors. -/
theorem corner_mirror (l x y x' y' : Bool) :
    corner p l y x y' x' * (rootDim p y' * rootDimInv p y) =
      corner p l x y x' y' * (rootDim p x' * rootDimInv p x) := by
  have h1 := p.s_pow_four
  cases l <;> cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [corner, admissible, block, rootDim, rootDimInv, Param.d, Param.sInv] <;> grind

/-- Reversing both the orientation and the change keeps the weight of a corner. -/
theorem corner_reverse (l x y x' y' : Bool) :
    corner p l y' x' y x = corner p l x y x' y' := by
  cases l <;> cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [corner, admissible, block]

/-- The product around a hexagon of the corner weights for a loop with the label `c`. -/
def labelledWeight (c : Bool) (l x x' : Fin 6 → Bool) : K :=
  ∏ i, labelledCorner p c (l i) (x i) (x (i + 1)) (x' i) (x' (i + 1))

/-- The weight of fusing a `τ` loop into the boundary of a hexagon with legs `l` that changes
its sides from `x` to `x'`. -/
def weight (l x x' : Fin 6 → Bool) : K :=
  ∏ i, corner p (l i) (x i) (x (i + 1)) (x' i) (x' (i + 1))

theorem labelledWeight_true (l x x' : Fin 6 → Bool) :
    labelledWeight p true l x x' = weight p l x x' := rfl

/-- A sum over the labellings of six sides as six sums. -/
theorem sum_fin_six {M : Type*} [AddCommMonoid M] (f : (Fin 6 → Bool) → M) :
    ∑ x, f x = ∑ a0, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, f ![a0, a1, a2, a3, a4, a5] := by
  simp [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Two loops fused into a hexagon, with any weight `φ` on the intermediate label of the first
side, decompose through the channels of `τ ⊗ τ`. -/
theorem sum_weight_mul_weight (φ : Bool → K) (l x x'' : Fin 6 → Bool) :
    ∑ x', φ (x' 0) * (weight p l x x' * weight p l x' x'') =
      ∑ c, (∑ a, φ a * channel p (x 0) (x'' 0) a c ^ 2) * labelledWeight p c l x x'' := by
  simp only [sum_fin_six, weight, Fin.prod_univ_six, labelledWeight]
  let T : Fin 6 → Bool → Bool → K := fun i a b =>
    corner p (l i) (x i) (x (i + 1)) a b * corner p (l i) a b (x'' i) (x'' (i + 1))
  let D : Fin 6 → Bool → K := fun i c =>
    labelledCorner p c (l i) (x i) (x (i + 1)) (x'' i) (x'' (i + 1))
  let U : Fin 6 → Bool → Bool → K := fun i a c => channel p (x i) (x'' i) a c
  have hT : ∀ i a b, T i a b = ∑ c, U i a c * D i c * U (i + 1) b c := fun i a b =>
    corner_comp_expand p _ _ _ _ _ a b
  have hU : ∀ i a c, ∑ b, T i a b * U (i + 1) b c = U i a c * D i c := fun i a c =>
    corner_comp p _ _ _ _ _ a c
  calc
    _ = ∑ a0, φ a0 * ∑ a1, T 0 a0 a1 * ∑ a2, T 1 a1 a2 * ∑ a3, T 2 a2 a3 *
          ∑ a4, T 3 a3 a4 * ∑ a5, T 4 a4 a5 * T 5 a5 a0 := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ =>
        Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun a5 _ => ?_
      simp [T]
      ring
    _ = ∑ a0, φ a0 * ∑ c, U 0 a0 c * (D 0 c * D 1 c * D 2 c * D 3 c * D 4 c * D 5 c) *
          U 0 a0 c := by
      refine Finset.sum_congr rfl fun a0 _ => congrArg (φ a0 * ·) ?_
      simp only [hT 5, Finset.mul_sum]
      rw [show (5 : Fin 6) + 1 = 0 from rfl]
      calc
        _ = ∑ c, (∑ a1, T 0 a0 a1 * ∑ a2, T 1 a1 a2 * ∑ a3, T 2 a2 a3 * ∑ a4, T 3 a3 a4 *
              ∑ a5, T 4 a4 a5 * U 5 a5 c) * (D 5 c * U 0 a0 c) := by
          simp only [Fintype.sum_bool]
          ring
        _ = _ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have step : ∀ (i : Fin 6) (a : Bool) (r : K),
              ∑ b, T i a b * (U (i + 1) b c * r) = U i a c * (D i c * r) := by
            intro i a r
            simp only [← mul_assoc, ← Finset.sum_mul, hU]
          have h4 : ∀ a, ∑ b, T 4 a b * U 5 b c = U 4 a c * D 4 c := fun a => hU 4 a c
          simp only [h4]
          have h3 := fun a => step 3 a (D 4 c)
          rw [show (3 : Fin 6) + 1 = 4 from rfl] at h3
          simp only [h3]
          have h2 := fun a => step 2 a (D 3 c * D 4 c)
          rw [show (2 : Fin 6) + 1 = 3 from rfl] at h2
          simp only [h2]
          have h1 := fun a => step 1 a (D 2 c * (D 3 c * D 4 c))
          rw [show (1 : Fin 6) + 1 = 2 from rfl] at h1
          simp only [h1]
          have h0 := step 0 a0 (D 1 c * (D 2 c * (D 3 c * D 4 c)))
          rw [show (0 : Fin 6) + 1 = 1 from rfl] at h0
          rw [h0]
          ring
    _ = _ := by
      simp [D, U]
      ring

/-- Two `τ` loops fused into a hexagon are the trivial loop plus one `τ` loop. -/
theorem sum_weight_mul_weight_one (l x x'' : Fin 6 → Bool) :
    ∑ x', weight p l x x' * weight p l x' x'' =
      labelledWeight p false l x x'' + weight p l x x'' := by
  have h := sum_weight_mul_weight p (fun _ => 1) l x x''
  simp only [one_mul] at h
  have key : ∀ (c : Bool) (lv a y a' y' : Bool),
      (∑ b, channel p a a' b c ^ 2) * labelledCorner p c lv a y a' y' =
        labelledCorner p c lv a y a' y' := by
    have h1 := p.s_pow_four
    intro c lv a y a' y'
    cases c <;> cases lv <;> cases a <;> cases y <;> cases a' <;> cases y' <;>
      simp [corner, channel, labelledCorner, admissible, block, Param.d, Param.sInv] <;> grind
  have key' : ∀ c, (∑ b, channel p (x 0) (x'' 0) b c ^ 2) * labelledWeight p c l x x'' =
      labelledWeight p c l x x'' := by
    intro c
    rw [labelledWeight, Fin.prod_univ_succ, ← mul_assoc]
    rw [show (0 : Fin 6) + 1 = 1 from rfl, key]
  rw [h, Fintype.sum_bool, key', key', add_comm, labelledWeight_true]

/-- Two loops fused into a hexagon through the trivial label on a side that is `τ` before and
after: the channels occur with the weights `1/d²` and `1/d`. -/
theorem sum_weight_mul_weight_of_zero (l x x'' : Fin 6 → Bool) (hx : x 0 = true)
    (hx'' : x'' 0 = true) :
    ∑ x' with x' 0 = false, weight p l x x' * weight p l x' x'' =
      (p.d - 1) ^ 2 * labelledWeight p false l x x'' + (p.d - 1) * weight p l x x'' := by
  have h := sum_weight_mul_weight p (fun a => if a = false then 1 else 0) l x x''
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [Finset.sum_filter, h, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    labelledWeight_true, hx, hx'']
  have hs := p.sInv_sq
  simp [channel, admissible, block]
  linear_combination (weight p l x x'') * hs

end YangLeeNet
