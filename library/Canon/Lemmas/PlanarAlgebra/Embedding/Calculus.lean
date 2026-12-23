/-
Local operations on boxes whose marked points all lie on the top edge.
-/
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The calculus of cups, caps and insertions

An element of `gr s m` stands for a box in a planar algebra with `m` marked points, all of them
on its top edge, whose outer region has shading `s`.  A tangle in standard form is built from
below out of three operations: a local minimum `cup p`, which creates the points `p` and `p + 1`,
a local maximum `cap p`, which joins them, and the insertion `ins p x y` of a box `x` between
the points `p - 1` and `p` of `y`.  The structures below list the local relations of these
operations that the proof of the embedding theorem of Jones and Penneys uses.

Reading the first `c` points of `f` as an output row and the last `b`, from right to left, as an
input row, `act c b f y` applies `f` to the first `b` points of `y` and leaves the others alone.

## Main definitions

* `PlanarEmbedding.SliceCalculus`: the operations and their relations.
* `PlanarEmbedding.StarCalculus`: the same with the reflection in a vertical line.
* `PlanarEmbedding.SubfactorCalculus`: the axioms of a subfactor planar algebra in this calculus.
-/

noncomputable section

namespace PlanarEmbedding

/-- The shading of the region with `p` points on its left, the leftmost region having shading
`s`: it alternates. -/
def shade (s : Bool) : ℕ → Bool
  | 0 => s
  | p + 1 => !shade s p

/-- The leftmost region has the given shading. -/
@[simp] theorem shade_zero (s : Bool) : shade s 0 = s := rfl

/-- Crossing one point changes the shading. -/
theorem shade_succ (s : Bool) (p : ℕ) : shade s (p + 1) = !shade s p := rfl

/-- Crossing `p` and then `q` points is crossing `p + q` points. -/
theorem shade_add (s : Bool) (p q : ℕ) : shade s (p + q) = shade (shade s p) q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.add_succ, shade_succ, ih, shade_succ]

/-- Crossing two points keeps the shading. -/
@[simp] theorem shade_add_two (s : Bool) (p : ℕ) : shade s (p + 2) = shade s p := by
  simp [shade_succ]

/-- An even number of points keeps the shading. -/
theorem shade_add_even (s : Bool) (p : ℕ) {j : ℕ} (hj : Even j) :
    shade s (p + j) = shade s p := by
  obtain ⟨i, rfl⟩ := hj
  induction i with
  | zero => rfl
  | succ i ih => rw [show p + (i + 1 + (i + 1)) = p + (i + i) + 2 by omega, shade_add_two, ih]

/-- An even number of points keeps the leftmost shading. -/
theorem shade_even (s : Bool) {j : ℕ} (hj : Even j) : shade s j = s := by
  simpa using shade_add_even s 0 hj

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

/-- `b` nested caps whose middle has `c + b` points on its left, applied from the inside out:
first `cap (c + b - 1)`, last `cap c`. -/
def contractWith (cap : ∀ {s : Bool}, ℕ → W s →ₗ[ℂ] W s) {s : Bool} : ℕ → ℕ → W s →ₗ[ℂ] W s
  | _, 0 => LinearMap.id
  | c, b + 1 => cap c ∘ₗ contractWith cap (c + 1) b

/-- `n` nested cups on nothing. -/
def nestWith (cup : ∀ {s : Bool}, ℕ → W s →ₗ[ℂ] W s) (unit : ∀ s, W s) (s : Bool) : ℕ → W s
  | 0 => unit s
  | n + 1 => cup n (nestWith cup unit s n)

variable (W) in
/-- Graded spaces with cups, caps and insertions subject to the relations that planar isotopy
and gluing of tangles give, and with the value `δ` of a contractible loop.  In a relation a box
`x : W t` is inserted into `y : W s` only where the shading of the region is `t`. -/
structure SliceCalculus where
  /-- The elements with a given number of marked points. -/
  gr : ∀ s, ℕ → Submodule ℂ (W s)
  /-- The empty diagram. -/
  unit : ∀ s, W s
  /-- A local minimum creating the points `p` and `p + 1`. -/
  cup : ∀ {s}, ℕ → W s →ₗ[ℂ] W s
  /-- A local maximum joining the points `p` and `p + 1`. -/
  cap : ∀ {s}, ℕ → W s →ₗ[ℂ] W s
  /-- Insertion of a box between the points `p - 1` and `p`. -/
  ins : ∀ {s t}, ℕ → W t →ₗ[ℂ] W s →ₗ[ℂ] W s
  /-- The value of a contractible loop. -/
  δ : ℝ
  unit_mem : ∀ s, unit s ∈ gr s 0
  cup_mem : ∀ {s : Bool} {p m : ℕ} {y : W s}, y ∈ gr s m → p ≤ m → cup p y ∈ gr s (m + 2)
  cap_mem : ∀ {s : Bool} {p m : ℕ} {y : W s}, y ∈ gr s (m + 2) → p ≤ m → cap p y ∈ gr s m
  ins_mem : ∀ {s t : Bool} {p m j : ℕ} {x : W t} {y : W s}, t = shade s p → x ∈ gr t j →
    y ∈ gr s m → p ≤ m → ins p x y ∈ gr s (m + j)
  ins_unit : ∀ {s : Bool} {j : ℕ} {x : W s}, x ∈ gr s j → ins 0 x (unit s) = x
  unit_ins : ∀ {s t : Bool} {p m : ℕ} {y : W s}, t = shade s p → y ∈ gr s m → p ≤ m →
    ins p (unit t) y = y
  ins_cup : ∀ {s t : Bool} {p q m j : ℕ} {x : W t} {y : W s}, t = shade s p → x ∈ gr t j →
    y ∈ gr s m → p ≤ m → q ≤ j → ins p (cup q x) y = cup (p + q) (ins p x y)
  ins_cap : ∀ {s t : Bool} {p q m j : ℕ} {x : W t} {y : W s}, t = shade s p →
    x ∈ gr t (j + 2) → y ∈ gr s m → p ≤ m → q ≤ j →
    ins p (cap q x) y = cap (p + q) (ins p x y)
  ins_ins : ∀ {s t u : Bool} {p q m j i : ℕ} {x : W t} {z : W u} {y : W s}, t = shade s p →
    u = shade t q → x ∈ gr t j → z ∈ gr u i → y ∈ gr s m → p ≤ m → q ≤ j →
    ins p (ins q z x) y = ins (p + q) z (ins p x y)
  ins_comm : ∀ {s t u : Bool} {p q m j i : ℕ} {x : W t} {z : W u} {y : W s}, t = shade s p →
    u = shade s q → u = shade s (q + j) → x ∈ gr t j → z ∈ gr u i → y ∈ gr s m → p ≤ q → q ≤ m →
    ins p x (ins q z y) = ins (q + j) z (ins p x y)
  cap_cap : ∀ {s : Bool} {p q m : ℕ} {y : W s}, y ∈ gr s (m + 4) → p ≤ q → q ≤ m →
    cap p (cap (q + 2) y) = cap q (cap p y)
  cap_ins_left : ∀ {s t : Bool} {p q m j : ℕ} {x : W t} {y : W s}, t = shade s q →
    x ∈ gr t j → y ∈ gr s (m + 2) → p ≤ q → q ≤ m →
    cap p (ins (q + 2) x y) = ins q x (cap p y)
  cap_ins_right : ∀ {s t : Bool} {p q m j : ℕ} {x : W t} {y : W s}, t = shade s p →
    x ∈ gr t j → y ∈ gr s (m + 2) → p ≤ q → q ≤ m →
    cap (q + j) (ins p x y) = ins p x (cap q y)
  cap_succ_cup : ∀ {s : Bool} {p m : ℕ} {y : W s}, y ∈ gr s m → p + 1 ≤ m →
    cap (p + 1) (cup p y) = y
  cap_cup_succ : ∀ {s : Bool} {p m : ℕ} {y : W s}, y ∈ gr s m → p + 1 ≤ m →
    cap p (cup (p + 1) y) = y
  cap_cup_self : ∀ {s : Bool} {p m : ℕ} {y : W s}, y ∈ gr s m → p ≤ m →
    cap p (cup p y) = (δ : ℂ) • y
  turn : ∀ {s : Bool} {n : ℕ} {x : W s}, Even n → x ∈ gr s n →
    contractWith (W := W) cap (s := s) n n (ins n x (nestWith (W := W) cup unit s n)) = x

namespace SliceCalculus

variable (K : SliceCalculus W) {s : Bool}

/-- `b` nested caps whose outermost one starts at the point `c`. -/
abbrev contract (c b : ℕ) : W s →ₗ[ℂ] W s := contractWith (W := W) K.cap (s := s) c b

/-- `n` nested cups, which is the identity of `n` strings with all ends turned up. -/
abbrev idn (s : Bool) (n : ℕ) : W s := nestWith (W := W) K.cup K.unit s n

/-- Apply `f`, read as a map from `b` to `c` points, to the first `b` points of `y`. -/
def act (c b : ℕ) : W s →ₗ[ℂ] W s →ₗ[ℂ] W s :=
  (K.ins 0).compr₂ (K.contract c b)

/-- Acting inserts the box and contracts its inputs. -/
theorem act_apply (c b : ℕ) (f y : W s) : K.act c b f y = K.contract c b (K.ins 0 f y) := rfl

/-- No caps change nothing. -/
@[simp] theorem contract_zero (c : ℕ) (y : W s) : K.contract c 0 y = y := rfl

/-- The outermost of nested caps comes last. -/
theorem contract_succ (c b : ℕ) (y : W s) :
    K.contract c (b + 1) y = K.cap c (K.contract (c + 1) b y) := rfl

/-- The identity of no strings is the unit. -/
@[simp] theorem idn_zero : K.idn s 0 = K.unit s := rfl

/-- One more string is one more cup in the middle. -/
theorem idn_succ (n : ℕ) : K.idn s (n + 1) = K.cup n (K.idn s n) := rfl

end SliceCalculus

variable (W) in
/-- A calculus of cups, caps and insertions with a reflection in a vertical line, composed
with conjugation. -/
structure StarCalculus extends SliceCalculus W where
  /-- The reflected box. -/
  adj : ∀ {s}, W s →ₗ⋆[ℂ] W s
  adj_adj : ∀ {s : Bool} (x : W s), adj (adj x) = x
  adj_mem : ∀ {s : Bool} {m : ℕ} {x : W s}, x ∈ gr s m → adj x ∈ gr s m
  adj_unit : ∀ s, adj (unit s) = unit s
  adj_cup : ∀ {s : Bool} {p m : ℕ} {y : W s}, y ∈ gr s m → p ≤ m →
    adj (cup p y) = cup (m - p) (adj y)
  adj_cap : ∀ {s : Bool} {p m : ℕ} {y : W s}, y ∈ gr s (m + 2) → p ≤ m →
    adj (cap p y) = cap (m - p) (adj y)
  adj_ins : ∀ {s t : Bool} {p m j : ℕ} {x : W t} {y : W s}, t = shade s p → x ∈ gr t j →
    y ∈ gr s m → p ≤ m → adj (ins p x y) = ins (m - p) (adj x) (adj y)

variable (W) in
/-- The axioms of a subfactor planar algebra for a calculus of cups, caps and insertions: one
dimensional spaces without points, finite-dimensional spaces, a positive loop value, sphericality
on one string and positivity of the trace on the unshaded side. -/
structure SubfactorCalculus extends StarCalculus W where
  /-- The coefficient of the empty diagram. -/
  coeff : ∀ {s}, W s →ₗ[ℂ] ℂ
  coeff_unit : ∀ s, coeff (unit s) = 1
  eq_coeff_smul : ∀ {s : Bool} {y : W s}, y ∈ gr s 0 → y = coeff y • unit s
  finite : ∀ s m, FiniteDimensional ℂ (gr s m)
  δ_pos : 0 < δ
  spherical : ∀ {x : W false}, x ∈ gr false 2 →
    coeff (cap 0 (cap 0 (ins 1 x (cup 0 (unit true))))) = coeff (cap 0 x)
  positive : ∀ {n : ℕ} {x : W false}, x ∈ gr false (n + n) → x ≠ 0 →
    ∃ r : ℝ, 0 < r ∧
      coeff (contractWith (W := W) cap (s := false) 0 n
        (contractWith (W := W) cap (s := false) n n (ins 0 (adj x) x))) = (r : ℂ)

end PlanarEmbedding

end
