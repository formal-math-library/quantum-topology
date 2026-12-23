import Canon.Other.Proofs.Braid.PuncturedDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homotopy.Basic

/-!
# The configuration space of two points in the punctured disc and its covering

`PairSpace n` is the space of unordered pairs of distinct points of the disc minus its punctures.
The two invertible functions `∏ⱼ (x - pⱼ)(y - pⱼ)` and `(x - y)²` of a pair have winding numbers
along loops; `Cover n` is the pullback of `exp × exp` along them, hence the covering whose loops
are the loops on which both winding numbers vanish.
-/

noncomputable section

open scoped Real

namespace Canon.LawrenceKrammer

open PuncturedDisc

variable {n : ℕ}

/-- Ordered pairs of distinct points of the disc, neither of them a puncture. -/
abbrev OrderedPair (n : ℕ) : Type :=
  {p : ClosedDisc × ClosedDisc //
    p.1 ≠ p.2 ∧ p.1 ∉ Set.range (puncturePoint n) ∧ p.2 ∉ Set.range (puncturePoint n)}

/-- Exchange of the two points of an ordered pair. -/
def OrderedPair.swap (p : OrderedPair n) : OrderedPair n :=
  ⟨p.1.swap, p.2.1.symm, p.2.2.2, p.2.2.1⟩

theorem prod_sub_swap (p : OrderedPair n) :
    (∏ j, ((p.swap.1.1 : ℂ) - puncture n j) * ((p.swap.1.2 : ℂ) - puncture n j)) =
      ∏ j, ((p.1.1 : ℂ) - puncture n j) * ((p.1.2 : ℂ) - puncture n j) :=
  Finset.prod_congr rfl fun _ _ => mul_comm _ _

theorem sub_sq_swap (p : OrderedPair n) :
    ((p.swap.1.1 : ℂ) - p.swap.1.2) ^ 2 = ((p.1.1 : ℂ) - p.1.2) ^ 2 :=
  (congrArg (· ^ 2) (neg_sub _ _).symm).trans (neg_sq _)

/-- Two ordered pairs are identified when they are equal or differ by the exchange. -/
instance pairSetoid (n : ℕ) : Setoid (OrderedPair n) where
  r p q := q = p ∨ q = p.swap
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {p q} h => by rcases h with rfl | rfl <;> simp [OrderedPair.swap]
      trans := fun {p q r} h h' => by
        rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [OrderedPair.swap] }

/-- The space `C` of unordered pairs of distinct points of the punctured disc `D \ P`, with the
quotient topology.


-/
def PairSpace (n : ℕ) : Type := Quotient (pairSetoid n)
deriving TopologicalSpace

namespace PairSpace

/-- The unordered pair of an ordered pair. -/
def mk (p : OrderedPair n) : PairSpace n := Quotient.mk _ p

theorem continuous_mk : Continuous (mk : OrderedPair n → PairSpace n) := continuous_quotient_mk'

theorem mk_surjective : Function.Surjective (mk : OrderedPair n → PairSpace n) :=
  Quotient.mk_surjective

theorem mk_swap (p : OrderedPair n) : mk p.swap = mk p :=
  (Quotient.sound (Or.inr rfl)).symm

/-- The product over the punctures of the differences to both points of the pair; its winding
number along a loop is the exponent of `q`. -/
def qWinder (c : PairSpace n) : ℂ :=
  Quotient.liftOn c
    (fun p => ∏ j, ((p.1.1 : ℂ) - puncture n j) * ((p.1.2 : ℂ) - puncture n j))
    fun p q h => by
      rcases h with rfl | rfl
      exacts [rfl, (prod_sub_swap p).symm]

/-- The squared difference of the two points of the pair; its winding number along a loop is the
exponent of `t`. -/
def tWinder (c : PairSpace n) : ℂ :=
  Quotient.liftOn c (fun p => ((p.1.1 : ℂ) - p.1.2) ^ 2) fun p q h => by
    rcases h with rfl | rfl
    exacts [rfl, (sub_sq_swap p).symm]

@[simp]
theorem qWinder_mk (p : OrderedPair n) :
    qWinder (mk p) = ∏ j, ((p.1.1 : ℂ) - puncture n j) * ((p.1.2 : ℂ) - puncture n j) := rfl

@[simp]
theorem tWinder_mk (p : OrderedPair n) : tWinder (mk p) = ((p.1.1 : ℂ) - p.1.2) ^ 2 := rfl

theorem continuous_qWinder : Continuous (qWinder (n := n)) := by
  refine Continuous.quotient_liftOn' ?_ _
  fun_prop

theorem continuous_tWinder : Continuous (tWinder (n := n)) := by
  refine Continuous.quotient_liftOn' ?_ _
  fun_prop

theorem qWinder_ne_zero (c : PairSpace n) : qWinder c ≠ 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective c
  refine Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (sub_ne_zero.2 fun h => ?_)
    (sub_ne_zero.2 fun h => ?_)
  · exact p.2.2.1 ⟨j, Subtype.ext h.symm⟩
  · exact p.2.2.2 ⟨j, Subtype.ext h.symm⟩

theorem tWinder_ne_zero (c : PairSpace n) : tWinder c ≠ 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective c
  exact pow_ne_zero 2 (sub_ne_zero.2 fun h => p.2.1 (Subtype.ext h))

/-- The first point of the base pair, on the boundary circle, below the real axis. -/
def leftBasePoint : ClosedDisc :=
  ⟨⟨-(3 / 5), -(4 / 5)⟩, by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_mk]
    norm_num⟩

/-- The second point of the base pair, the mirror image of the first in the imaginary axis. -/
def rightBasePoint : ClosedDisc :=
  ⟨⟨3 / 5, -(4 / 5)⟩, by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_mk]
    norm_num⟩

theorem norm_leftBasePoint : ‖(leftBasePoint : ℂ)‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, leftBasePoint,
    Complex.normSq_mk]
  norm_num

theorem norm_rightBasePoint : ‖(rightBasePoint : ℂ)‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, rightBasePoint,
    Complex.normSq_mk]
  norm_num

theorem notMem_range_puncturePoint {x : ClosedDisc} (hx : ‖(x : ℂ)‖ = 1) :
    x ∉ Set.range (puncturePoint n) := by
  rintro ⟨j, rfl⟩
  exact (norm_puncture_lt_one j).ne hx

theorem leftBasePoint_ne_rightBasePoint : leftBasePoint ≠ rightBasePoint := fun h => by
  have := congrArg (fun x : ClosedDisc => (x : ℂ).re) h
  norm_num [leftBasePoint, rightBasePoint] at this

/-- The base pair `c₀`: two distinct points of the boundary circle in the lower half plane.


-/
def base (n : ℕ) : PairSpace n :=
  mk ⟨(leftBasePoint, rightBasePoint), leftBasePoint_ne_rightBasePoint,
    notMem_range_puncturePoint norm_leftBasePoint,
    notMem_range_puncturePoint norm_rightBasePoint⟩

/-- The action on unordered pairs of a homeomorphism of the disc that permutes the punctures.

-/
def map (h : homeoGroup n) : C(PairSpace n, PairSpace n) where
  toFun :=
    let g : OrderedPair n → OrderedPair n := fun p =>
      ⟨(h.1 p.1.1, h.1 p.1.2), h.1.injective.ne p.2.1,
        fun hp => p.2.2.1 (h.1.injective.mem_set_image.1 ((Set.ext_iff.1 h.2.2 _).2 hp)),
        fun hp => p.2.2.2 (h.1.injective.mem_set_image.1 ((Set.ext_iff.1 h.2.2 _).2 hp))⟩
    Quotient.map g fun p q hpq => by
      rcases hpq with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
  continuous_toFun := by
    refine Continuous.quotient_map' ?_ _
    fun_prop

theorem map_one (c : PairSpace n) : map 1 c = c := by
  obtain ⟨p, rfl⟩ := mk_surjective c
  rfl

theorem map_mul (g h : homeoGroup n) (c : PairSpace n) : map (g * h) c = map g (map h c) := by
  obtain ⟨p, rfl⟩ := mk_surjective c
  rfl

theorem map_base (h : homeoGroup n) : map h (base n) = base n := by
  refine Quotient.sound (Or.inl (Subtype.ext ?_))
  show (leftBasePoint, rightBasePoint) = (h.1 leftBasePoint, h.1 rightBasePoint)
  rw [h.2.1 _ norm_leftBasePoint, h.2.1 _ norm_rightBasePoint]

end PairSpace

open PairSpace

/-- The covering space `C̃` of the space of pairs for a positive number of punctures: a pair
together with logarithms of its two winding functions. A loop lifts to a loop exactly when both
winding numbers, the exponents of `q` and `t`, vanish on it, and the space is connected, so it is
the covering whose fundamental group is the kernel of the map to the free abelian group on `q, t`.


-/
def Cover (n : ℕ) [NeZero n] : Type :=
  {z : PairSpace n × ℂ × ℂ // Complex.exp z.2.1 = qWinder z.1 ∧ Complex.exp z.2.2 = tWinder z.1}
deriving TopologicalSpace

namespace Cover

variable [NeZero n]

/-- The covering projection.

-/
def proj : C(Cover n, PairSpace n) :=
  ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The chosen lift `c̃₀` of the base pair.


-/
def base (n : ℕ) [NeZero n] : Cover n :=
  ⟨(PairSpace.base n, Complex.log (qWinder (PairSpace.base n)),
      Complex.log (tWinder (PairSpace.base n))),
    Complex.exp_log (qWinder_ne_zero _), Complex.exp_log (tWinder_ne_zero _)⟩

theorem exp_add_two_pi_mul_I (w : ℂ) (k : ℤ) :
    Complex.exp (w + k * (2 * π * Complex.I)) = Complex.exp w := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The covering transformation `qᵃtᵇ`: it adds `2πia` to the first logarithm and `2πib` to the
second, so that it carries each point to the end of the lift of a loop with winding numbers
`a` and `b`.

-/
def deck (d : ℤ × ℤ) : C(Cover n, Cover n) where
  toFun z :=
    ⟨(z.1.1, z.1.2.1 + d.1 * (2 * π * Complex.I), z.1.2.2 + d.2 * (2 * π * Complex.I)),
      by rw [exp_add_two_pi_mul_I]; exact z.2.1,
      by rw [exp_add_two_pi_mul_I]; exact z.2.2⟩
  continuous_toFun := by
    unfold Cover
    fun_prop

theorem deck_val (d : ℤ × ℤ) (z : Cover n) :
    (deck d z).1 = (z.1.1, z.1.2.1 + d.1 * (2 * π * Complex.I),
      z.1.2.2 + d.2 * (2 * π * Complex.I)) := rfl

theorem ext {z w : Cover n} (h1 : proj z = proj w) (h2 : z.1.2.1 = w.1.2.1)
    (h3 : z.1.2.2 = w.1.2.2) : z = w :=
  Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))

theorem deck_zero (z : Cover n) : deck 0 z = z :=
  ext rfl (by simp [deck_val]) (by simp [deck_val])

theorem deck_add (d e : ℤ × ℤ) (z : Cover n) : deck (d + e) z = deck d (deck e z) :=
  ext rfl (by simp [deck_val]; ring) (by simp [deck_val]; ring)

theorem proj_deck (d : ℤ × ℤ) (z : Cover n) : proj (deck d z) = proj z := rfl

end Cover

end Canon.LawrenceKrammer
