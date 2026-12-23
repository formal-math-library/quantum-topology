/-
Tests of the Kauffman bracket in the variable `q` and of the unnormalized Jones polynomial.
-/
import Canon.LinkPoly.UnnormalizedJones
import Canon.LinkPoly.KauffmanBracket
import Canon.LinkPoly.Jones
import Canon.Lemmas.LinkPoly.ScaledBracket
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.ResolveStateSum
import Canon.Diagram.Witnesses.Standard
import Canon.Topology.Knot.Khovanov.Diagram.Sanity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Tests of the bracket in `q` and of the unnormalized Jones polynomial

* The rules that determine the bracket: a diagram of `k` circles without crossings has bracket
  `(q + q⁻¹) ^ k`, the empty diagram `1`, a further circle multiplies the bracket by `q + q⁻¹`,
  and `⟨D⟩ = ⟨D₀⟩ - q ⟨D₁⟩` at every crossing of every diagram; a function on diagrams with these
  properties is the bracket.  The bracket does not depend on the labelling of the code.
* The two comparisons with the other forms of these polynomials: with `q = -A⁻²` the bracket is
  `A ^ (-n)` times the Kauffman bracket in `A`, and on a diagram with a component the unnormalized
  Jones polynomial is `q + q⁻¹` times the Jones polynomial at `t ^ (1 / 2) = -q`; on the empty
  diagram it is not.
* Values on the standard diagrams: unlinks, the two diagrams of the unknot with one crossing and
  one with two crossings (on which the unnormalized Jones polynomial is that of the circle, though
  the bracket is not), the Hopf link with both orientations, the two trefoils.
* The example of a link projection of the source: the diagram of the Miller Institute knot with
  six crossings, two negative and four positive, its bracket and its unnormalized Jones
  polynomial.
* Values at `q = 2` modulo `101`, computed by the state sum.
-/

namespace LinkPoly

namespace UnnormalizedJonesSanity

open Diagram LaurentPolynomial

/-! ### General properties -/

/-- The bracket as a sum of monomials: a state with `r` crossings `1`-smoothed and `k` circles
contributes `(-q) ^ r * (q + q⁻¹) ^ k`. -/
theorem qBracket_eq_sum (D : PD) :
    qBracket D = ∑ s : D.State, (-T 1) ^ (Finset.univ.filter fun c => s c = true).card *
      (T 1 + T (-1)) ^ D.numCircles s := by
  rw [qBracket, qBracketAt, unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec]

/-- The state sum at a unit of a commutative ring is carried along ring homomorphisms. -/
theorem map_qBracketAt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : Rˣ) (D : PD) :
    f (qBracketAt q D) = qBracketAt (Units.map (f : R →* S) q) D := by
  simp only [qBracketAt, map_sum, map_mul, map_pow, map_add, map_neg, Units.coe_map,
    MonoidHom.coe_coe, ← map_inv]

/-- Substituting a unit `u` of a commutative ring for the variable `q` of the bracket gives the
state sum at `u`. -/
theorem eval₂_qBracket {S : Type*} [CommRing S] (u : Sˣ) (D : PD) :
    eval₂ (Int.castRingHom S) u (qBracket D) = qBracketAt u D := by
  rw [qBracket, map_qBracketAt, map_eval₂_unit_T]

/-- The scaled state sum at a unit of a commutative ring is carried along ring homomorphisms. -/
theorem map_unnormalizedJonesAt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : Rˣ)
    (D : PD) (o : D.Orientation) :
    f (unnormalizedJonesAt q D o) = unnormalizedJonesAt (Units.map (f : R →* S) q) D o := by
  simp only [unnormalizedJonesAt, map_qBracketAt, map_mul, map_pow, map_neg, map_one,
    Units.coe_map, MonoidHom.coe_coe, ← map_inv]

/-- Substituting a unit `u` of a commutative ring for the variable `q` of the unnormalized Jones
polynomial gives the scaled state sum at `u`. -/
theorem eval₂_unnormalizedJones {S : Type*} [CommRing S] (u : Sˣ) (D : PD) (o : D.Orientation) :
    eval₂ (Int.castRingHom S) u (unnormalizedJones D o) = unnormalizedJonesAt u D o := by
  rw [unnormalizedJones, map_unnormalizedJonesAt, map_eval₂_unit_T]

/-- A further component without crossings multiplies the bracket by `q + q⁻¹`. -/
theorem qBracket_addLoop (D : PD) :
    qBracket D.addLoop = (T 1 + T (-1)) * qBracket D := by
  unfold PD.addLoop
  rw [qBracket_eq_sum, qBracket_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : PD.numCircles { D with loops := D.loops + 1 } s = D.numCircles s + 1 := rfl
  rw [hc, pow_succ]
  exact mul_left_comm _ _ _ |>.trans (by ring)

/-- **The rule at a crossing.**  The bracket of a diagram is the bracket of the diagram with a
crossing replaced by its `0`-smoothing, minus `q` times the bracket of the diagram with the
crossing replaced by its `1`-smoothing. -/
theorem qBracket_resolve (D : PD) (c : D.Crossing) :
    qBracket D = qBracket (D.resolve c false) - T 1 * qBracket (D.resolve c true) := by
  have h := D.sum_state_resolve (1 : ℤ[T;T⁻¹]) (-T 1) (fun k => (T 1 + T (-1)) ^ k) c
  simp only [one_pow, one_mul] at h
  rw [qBracket_eq_sum, qBracket_eq_sum, qBracket_eq_sum, h]
  ring

/-- The orientation does not enter the bracket, and the directions of the components without
crossings do not enter the unnormalized Jones polynomial: two orientations with the same
directions at the crossings give the same value. -/
theorem unnormalizedJones_congr (D : PD) (o o' : D.Orientation) (h : o.out = o'.out) :
    unnormalizedJones D o = unnormalizedJones D o' := by
  have hs : ∀ c, D.sign o c = D.sign o' c := fun c => by unfold PD.sign; rw [h]
  unfold unnormalizedJones unnormalizedJonesAt
  simp only [hs]

/-- Two codes that differ by a relabelling have the same bracket. -/
theorem qBracket_eq_of_iso {D D' : PD} (h : D.Iso D') : qBracket D = qBracket D' := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff D D').1 h
  unfold qBracket qBracketAt
  refine (Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun s => ?_).symm
  have hs : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) s = fun c => s (e c) := by
    funext c
    simp [Equiv.arrowCongr]
  rw [hs, h.card_filter_state s true, h.numCircles_eq s]

/-! ### The bracket in `A` and the Jones polynomial -/

/-- **The bracket in `q` and the bracket in `A`.**  For a diagram with `n` crossings, the bracket
in `q`, with `-A⁻²` put for `q` and multiplied by `A ^ n`, is the Kauffman bracket in the variable
`A`. -/
theorem pow_mul_eval₂_qBracket (D : PD) (v : ℤ[T;T⁻¹]ˣ) (hv : (v : ℤ[T;T⁻¹]) = -T (-2)) :
    T D.numCrossings * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) v (qBracket D) = kauffmanBracket D := by
  have hq : v = -((isUnit_T (R := ℤ) 1).unit)⁻¹ ^ 2 := by
    apply Units.ext
    rw [hv, Units.val_neg, Units.val_pow_eq_pow_val, unit_T_inv, IsUnit.unit_spec, T_pow]
    rfl
  have h := pow_mul_qSum (isUnit_T (R := ℤ) 1).unit v hq D
  rw [IsUnit.unit_spec, T_pow] at h
  rw [eval₂_qBracket, kauffmanBracket, ← h, qBracketAt]
  congr 2
  simp

/-- **The unnormalized Jones polynomial and the Jones polynomial.**  On an oriented diagram with
a crossing or a loop, the unnormalized Jones polynomial is `q + q⁻¹` times the Jones polynomial
with `-q` put for `t ^ (1 / 2)`. -/
theorem unnormalizedJones_eq_mul_jones (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) (u : ℤ[T;T⁻¹]ˣ) (hu : (u : ℤ[T;T⁻¹]) = -T 1) :
    unnormalizedJones D o =
      (T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones D o) := by
  unfold unnormalizedJones unnormalizedJonesAt qBracketAt jones jonesAt
  with_reducible exact scaled_qSum_eval₂ u hu D o h

/-! ### Diagrams without crossings -/

/-- A permutation of an empty type has no cycles. -/
theorem numCycles_of_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (σ : Equiv.Perm α) : numCycles σ = 0 := by
  have key : ∀ (β : Type _) (inst : Fintype β), IsEmpty β → @Fintype.card β inst = 0 :=
    fun β inst h => @Fintype.card_eq_zero β inst h
  exact key _ _ ⟨fun q => q.inductionOn fun a => isEmptyElim a⟩

/-- A diagram without crossings, made of `k` circles, has bracket `(q + q⁻¹) ^ k`. -/
theorem qBracket_of_numCrossings_eq_zero (D : PD) (h0 : D.numCrossings = 0) :
    qBracket D = (T 1 + T (-1)) ^ D.loops := by
  have hE : IsEmpty D.Crossing := by
    unfold PD.Crossing
    rw [h0]
    infer_instance
  have hc : ∀ s : D.State, D.numCircles s = D.loops := by
    intro s
    show numCycles _ / 2 + D.loops = D.loops
    rw [numCycles_of_isEmpty]
    simp
  have : Unique D.State := Pi.uniqueOfIsEmpty _
  rw [qBracket_eq_sum, Fintype.sum_unique, hc]
  simp

/-- **The rules determine the bracket.**  A function on diagrams that takes the value
`(q + q⁻¹) ^ k` on the diagrams made of `k` circles without crossings, and satisfies the rule at
every crossing of every diagram, is the bracket. -/
theorem eq_qBracket_of_rules (f : PD → ℤ[T;T⁻¹])
    (h0 : ∀ D : PD, D.numCrossings = 0 → f D = (T 1 + T (-1)) ^ D.loops)
    (hc : ∀ (D : PD) (c : D.Crossing),
      f D = f (D.resolve c false) - T 1 * f (D.resolve c true)) :
    f = qBracket := by
  have key : ∀ (n : ℕ) (D : PD), D.numCrossings = n → f D = qBracket D := by
    intro n
    induction n with
    | zero =>
      intro D hD
      rw [h0 D hD, qBracket_of_numCrossings_eq_zero D hD]
    | succ n ih =>
      intro D hD
      have c : D.Crossing := ⟨0, by rw [hD]; exact Nat.succ_pos n⟩
      have hr : ∀ b, (D.resolve c b).numCrossings = n := fun b => by
        show D.numCrossings - 1 = n
        omega
      rw [hc D c, qBracket_resolve D c, ih _ (hr false), ih _ (hr true)]
  exact funext fun D => key _ D rfl

/-- The diagram of `k` disjoint circles has bracket `(q + q⁻¹) ^ k`. -/
theorem qBracket_unlink (k : ℕ) : qBracket (Example.unlink k) = (T 1 + T (-1)) ^ k := by
  have : IsEmpty (Example.unlink k).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have hc : ∀ s : (Example.unlink k).State, (Example.unlink k).numCircles s = k := by
    intro s
    show numCycles _ / 2 + k = k
    rw [numCycles_of_isEmpty]
    simp
  have : Unique (Example.unlink k).State := Pi.uniqueOfIsEmpty _
  rw [qBracket_eq_sum, Fintype.sum_unique, hc]
  simp

/-- The empty diagram has bracket `1`. -/
theorem qBracket_empty : qBracket Example.empty = 1 :=
  (qBracket_unlink 0).trans (pow_zero _)

/-- The round circle has bracket `q + q⁻¹`. -/
theorem qBracket_unknot : qBracket Example.unknot = T 1 + T (-1) :=
  (qBracket_unlink 1).trans (pow_one _)

/-- A diagram without crossings has no negative and no positive crossing, so its unnormalized
Jones polynomial is its bracket: `(q + q⁻¹) ^ k` for `k` disjoint circles, whatever their
directions. -/
theorem unnormalizedJones_unlink (k : ℕ) (o : (Example.unlink k).Orientation) :
    unnormalizedJones (Example.unlink k) o = (T 1 + T (-1)) ^ k := by
  have : IsEmpty (Example.unlink k).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have h := qBracket_unlink k
  unfold qBracket at h
  unfold unnormalizedJones unnormalizedJonesAt
  rw [h]
  simp

/-- The unnormalized Jones polynomial of the empty diagram is `1`. -/
theorem unnormalizedJones_empty (o : Example.empty.Orientation) :
    unnormalizedJones Example.empty o = 1 :=
  (unnormalizedJones_unlink 0 o).trans (pow_zero _)

/-- The unnormalized Jones polynomial of the round circle is `q + q⁻¹`. -/
theorem unnormalizedJones_unknot (o : Example.unknot.Orientation) :
    unnormalizedJones Example.unknot o = T 1 + T (-1) :=
  (unnormalizedJones_unlink 1 o).trans (pow_one _)

/-! ### Values on the standard diagrams -/

/-- The pairs (number of `1`-smoothings, number of circles) of all states of a diagram. -/
def profile (D : PD) : Multiset (ℕ × ℕ) :=
  Finset.univ.val.map fun s : D.State =>
    ((Finset.univ.filter fun c => s c = true).card, D.numCircles s)

/-- The bracket of a diagram from the list of its states. -/
theorem qBracket_eq_profile (D : PD) :
    qBracket D = ((profile D).map fun p : ℕ × ℕ =>
      (-T 1 : ℤ[T;T⁻¹]) ^ p.1 * (T 1 + T (-1)) ^ p.2).sum := by
  rw [qBracket_eq_sum, profile, Multiset.map_map]
  rfl

theorem profile_kink : profile Example.kink = {(0, 2), (1, 1)} := by decide

theorem profile_kinkNeg : profile Example.kinkNeg = {(0, 1), (1, 2)} := by decide

theorem profile_twoCrossingUnknot :
    profile Example.twoCrossingUnknot = {(0, 2), (1, 1), (1, 3), (2, 2)} := by decide

theorem profile_hopf : profile Example.hopf = {(0, 2), (1, 1), (1, 1), (2, 2)} := by decide

theorem profile_trefoilLeft : profile Example.trefoilLeft =
    {(0, 3), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (3, 2)} := by decide

theorem profile_trefoilRight : profile Example.trefoilRight =
    {(0, 2), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2), (2, 2), (3, 3)} := by decide

/-- The unknot with one positive crossing: `1 + q⁻²`, which is `q⁻¹` times the bracket of the
circle. -/
theorem qBracket_kink : qBracket Example.kink = 1 + T (-2) := by
  rw [qBracket_eq_profile, profile_kink]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The unknot with one negative crossing: `-q³ - q`, which is `-q²` times the bracket of the
circle. -/
theorem qBracket_kinkNeg : qBracket Example.kinkNeg = -T 3 - T 1 := by
  rw [qBracket_eq_profile, profile_kinkNeg]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The unknot with two crossings, one strand over the other: `-q² - 1`, which is `-q` times the
bracket of the circle. -/
theorem qBracket_twoCrossingUnknot : qBracket Example.twoCrossingUnknot = -T 2 - 1 := by
  rw [qBracket_eq_profile, profile_twoCrossingUnknot]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The Hopf link: `q⁻² + 1 + q² + q⁴`. -/
theorem qBracket_hopf : qBracket Example.hopf = T (-2) + 1 + T 2 + T 4 := by
  rw [qBracket_eq_profile, profile_hopf]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The right-handed trefoil: `q⁻² + 1 + q² - q⁶`, the value computed by Bar-Natan from the cube
of smoothings `(q + q⁻¹)² - 3 q (q + q⁻¹) + 3 q² (q + q⁻¹)² - q³ (q + q⁻¹)³`. -/
theorem qBracket_trefoilRight : qBracket Example.trefoilRight = T (-2) + 1 + T 2 - T 6 := by
  rw [qBracket_eq_profile, profile_trefoilRight]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The right-handed trefoil, as the alternating sum over the heights of the cube of smoothings:
one state of height `0` with two circles, three of height `1` with one circle, three of height
`2` with two circles and one of height `3` with three circles. -/
theorem qBracket_trefoilRight_eq_cube : qBracket Example.trefoilRight =
    (T 1 + T (-1)) ^ 2 -
      (T 1 * (T 1 + T (-1)) + T 1 * (T 1 + T (-1)) + T 1 * (T 1 + T (-1))) +
      (T 2 * (T 1 + T (-1)) ^ 2 + T 2 * (T 1 + T (-1)) ^ 2 + T 2 * (T 1 + T (-1)) ^ 2) -
      T 3 * (T 1 + T (-1)) ^ 3 := by
  rw [qBracket_trefoilRight]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The left-handed trefoil: `q⁻³ - q - q³ - q⁵`. -/
theorem qBracket_trefoilLeft : qBracket Example.trefoilLeft = T (-3) - T 1 - T 3 - T 5 := by
  rw [qBracket_eq_profile, profile_trefoilLeft]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-! ### The rule at a crossing, on the diagrams with one or two crossings -/

/-- The positive curl: its `0`-smoothing is two circles and its `1`-smoothing one circle. -/
theorem qBracket_kink_eq :
    qBracket Example.kink = qBracket (Example.unlink 2) - T 1 * qBracket Example.unknot := by
  rw [qBracket_kink, qBracket_unlink, qBracket_unknot]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The negative curl: its `0`-smoothing is one circle and its `1`-smoothing two circles. -/
theorem qBracket_kinkNeg_eq :
    qBracket Example.kinkNeg = qBracket Example.unknot - T 1 * qBracket (Example.unlink 2) := by
  rw [qBracket_kinkNeg, qBracket_unlink, qBracket_unknot]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The Hopf link: the `0`-smoothing of a crossing is a positive curl and its `1`-smoothing a
negative curl. -/
theorem qBracket_hopf_eq :
    qBracket Example.hopf = qBracket Example.kink - T 1 * qBracket Example.kinkNeg := by
  rw [qBracket_hopf, qBracket_kink, qBracket_kinkNeg]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-! ### The unnormalized Jones polynomial of the standard diagrams -/

/-- The unnormalized Jones polynomial of an oriented diagram with `p` positive and `m` negative
crossings is `(-1) ^ m * q ^ (p - 2 * m)` times its bracket. -/
theorem unnormalizedJones_eq (D : PD) (o : D.Orientation) (p m : ℕ)
    (hp : (Finset.univ.filter fun c => D.sign o c = 1).card = p)
    (hm : (Finset.univ.filter fun c => D.sign o c = -1).card = m) :
    unnormalizedJones D o = (-1) ^ m * T ((p : ℤ) - 2 * m) * qBracket D := by
  unfold unnormalizedJones unnormalizedJonesAt qBracket
  rw [hp, hm, unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow, mul_assoc ((-1) ^ m),
    ← T_add]
  congr 3
  push_cast
  ring

/-- The direction of the diagrams of the unknot with one crossing in which the strand leaves the
crossing at the darts `1` and `2`. -/
def kinkOrientation : Example.kink.Orientation :=
  ⟨fun d => d.2 == 1 || d.2 == 2, by decide, by decide, fun i => i.elim0⟩

/-- The same direction on the diagram with the other strand on top. -/
def kinkNegOrientation : Example.kinkNeg.Orientation :=
  ⟨fun d => d.2 == 1 || d.2 == 2, by decide, by decide, fun i => i.elim0⟩

/-- A direction of the diagram of the unknot with two crossings. -/
def twoCrossingUnknotOrientation : Example.twoCrossingUnknot.Orientation :=
  ⟨fun d => if d.1.val = 0 then d.2 == 1 || d.2 == 2 else d.2 == 2 || d.2 == 3,
    by decide, by decide, fun i => i.elim0⟩

/-- The directions of the two components of the Hopf link for which both crossings are
positive. -/
def hopfOrientationPos : Example.hopf.Orientation :=
  ⟨fun d => if d.1.val = 0 then d.2 == 1 || d.2 == 2 else d.2 == 0 || d.2 == 3,
    by decide, by decide, fun i => i.elim0⟩

/-- The directions of the two components of the Hopf link for which both crossings are
negative: one component is reversed. -/
def hopfOrientationNeg : Example.hopf.Orientation :=
  ⟨fun d => d.2 == 2 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩

/-- A direction of the right-handed trefoil: all three crossings are positive. -/
def trefoilRightOrientation : Example.trefoilRight.Orientation :=
  ⟨fun d => d.2 == 2 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩

/-- A direction of the left-handed trefoil: all three crossings are negative. -/
def trefoilLeftOrientation : Example.trefoilLeft.Orientation :=
  ⟨fun d => d.2 == 2 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩

/-- A positive curl does not change the unnormalized Jones polynomial of the circle. -/
theorem unnormalizedJones_kink :
    unnormalizedJones Example.kink kinkOrientation = T 1 + T (-1) := by
  rw [unnormalizedJones_eq _ _ 1 0 (by decide) (by decide), qBracket_kink]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]

/-- A negative curl does not change the unnormalized Jones polynomial of the circle. -/
theorem unnormalizedJones_kinkNeg :
    unnormalizedJones Example.kinkNeg kinkNegOrientation = T 1 + T (-1) := by
  rw [unnormalizedJones_eq _ _ 0 1 (by decide) (by decide), qBracket_kinkNeg]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- Pushing one arc of a circle across another does not change the unnormalized Jones
polynomial. -/
theorem unnormalizedJones_twoCrossingUnknot :
    unnormalizedJones Example.twoCrossingUnknot twoCrossingUnknotOrientation = T 1 + T (-1) := by
  rw [unnormalizedJones_eq _ _ 1 1 (by decide) (by decide), qBracket_twoCrossingUnknot]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The Hopf link with two positive crossings: `1 + q² + q⁴ + q⁶`. -/
theorem unnormalizedJones_hopf_pos :
    unnormalizedJones Example.hopf hopfOrientationPos = 1 + T 2 + T 4 + T 6 := by
  rw [unnormalizedJones_eq _ _ 2 0 (by decide) (by decide), qBracket_hopf]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]

/-- The Hopf link with two negative crossings: `q⁻⁶ + q⁻⁴ + q⁻² + 1`. -/
theorem unnormalizedJones_hopf_neg :
    unnormalizedJones Example.hopf hopfOrientationNeg = T (-6) + T (-4) + T (-2) + 1 := by
  rw [unnormalizedJones_eq _ _ 0 2 (by decide) (by decide), qBracket_hopf]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]

/-- The right-handed trefoil, with three positive and no negative crossings:
`q + q³ + q⁵ - q⁹`, the value computed by Bar-Natan. -/
theorem unnormalizedJones_trefoilRight :
    unnormalizedJones Example.trefoilRight trefoilRightOrientation = T 1 + T 3 + T 5 - T 9 := by
  rw [unnormalizedJones_eq _ _ 3 0 (by decide) (by decide), qBracket_trefoilRight]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]

/-- The right-handed trefoil: the unnormalized Jones polynomial is `q + q⁻¹` times
`q² + q⁶ - q⁸`, the Jones polynomial `t + t³ - t⁴` of the right-handed trefoil at
`t ^ (1 / 2) = -q`. -/
theorem unnormalizedJones_trefoilRight_eq_mul :
    unnormalizedJones Example.trefoilRight trefoilRightOrientation =
      (T 1 + T (-1)) * (T 2 + T 6 - T 8) := by
  rw [unnormalizedJones_trefoilRight]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The left-handed trefoil, with three negative crossings: `q⁻¹ + q⁻³ + q⁻⁵ - q⁻⁹`. -/
theorem unnormalizedJones_trefoilLeft :
    unnormalizedJones Example.trefoilLeft trefoilLeftOrientation =
      T (-1) + T (-3) + T (-5) - T (-9) := by
  rw [unnormalizedJones_eq _ _ 0 3 (by decide) (by decide), qBracket_trefoilLeft]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-! ### The Miller Institute knot

Bar-Natan's example of a link projection has six crossings, numbered from `1` to `6`; the first
two are left-handed and the other four right-handed, so that `n₊ = 4` and `n₋ = 2`.  These are the
signs of the crossings, in his numbering, of his diagram of the Miller Institute knot, the mirror
image of the knot `6_2`. -/

/-- The arcs of Bar-Natan's diagram of the Miller Institute knot, read from his planar diagram
code `X[3,10,4,11] X[9,4,10,5] X[5,3,6,2] X[11,7,12,6] X[1,9,2,8] X[7,1,8,12]`: the dart `i` of
the `c`-th crossing carries the `i`-th label of the `c`-th symbol, the under strand arriving at the
dart `0`, and an arc joins the two darts with the same label. -/
def millerInstituteEdge : Fin 6 × ZMod 4 → Fin 6 × ZMod 4
  | (0, 0) => (2, 1)
  | (0, 1) => (1, 2)
  | (0, 2) => (1, 1)
  | (0, 3) => (3, 0)
  | (1, 0) => (4, 1)
  | (1, 1) => (0, 2)
  | (1, 2) => (0, 1)
  | (1, 3) => (2, 0)
  | (2, 0) => (1, 3)
  | (2, 1) => (0, 0)
  | (2, 2) => (3, 3)
  | (2, 3) => (4, 2)
  | (3, 0) => (0, 3)
  | (3, 1) => (5, 0)
  | (3, 2) => (5, 3)
  | (3, 3) => (2, 2)
  | (4, 0) => (5, 1)
  | (4, 1) => (1, 0)
  | (4, 2) => (2, 3)
  | (4, 3) => (5, 2)
  | (5, 0) => (3, 1)
  | (5, 1) => (4, 0)
  | (5, 2) => (4, 3)
  | (5, 3) => (3, 2)

instance : Fact (Diagram.IsPlanarPairing millerInstituteEdge) := ⟨by decide +kernel⟩

/-- Bar-Natan's diagram of the Miller Institute knot, with six crossings. -/
def millerInstitute : PD :=
  ⟨6, millerInstituteEdge, by decide, by decide, PD.overOfOdd (fun _ => true),
    PD.overOfOdd_rot _, 0⟩

/-- The direction of the Miller Institute knot along the arcs `1`, `2`, …, `12` of its planar
diagram code: the strands leave the first two crossings at the darts `2` and `3`, the other four
at the darts `1` and `2`. -/
def millerInstituteOrientation : millerInstitute.Orientation :=
  ⟨Example.outOf fun c => if c.1 < 2 then 2 else 1, by decide, by decide, fun i => i.elim0⟩

/-- The Miller Institute knot has four positive and two negative crossings. -/
theorem card_sign_millerInstitute :
    (Finset.univ.filter fun c =>
        millerInstitute.sign millerInstituteOrientation c = 1).card = 4 ∧
      (Finset.univ.filter fun c =>
        millerInstitute.sign millerInstituteOrientation c = -1).card = 2 := by
  decide

/-- The example of a link projection: the diagram of the Miller Institute knot is a plane diagram
of a knot, its crossings `1` and `2` are negative and its crossings `3`, `4`, `5`, `6` positive,
and with `n₊ = 4` and `n₋ = 2` its unnormalized Jones polynomial is `(-1)² q ^ (4 - 2 * 2)` times
its bracket. -/
theorem unnormalizedJones_millerInstitute_eq :
    millerInstitute.IsPlanar ∧ millerInstitute.numComponentsB = 1 ∧
      (List.finRange 6).map (millerInstitute.sign millerInstituteOrientation) =
        [-1, -1, 1, 1, 1, 1] ∧
      unnormalizedJones millerInstitute millerInstituteOrientation =
        (-1) ^ 2 * T (4 - 2 * 2) * qBracket millerInstitute := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [unnormalizedJones_eq _ _ 4 2 card_sign_millerInstitute.1 card_sign_millerInstitute.2]
  norm_num

set_option maxRecDepth 100000 in
/-- The sixty-four states of the Miller Institute knot. -/
theorem profile_millerInstitute : profile millerInstitute =
    Multiset.replicate 1 (0, 3) + Multiset.replicate 6 (1, 2) + Multiset.replicate 11 (2, 1) +
      Multiset.replicate 4 (2, 3) + Multiset.replicate 19 (3, 2) + Multiset.replicate 1 (3, 4) +
      Multiset.replicate 15 (4, 3) + Multiset.replicate 6 (5, 4) + Multiset.replicate 1 (6, 5) := by
  decide +kernel

/-- The bracket of the Miller Institute knot: `q⁻³ + q - q⁹ + q¹¹`. -/
theorem qBracket_millerInstitute :
    qBracket millerInstitute = T (-3) + T 1 - T 9 + T 11 := by
  rw [qBracket_eq_profile, profile_millerInstitute]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The unnormalized Jones polynomial of the Miller Institute knot is `q + q⁻¹` times
`q⁻² - 1 + 2 q² - 2 q⁴ + 2 q⁶ - 2 q⁸ + q¹⁰`, the Jones polynomial
`t⁻¹ - 1 + 2 t - 2 t² + 2 t³ - 2 t⁴ + t⁵` of the mirror image of the knot `6_2` at
`t ^ (1 / 2) = -q`. -/
theorem unnormalizedJones_millerInstitute :
    unnormalizedJones millerInstitute millerInstituteOrientation =
      (T 1 + T (-1)) * (T (-2) - 1 + 2 * T 2 - 2 * T 4 + 2 * T 6 - 2 * T 8 + T 10) := by
  rw [unnormalizedJones_millerInstitute_eq.2.2.2, qBracket_millerInstitute]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero, two_mul, sub_self]
  abel

/-! ### Values at `q = 2` modulo `101`, and what the polynomials tell apart -/

/-- The unit `2` of `ZMod 101`, with inverse `51`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- The empty diagram at `q = 2`. -/
theorem qBracketAt_two_empty : qBracketAt two Example.empty = 1 := by decide

/-- The round circle at `q = 2`: `q + q⁻¹ = 2 + 51`. -/
theorem qBracketAt_two_unknot : qBracketAt two Example.unknot = 2 + 51 := by decide

/-- Two disjoint circles at `q = 2`. -/
theorem qBracketAt_two_unlink : qBracketAt two (Example.unlink 2) = (2 + 51) ^ 2 := by decide

/-- The positive curl at `q = 2`: `1 + q⁻²`. -/
theorem qBracketAt_two_kink : qBracketAt two Example.kink = 1 + 51 ^ 2 := by decide

/-- The negative curl at `q = 2`: `-q³ - q`. -/
theorem qBracketAt_two_kinkNeg : qBracketAt two Example.kinkNeg = -2 ^ 3 - 2 := by decide

/-- The Hopf link at `q = 2`: `q⁻² + 1 + q² + q⁴`. -/
theorem qBracketAt_two_hopf : qBracketAt two Example.hopf = 51 ^ 2 + 1 + 2 ^ 2 + 2 ^ 4 := by
  decide

/-- The right-handed trefoil at `q = 2`: `q⁻² + 1 + q² - q⁶`. -/
theorem qBracketAt_two_trefoilRight :
    qBracketAt two Example.trefoilRight = 51 ^ 2 + 1 + 2 ^ 2 - 2 ^ 6 := by decide

/-- The positive curl at `q = 2`: the value `q + q⁻¹` of the circle. -/
theorem unnormalizedJonesAt_two_kink :
    unnormalizedJonesAt two Example.kink kinkOrientation = 2 + 51 := by decide

/-- The negative curl at `q = 2`: the value `q + q⁻¹` of the circle. -/
theorem unnormalizedJonesAt_two_kinkNeg :
    unnormalizedJonesAt two Example.kinkNeg kinkNegOrientation = 2 + 51 := by decide

/-- The unknot with two crossings at `q = 2`: the value `q + q⁻¹` of the circle. -/
theorem unnormalizedJonesAt_two_twoCrossingUnknot :
    unnormalizedJonesAt two Example.twoCrossingUnknot twoCrossingUnknotOrientation = 2 + 51 := by
  decide

/-- The Hopf link with two positive crossings at `q = 2`: `1 + q² + q⁴ + q⁶`. -/
theorem unnormalizedJonesAt_two_hopf_pos :
    unnormalizedJonesAt two Example.hopf hopfOrientationPos = 1 + 2 ^ 2 + 2 ^ 4 + 2 ^ 6 := by
  decide

/-- The Hopf link with two negative crossings at `q = 2`: `q⁻⁶ + q⁻⁴ + q⁻² + 1`. -/
theorem unnormalizedJonesAt_two_hopf_neg :
    unnormalizedJonesAt two Example.hopf hopfOrientationNeg = 51 ^ 6 + 51 ^ 4 + 51 ^ 2 + 1 := by
  decide

/-- The right-handed trefoil at `q = 2`: `q + q³ + q⁵ - q⁹`. -/
theorem unnormalizedJonesAt_two_trefoilRight :
    unnormalizedJonesAt two Example.trefoilRight trefoilRightOrientation =
      2 + 2 ^ 3 + 2 ^ 5 - 2 ^ 9 := by decide

/-- The left-handed trefoil at `q = 2`: `q⁻¹ + q⁻³ + q⁻⁵ - q⁻⁹`. -/
theorem unnormalizedJonesAt_two_trefoilLeft :
    unnormalizedJonesAt two Example.trefoilLeft trefoilLeftOrientation =
      51 + 51 ^ 3 + 51 ^ 5 - 51 ^ 9 := by decide

/-- The bracket alone is not invariant under the first Reidemeister move. -/
theorem qBracket_kink_ne_unknot : qBracket Example.kink ≠ qBracket Example.unknot := by
  intro h
  have h2 := congrArg (fun p => (eval₂ (Int.castRingHom (ZMod 101)) two) p) h
  simp only [eval₂_qBracket] at h2
  revert h2
  decide

/-- The unnormalized Jones polynomial tells the two trefoils apart. -/
theorem unnormalizedJones_trefoilRight_ne_trefoilLeft :
    unnormalizedJones Example.trefoilRight trefoilRightOrientation ≠
      unnormalizedJones Example.trefoilLeft trefoilLeftOrientation := by
  intro h
  have h2 := congrArg (fun p => (eval₂ (Int.castRingHom (ZMod 101)) two) p) h
  simp only [eval₂_unnormalizedJones] at h2
  revert h2
  decide

/-- The unnormalized Jones polynomial depends on the directions of the components: reversing one
component of the Hopf link changes it. -/
theorem unnormalizedJones_hopf_pos_ne_neg :
    unnormalizedJones Example.hopf hopfOrientationPos ≠
      unnormalizedJones Example.hopf hopfOrientationNeg := by
  intro h
  have h2 := congrArg (fun p => (eval₂ (Int.castRingHom (ZMod 101)) two) p) h
  simp only [eval₂_unnormalizedJones] at h2
  revert h2
  decide

/-- The Jones polynomial of the empty diagram is `1`. -/
theorem jones_empty (o : Example.empty.Orientation) : jones Example.empty o = 1 := by
  have : IsEmpty Example.empty.Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have hc : ∀ s : Example.empty.State, Example.empty.numCircles s = 0 := by
    intro s
    show numCycles _ / 2 + 0 = 0
    rw [numCycles_of_isEmpty]
  have : Unique Example.empty.State := Pi.uniqueOfIsEmpty _
  unfold jones jonesAt
  rw [Fintype.sum_unique, hc]
  simp
  rfl

/-- On the empty diagram the unnormalized Jones polynomial is `1`, and is not `q + q⁻¹` times the
Jones polynomial, which is also `1` there: the relation between the two needs a component. -/
theorem unnormalizedJones_empty_ne (o : Example.empty.Orientation) (u : ℤ[T;T⁻¹]ˣ) :
    unnormalizedJones Example.empty o ≠
      (T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones Example.empty o) := by
  rw [unnormalizedJones_empty, jones_empty, map_one, mul_one]
  intro h
  have h2 := congrArg (eval₂ (Int.castRingHom (ZMod 101)) two) h
  have e1 : eval₂ (Int.castRingHom (ZMod 101)) two (T 1) = 2 := by
    rw [eval₂_T]
    rfl
  have e2 : eval₂ (Int.castRingHom (ZMod 101)) two (T (-1)) = 51 := by
    rw [eval₂_T]
    rfl
  rw [map_one, map_add, e1, e2] at h2
  revert h2
  decide

/-- The state sum of a plane curve diagram, `Khovanov.PlaneDiagram.unnormalizedJones`, agrees
with the state sum of a code on the standard diagrams that both can draw: the empty diagram, the
round circle, and the kinks of the two signs. -/
theorem unnormalizedJones_eq_planeDiagram (o₀ : Example.empty.Orientation)
    (o₁ : Example.unknot.Orientation) :
    Khovanov.DiagramSanity.emptyDiagram.unnormalizedJones = unnormalizedJones Example.empty o₀ ∧
      (Khovanov.DiagramSanity.round 1 0 one_pos).unnormalizedJones =
        unnormalizedJones Example.unknot o₁ ∧
      KinkedUnknotModel.negKink.unnormalizedJones =
        unnormalizedJones Example.kinkNeg kinkNegOrientation ∧
      KinkedUnknotModel.posKink.unnormalizedJones =
        unnormalizedJones Example.kink kinkOrientation := by
  rw [unnormalizedJones_empty, unnormalizedJones_unknot, unnormalizedJones_kinkNeg,
    unnormalizedJones_kink]
  exact ⟨Khovanov.DiagramSanity.unnormalizedJones_round_empty.1,
    Khovanov.DiagramSanity.unnormalizedJones_round_empty.2,
    Khovanov.DiagramSanity.unnormalizedJones_kinks⟩

end UnnormalizedJonesSanity

end LinkPoly
