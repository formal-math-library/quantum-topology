/-
Tests of the Kauffman bracket.
-/
import Canon.LinkPoly.KauffmanBracket
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Diagram.Witnesses.Moves
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.LinkPoly.BigonStateSum
import Canon.Lemmas.LinkPoly.SkeinStateSum
import Canon.Lemmas.LinkPoly.StateSumForm
import Canon.Lemmas.LinkPoly.TriangleStateSum
import Canon.Lemmas.LinkPoly.TwoCurls
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Tests of the Kauffman bracket

* The rules that determine the bracket: the empty diagram has bracket `1`, a further circle
  multiplies it by `δ = -A ^ 2 - A ^ (-2)`, and at every crossing `⟨D⟩ = A ⟨D_A⟩ + A⁻¹ ⟨D_B⟩`
  for the two smoothings of the crossing.
* Its behaviour under the Reidemeister moves: the second and the third move do not change it, and
  a curl multiplies it by `-A ^ 3` or `-A ^ (-3)`, according to the sign of its crossing, so that
  it is an invariant of framed links; with an instance of each move on the example diagrams.
* Further general properties: it does not depend on the labelling of the code, the mirror image
  has the bracket with `A` and `A⁻¹` exchanged, and it specialises to the state sum at any unit
  of any commutative ring.
* Its values on the standard diagrams: unlinks, the two diagrams of the unknot with one
  crossing, a diagram of the unknot with two crossings, the Hopf link, the two trefoils and the
  figure-eight knot.
* What it does not do: it is not invariant under the first Reidemeister move, and it tells the
  two trefoils apart.
* The handedness of the examples: the writhe of the one-crossing diagrams and of the trefoils for
  every orientation, so that the values are those of the diagrams of writhe `1`, `-1`, `3`, `-3`.
-/

namespace LinkPoly

namespace KauffmanBracketSanity

open Diagram LaurentPolynomial

/-! ### General properties -/

/-- The inverse of the variable, as a unit of the ring of Laurent polynomials. -/
theorem inv_unit_T :
    (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
  rw [Units.inv_eq_of_mul_eq_one_right]
  rw [IsUnit.unit_spec, ← T_add]
  simp

/-- The crossings with the `A`-smoothing and those with the `B`-smoothing are all crossings. -/
theorem card_false_add_card_true (D : PD) (s : D.State) :
    (Finset.univ.filter fun c => s c = false).card + (Finset.univ.filter fun c => s c = true).card
      = D.numCrossings := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
    (p := fun c => s c = false)
  simpa [add_comm] using this

/-- The bracket as a sum of monomials: a state with `a` crossings smoothed one way, `b` the other
way and `c` circles contributes `A ^ (a - b) * δ ^ c`. -/
theorem kauffmanBracket_eq_sum (D : PD) :
    kauffmanBracket D = ∑ s : D.State,
      T (((Finset.univ.filter fun c => s c = false).card : ℤ) -
          (Finset.univ.filter fun c => s c = true).card) *
        (-T 2 - T (-2)) ^ D.numCircles s := by
  rw [kauffmanBracket, bracketAt]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [inv_unit_T, IsUnit.unit_spec, T_pow, T_pow, T_pow, T_pow, ← T_add]
  congr 2
  ring

/-- The state sum at a unit of a commutative ring is carried along ring homomorphisms. -/
theorem map_bracketAt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : Rˣ) (D : PD) :
    f (bracketAt A D) = bracketAt (Units.map (f : R →* S) A) D := by
  simp only [bracketAt, map_sum, map_mul, map_pow, map_sub, map_neg, Units.coe_map,
    MonoidHom.coe_coe, ← map_inv]

/-- Substituting a unit `u` of a commutative ring for the variable `A` of the bracket gives the
state sum at `u`. -/
theorem eval₂_kauffmanBracket {S : Type*} [CommRing S] (u : Sˣ) (D : PD) :
    eval₂ (Int.castRingHom S) u (kauffmanBracket D) = bracketAt u D := by
  rw [kauffmanBracket, map_bracketAt]
  congr 1
  ext
  simp

/-- A further component without crossings multiplies the bracket by `δ = -A ^ 2 - A ^ (-2)`. -/
theorem kauffmanBracket_addLoop (D : PD) :
    kauffmanBracket D.addLoop = (-T 2 - T (-2)) * kauffmanBracket D := by
  unfold PD.addLoop
  rw [kauffmanBracket_eq_sum, kauffmanBracket_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : PD.numCircles { D with loops := D.loops + 1 } s = D.numCircles s + 1 := rfl
  rw [hc, pow_succ]
  exact mul_left_comm _ _ _ |>.trans (by ring)

/-- A state of the mirror image smooths every crossing as the state with all smoothings
exchanged smooths the diagram. -/
theorem smooth_mirror (D : PD) (s : D.State) (d : D.Dart) :
    D.mirror.smooth s d = D.smooth (fun c => !s c) d := by
  have hb : ∀ a c : Bool, ((!a) = c) ↔ (a = !c) := by decide
  unfold PD.smooth
  exact if_congr (hb _ _) rfl rfl

/-- A state of the mirror image has the circles of the state of the diagram with all smoothings
exchanged. -/
theorem numCircles_mirror (D : PD) (s : D.State) :
    D.mirror.numCircles s = D.numCircles fun c => !s c := by
  have hs : D.mirror.smoothPerm s = D.smoothPerm fun c => !s c := Equiv.ext (smooth_mirror D s)
  show numCycles (D.mirror.smoothPerm s * D.mirror.edgePerm) / 2 + D.mirror.loops =
    numCycles (D.smoothPerm (fun c => !s c) * D.edgePerm) / 2 + D.loops
  rw [hs]
  rfl

/-- A sum over all states may be taken over the states with all smoothings exchanged. -/
theorem sum_not {M : Type*} [AddCommMonoid M] (D : PD) (f : D.State → M) :
    ∑ s : D.State, f (fun c => !s c) = ∑ s, f s :=
  Fintype.sum_equiv (Function.Involutive.toPerm (fun s : D.State => fun c => !s c)
    (fun s => by funext c; simp)) _ _ fun _ => rfl

/-- The bracket of the mirror image is the bracket with `A` and `A⁻¹` exchanged. -/
theorem kauffmanBracket_mirror (D : PD) :
    kauffmanBracket D.mirror = invert (kauffmanBracket D) := by
  have hm : kauffmanBracket D.mirror = ∑ s : D.State,
      T (((Finset.univ.filter fun c => s c = false).card : ℤ) -
          (Finset.univ.filter fun c => s c = true).card) *
        (-T 2 - T (-2)) ^ D.numCircles fun c => !s c := by
    rw [kauffmanBracket_eq_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [numCircles_mirror D s]; rfl
  rw [hm, kauffmanBracket_eq_sum, map_sum]
  refine Eq.trans ?_ (sum_not D _)
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (Finset.univ.filter fun c : D.Crossing => (!s c) = false) =
      Finset.univ.filter fun c => s c = true := by
    ext c
    simp
  have h2 : (Finset.univ.filter fun c : D.Crossing => (!s c) = true) =
      Finset.univ.filter fun c => s c = false := by
    ext c
    simp
  have hd : invert (-T 2 - T (-2) : ℤ[T;T⁻¹]) = -T 2 - T (-2) := by
    rw [map_sub, map_neg, invert_T, invert_T, neg_neg]
    abel
  rw [map_mul, map_pow, hd, invert_T, h1, h2, neg_sub]

/-- Two codes that differ by a relabelling have the same bracket. -/
theorem kauffmanBracket_eq_of_iso {D D' : PD} (h : D.Iso D') :
    kauffmanBracket D = kauffmanBracket D' := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff D D').1 h
  unfold kauffmanBracket bracketAt
  refine (Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun s => ?_).symm
  have hs : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) s = fun c => s (e c) := by
    funext c
    simp [Equiv.arrowCongr]
  rw [hs, h.card_filter_state s false, h.card_filter_state s true, h.numCircles_eq s]

/-! ### Values on the standard diagrams -/

/-- A permutation of an empty type has no cycles. -/
theorem numCycles_of_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (σ : Equiv.Perm α) : numCycles σ = 0 := by
  have key : ∀ (β : Type _) (inst : Fintype β), IsEmpty β → @Fintype.card β inst = 0 :=
    fun β inst h => @Fintype.card_eq_zero β inst h
  exact key _ _ ⟨fun q => q.inductionOn fun a => isEmptyElim a⟩

/-- The diagram of `k` disjoint circles has bracket `δ ^ k`. -/
theorem kauffmanBracket_unlink (k : ℕ) :
    kauffmanBracket (Example.unlink k) = (-T 2 - T (-2)) ^ k := by
  have : IsEmpty (Example.unlink k).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have hc : ∀ s : (Example.unlink k).State, (Example.unlink k).numCircles s = k := by
    intro s
    show numCycles _ / 2 + k = k
    rw [numCycles_of_isEmpty]
    simp
  have : Unique (Example.unlink k).State := Pi.uniqueOfIsEmpty _
  rw [kauffmanBracket_eq_sum, Fintype.sum_unique, hc]
  simp

/-- The empty diagram has bracket `1`. -/
theorem kauffmanBracket_empty : kauffmanBracket Example.empty = 1 :=
  (kauffmanBracket_unlink 0).trans (pow_zero _)

/-- The round circle has bracket `δ = -A ^ 2 - A ^ (-2)`. -/
theorem kauffmanBracket_unknot : kauffmanBracket Example.unknot = -T 2 - T (-2) :=
  (kauffmanBracket_unlink 1).trans (pow_one _)

/-- The pairs (number of `B`-smoothings, number of circles) of all states of a diagram. -/
def profile (D : PD) : Multiset (ℕ × ℕ) :=
  Finset.univ.val.map fun s : D.State =>
    ((Finset.univ.filter fun c => s c = true).card, D.numCircles s)

/-- The bracket of a diagram with `n` crossings, from the list of its states. -/
theorem kauffmanBracket_eq_profile (D : PD) (n : ℕ) (hn : D.numCrossings = n) :
    kauffmanBracket D = ((profile D).map fun p : ℕ × ℕ =>
      (T ((n : ℤ) - 2 * p.1) : ℤ[T;T⁻¹]) * (-T 2 - T (-2)) ^ p.2).sum := by
  subst hn
  rw [kauffmanBracket_eq_sum, profile, Multiset.map_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := card_false_add_card_true D s
  simp only [Function.comp_apply]
  congr 2
  push_cast [← this]
  ring

theorem profile_kink : profile Example.kink = {(0, 2), (1, 1)} := by decide

theorem profile_kinkNeg : profile Example.kinkNeg = {(0, 1), (1, 2)} := by decide

theorem profile_twoCrossingUnknot :
    profile Example.twoCrossingUnknot = {(0, 2), (1, 1), (1, 3), (2, 2)} := by decide

theorem profile_hopf : profile Example.hopf = {(0, 2), (1, 1), (1, 1), (2, 2)} := by decide

theorem profile_trefoilLeft : profile Example.trefoilLeft =
    {(0, 3), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (3, 2)} := by decide

theorem profile_trefoilRight : profile Example.trefoilRight =
    {(0, 2), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2), (2, 2), (3, 3)} := by decide

theorem profile_figureEight : profile Example.figureEight =
    {(0, 3), (1, 2), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3),
      (3, 2), (3, 2), (3, 2), (3, 2), (4, 3)} := by decide

/-- The unknot with one positive crossing: the curl contributes the factor `-A ^ 3`. -/
theorem kauffmanBracket_kink :
    kauffmanBracket Example.kink = -T 3 * (-T 2 - T (-2)) := by
  rw [kauffmanBracket_eq_profile _ 1 rfl, profile_kink]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The unknot with one negative crossing: the curl contributes the factor `-A ^ (-3)`. -/
theorem kauffmanBracket_kinkNeg :
    kauffmanBracket Example.kinkNeg = -T (-3) * (-T 2 - T (-2)) := by
  rw [kauffmanBracket_eq_profile _ 1 rfl, profile_kinkNeg]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- Pushing one arc of a circle across another does not change the bracket. -/
theorem kauffmanBracket_twoCrossingUnknot :
    kauffmanBracket Example.twoCrossingUnknot = -T 2 - T (-2) := by
  rw [kauffmanBracket_eq_profile _ 2 rfl, profile_twoCrossingUnknot]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The Hopf link: `δ * (-A ^ 4 - A ^ (-4))`. -/
theorem kauffmanBracket_hopf :
    kauffmanBracket Example.hopf = (-T 2 - T (-2)) * (-T 4 - T (-4)) := by
  rw [kauffmanBracket_eq_profile _ 2 rfl, profile_hopf]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The left-handed trefoil: `δ * (A ^ 7 - A ^ 3 - A ^ (-5))`. -/
theorem kauffmanBracket_trefoilLeft :
    kauffmanBracket Example.trefoilLeft = (-T 2 - T (-2)) * (T 7 - T 3 - T (-5)) := by
  rw [kauffmanBracket_eq_profile _ 3 rfl, profile_trefoilLeft]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The right-handed trefoil: `δ * (A ^ (-7) - A ^ (-3) - A ^ 5)`. -/
theorem kauffmanBracket_trefoilRight :
    kauffmanBracket Example.trefoilRight = (-T 2 - T (-2)) * (T (-7) - T (-3) - T 5) := by
  rw [kauffmanBracket_eq_profile _ 3 rfl, profile_trefoilRight]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The figure-eight knot: `δ * (A ^ 8 - A ^ 4 + 1 - A ^ (-4) + A ^ (-8))`. -/
theorem kauffmanBracket_figureEight :
    kauffmanBracket Example.figureEight =
      (-T 2 - T (-2)) * (T 8 - T 4 + 1 - T (-4) + T (-8)) := by
  rw [kauffmanBracket_eq_profile _ 4 rfl, profile_figureEight]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-! ### Values at `A = 2` modulo `101`, and what the bracket tells apart -/

/-- The unit `2` of `ZMod 101`, with inverse `51`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- The value of the bracket of a diagram at `A = 2` in `ZMod 101`, computed by the state sum. -/
def bracketMod (D : PD) :
    { v : ZMod 101 // eval₂ (Int.castRingHom (ZMod 101)) two (kauffmanBracket D) = v } :=
  ⟨bracketAt two D, eval₂_kauffmanBracket two D⟩

/-- The round circle at `A = 2`: `δ = -2 ^ 2 - 2 ^ (-2)`. -/
theorem bracketMod_unknot : (bracketMod Example.unknot).1 = -2 ^ 2 - 51 ^ 2 := by decide

/-- The unknot with one positive crossing at `A = 2`: `-A ^ 3 * δ`. -/
theorem bracketMod_kink : (bracketMod Example.kink).1 = -2 ^ 3 * (-2 ^ 2 - 51 ^ 2) := by decide

/-- The Hopf link at `A = 2`. -/
theorem bracketMod_hopf :
    (bracketMod Example.hopf).1 = (-2 ^ 2 - 51 ^ 2) * (-2 ^ 4 - 51 ^ 4) := by decide

/-- The left-handed trefoil at `A = 2`. -/
theorem bracketMod_trefoilLeft :
    (bracketMod Example.trefoilLeft).1 = (-2 ^ 2 - 51 ^ 2) * (2 ^ 7 - 2 ^ 3 - 51 ^ 5) := by decide

/-- The bracket is not invariant under the first Reidemeister move. -/
theorem kauffmanBracket_kink_ne_unknot :
    kauffmanBracket Example.kink ≠ kauffmanBracket Example.unknot := by
  intro h
  have h2 := congrArg (fun p => (eval₂ (Int.castRingHom (ZMod 101)) two) p) h
  simp only [eval₂_kauffmanBracket] at h2
  revert h2
  decide

/-- The bracket tells the two trefoils apart. -/
theorem kauffmanBracket_trefoilLeft_ne_trefoilRight :
    kauffmanBracket Example.trefoilLeft ≠ kauffmanBracket Example.trefoilRight := by
  intro h
  have h2 := congrArg (fun p => (eval₂ (Int.castRingHom (ZMod 101)) two) p) h
  simp only [eval₂_kauffmanBracket] at h2
  revert h2
  decide

/-! ### The rule at a crossing -/

/-- The state sum at a crossing: at a unit `A` of a commutative ring, the state sum of a diagram
is `A` times that of the diagram with the crossing `c` replaced by its `A`-smoothing plus `A⁻¹`
times that of the diagram with `c` replaced by its `B`-smoothing. -/
theorem bracketAt_resolve {R : Type*} [CommRing R] (A : Rˣ) (D : PD) (c : D.Crossing) :
    bracketAt A D = (A : R) * bracketAt A (D.resolve c false) +
      ((A⁻¹ : Rˣ) : R) * bracketAt A (D.resolve c true) :=
  StateSum.sum_bracket_expand (A : R) ((A⁻¹ : Rˣ) : R)
    (fun k => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ k) (PD.skip_injective c) (PD.skip_ne c)
    (fun i hi => ⟨PD.unskip c i hi, PD.skip_unskip c i hi⟩) D.numCircles
    (D.resolve c false).numCircles (D.resolve c true).numCircles
    (fun s hs => (PD.numCircles_resolve_of_eq D c _ s hs).symm)
    (fun s hs => (PD.numCircles_resolve_of_eq D c _ s hs).symm)

/-- The rule that defines the bracket: at every crossing `c` of every diagram,
`⟨D⟩ = A ⟨D_A⟩ + A⁻¹ ⟨D_B⟩`, where `D_A` and `D_B` are the diagram with `c` replaced by its
`A`-smoothing and by its `B`-smoothing. -/
theorem kauffmanBracket_resolve (D : PD) (c : D.Crossing) :
    kauffmanBracket D = T 1 * kauffmanBracket (D.resolve c false) +
      T (-1) * kauffmanBracket (D.resolve c true) := by
  have h := bracketAt_resolve (isUnit_T (R := ℤ) 1).unit D c
  rw [inv_unit_T] at h
  exact h

/-! ### The Reidemeister moves -/

/-- The first Reidemeister move: a curl with a positive crossing multiplies the bracket by
`-A ^ 3`. -/
theorem kauffmanBracket_of_addsCurl_true {D D' : PD} (h : PD.AddsCurl true D D') :
    kauffmanBracket D' = -T 3 * kauffmanBracket D := by
  unfold kauffmanBracket bracketAt
  rw [bracketSum_eq_stateSum, bracketSum_eq_stateSum]
  exact stateSum_of_addsCurl_true h

/-- The first Reidemeister move: a curl with a negative crossing multiplies the bracket by
`-A ^ (-3)`. -/
theorem kauffmanBracket_of_addsCurl_false {D D' : PD} (h : PD.AddsCurl false D D') :
    kauffmanBracket D' = -T (-3) * kauffmanBracket D := by
  unfold kauffmanBracket bracketAt
  rw [bracketSum_eq_stateSum, bracketSum_eq_stateSum]
  exact stateSum_of_addsCurl_false h

/-- The second Reidemeister move does not change the bracket. -/
theorem kauffmanBracket_of_isOmega2 {D D' : PD} (h : D.IsOmega2 D') :
    kauffmanBracket D' = kauffmanBracket D := by
  unfold kauffmanBracket bracketAt
  rw [bracketSum_eq_stateSum, bracketSum_eq_stateSum]
  exact stateSum_of_isOmega2 h

/-- The third Reidemeister move does not change the bracket. -/
theorem kauffmanBracket_of_isOmega3 {D D' : PD} (h : D.IsOmega3 D') :
    kauffmanBracket D' = kauffmanBracket D := by
  unfold kauffmanBracket bracketAt
  rw [bracketSum_eq_stateSum, bracketSum_eq_stateSum]
  exact stateSum_of_isOmega3 h

/-- The bracket is an invariant of framed links: it does not change under relabellings, the
second and the third Reidemeister move, and the framed first move, which adds two curls of
opposite signs. -/
theorem kauffmanBracket_of_framedReidemeisterEquivalent {D D' : PD}
    (h : D.FramedReidemeisterEquivalent D') : kauffmanBracket D' = kauffmanBracket D := by
  unfold kauffmanBracket bracketAt
  rw [bracketSum_eq_stateSum, bracketSum_eq_stateSum]
  exact stateSum_of_framedReidemeisterEquivalent h

/-- The same for the state sum at a unit of any commutative ring. -/
theorem bracketAt_of_framedReidemeisterEquivalent {R : Type*} [CommRing R] (A : Rˣ) {D D' : PD}
    (h : D.FramedReidemeisterEquivalent D') : bracketAt A D' = bracketAt A D :=
  bracketSum_of_framedReidemeisterEquivalent A h

/-- The diagram `kink` is the round circle with a positive curl and `kinkNeg` the round circle
with a negative curl, so that their brackets are `-A ^ 3` and `-A ^ (-3)` times that of the
circle. -/
theorem kauffmanBracket_kink_of_addsCurl :
    PD.AddsCurl true Example.unknot Example.kink ∧
      PD.AddsCurl false Example.unknot Example.kinkNeg ∧
      kauffmanBracket Example.kink = -T 3 * kauffmanBracket Example.unknot ∧
      kauffmanBracket Example.kinkNeg = -T (-3) * kauffmanBracket Example.unknot := by
  have h1 : PD.AddsCurl true Example.unknot Example.kink :=
    ⟨((0 : Fin 1), 0), by decide, by decide, fun x => x.elim0, fun _ => 0, by decide,
      fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩
  have h2 : PD.AddsCurl false Example.unknot Example.kinkNeg :=
    ⟨((0 : Fin 1), 0), by decide, by decide, fun x => x.elim0, fun _ => 0, by decide,
      fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩
  exact ⟨h1, h2, kauffmanBracket_of_addsCurl_true h1, kauffmanBracket_of_addsCurl_false h2⟩

/-- An instance of the second move: pushing one arc of the round circle over another gives the
diagram `twoCrossingUnknot`, and the two brackets, each computed from its own states, agree. -/
theorem kauffmanBracket_of_addsBigon_unknot :
    PD.AddsBigon Example.unknot Example.twoCrossingUnknot ∧
      kauffmanBracket Example.twoCrossingUnknot = kauffmanBracket Example.unknot :=
  ⟨by decide, kauffmanBracket_twoCrossingUnknot.trans kauffmanBracket_unknot.symm⟩

theorem profile_trefoilChanged : profile Example.trefoilChanged =
    {(0, 2), (1, 1), (1, 1), (1, 3), (2, 2), (2, 2), (2, 2), (3, 1)} := by decide

theorem profile_threeCurls : profile Example.threeCurls =
    {(0, 2), (1, 1), (1, 3), (1, 3), (2, 2), (2, 2), (2, 4), (3, 3)} := by decide

/-- An instance of the third move: moving a strand of the diagram `trefoilChanged` of the unknot
across the crossing of the other two gives the triangle with three curls `threeCurls`, and both
diagrams have the bracket `-A ^ (-3) * δ`, each computed from its own states. -/
theorem kauffmanBracket_of_isOmega3_trefoilChanged :
    Example.trefoilChanged.IsOmega3 Example.threeCurls ∧
      kauffmanBracket Example.trefoilChanged = -T (-3) * (-T 2 - T (-2)) ∧
      kauffmanBracket Example.threeCurls = -T (-3) * (-T 2 - T (-2)) := by
  refine ⟨Or.inl ⟨((2 : Fin 3), 1), ((1 : Fin 3), 1), ((0 : Fin 3), 1), by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, rfl, Equiv.refl _, fun _ => 0,
    by decide, by decide⟩, ?_, ?_⟩
  · rw [kauffmanBracket_eq_profile _ 3 rfl, profile_trefoilChanged]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      mul_neg, ← T_add, mul_one, neg_neg, T_zero]
    abel
  · rw [kauffmanBracket_eq_profile _ 3 rfl, profile_threeCurls]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      mul_neg, ← T_add, mul_one, neg_neg, T_zero]
    abel

/-! ### The handedness of the examples -/

/-- The direction bits of the four darts of every crossing, from the bits of the darts `0`
and `1`. -/
def outOf {n : ℕ} (g : Fin n → Bool × Bool) (d : Fin n × ZMod 4) : Bool :=
  if d.2 = 0 then (g d.1).1 else if d.2 = 1 then (g d.1).2 else
    if d.2 = 2 then !(g d.1).1 else !(g d.1).2

/-- An orientation is determined by its direction bits at the darts `0` and `1` of every
crossing. -/
theorem out_eq_outOf (D : PD) (o : D.Orientation) :
    o.out = outOf fun c => (o.out (c, 0), o.out (c, 1)) := by
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  funext ⟨c, i⟩
  rcases h4 i with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact o.out_opp (c, 0)
  · exact o.out_opp (c, 1)

/-- The writhe of an oriented diagram, from the direction bits of the darts `0` and `1` of every
crossing: what holds for the sum of the signs for all consistent choices of these bits holds for
the writhe of every orientation. -/
theorem writhe_of_table (D : PD) (P : ℤ → Prop)
    (key : ∀ g : D.Crossing → Bool × Bool, (∀ d, outOf g (D.edge d) = !outOf g d) →
      P (∑ c, if (((g c).1 == (g c).2) != D.oddOver c) = true then (1 : ℤ) else -1))
    (o : D.Orientation) : P (D.writhe o) := by
  have h := o.out_edge
  rw [out_eq_outOf] at h
  exact key _ h

set_option maxRecDepth 1000000 in
/-- The diagram `kink` has writhe `1`, whichever way it is oriented. -/
theorem writhe_kink (o : Example.kink.Orientation) : Example.kink.writhe o = 1 :=
  writhe_of_table Example.kink (· = 1) (by decide) o

set_option maxRecDepth 1000000 in
/-- The diagram `kinkNeg` has writhe `-1`, whichever way it is oriented. -/
theorem writhe_kinkNeg (o : Example.kinkNeg.Orientation) : Example.kinkNeg.writhe o = -1 :=
  writhe_of_table Example.kinkNeg (· = -1) (by decide) o

set_option maxRecDepth 1000000 in
/-- The diagram `trefoilRight` has writhe `3`, whichever way it is oriented. -/
theorem writhe_trefoilRight (o : Example.trefoilRight.Orientation) :
    Example.trefoilRight.writhe o = 3 :=
  writhe_of_table Example.trefoilRight (· = 3) (by decide) o

set_option maxRecDepth 1000000 in
/-- The diagram `trefoilLeft` has writhe `-3`, whichever way it is oriented. -/
theorem writhe_trefoilLeft (o : Example.trefoilLeft.Orientation) :
    Example.trefoilLeft.writhe o = -3 :=
  writhe_of_table Example.trefoilLeft (· = -3) (by decide) o

/-- The trefoil diagram of writhe `3` has bracket `δ * (A ^ (-7) - A ^ (-3) - A ^ 5)`. -/
theorem kauffmanBracket_of_writhe_three (o : Example.trefoilRight.Orientation) :
    Example.trefoilRight.writhe o = 3 ∧
      kauffmanBracket Example.trefoilRight = (-T 2 - T (-2)) * (T (-7) - T (-3) - T 5) :=
  ⟨writhe_trefoilRight o, kauffmanBracket_trefoilRight⟩

/-- The trefoil diagram of writhe `-3` has bracket `δ * (A ^ 7 - A ^ 3 - A ^ (-5))`. -/
theorem kauffmanBracket_of_writhe_neg_three (o : Example.trefoilLeft.Orientation) :
    Example.trefoilLeft.writhe o = -3 ∧
      kauffmanBracket Example.trefoilLeft = (-T 2 - T (-2)) * (T 7 - T 3 - T (-5)) :=
  ⟨writhe_trefoilLeft o, kauffmanBracket_trefoilLeft⟩

/-- The first Reidemeister move and the writhe: for the diagram `D` of the unknot with one
positive crossing, of writhe `w = 1`, the product `(-A ^ 3) ^ (-w) * ⟨D⟩` is the bracket of the
round circle. -/
theorem neg_T_three_zpow_mul_kauffmanBracket_kink (o : Example.kink.Orientation) :
    (-1) ^ (Example.kink.writhe o).natAbs * T (-3 * Example.kink.writhe o) *
      kauffmanBracket Example.kink = kauffmanBracket Example.unknot := by
  rw [writhe_kink o, kauffmanBracket_kink, kauffmanBracket_unknot]
  norm_num only [Int.natAbs_one, pow_one, neg_mul, mul_neg, neg_neg, one_mul, ← mul_assoc,
    ← T_add, T_zero, Int.reduceMul, Int.reduceNeg, Int.reduceAdd]

/-- The same for the diagram of the unknot with one negative crossing, of writhe `w = -1`. -/
theorem neg_T_three_zpow_mul_kauffmanBracket_kinkNeg (o : Example.kinkNeg.Orientation) :
    (-1) ^ (Example.kinkNeg.writhe o).natAbs * T (-3 * Example.kinkNeg.writhe o) *
      kauffmanBracket Example.kinkNeg = kauffmanBracket Example.unknot := by
  rw [writhe_kinkNeg o, kauffmanBracket_kinkNeg, kauffmanBracket_unknot]
  norm_num only [Int.natAbs_neg, Int.natAbs_one, pow_one, neg_mul, mul_neg, neg_neg, one_mul,
    ← mul_assoc, ← T_add, T_zero, Int.reduceMul, Int.reduceNeg, Int.reduceAdd]

end KauffmanBracketSanity

end LinkPoly
