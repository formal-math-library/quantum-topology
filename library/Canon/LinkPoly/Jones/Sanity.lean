/-
Tests of the Jones polynomial.
-/
import Canon.LinkPoly.Jones
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.Diagram.Witnesses.SkeinTriples
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.LinkPoly.JonesMoves
import Canon.Lemmas.LinkPoly.JonesParity
import Canon.Lemmas.Diagram.ResolveStateSum
import Canon.Lemmas.Diagram.Iso

/-!
# Tests of the Jones polynomial

* Its relation to the Kauffman bracket, which is how the sources define it: with `A ^ (-2)`
  substituted for `t ^ (1 / 2)` and multiplied by `δ`, it is `(-A ^ 3) ^ (-w)` times the bracket.
* The skein relation `t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)` for every skein
  triple of oriented diagrams, the value `1` on the round circle, and invariance under the
  oriented Reidemeister moves.
* General properties: it does not change when all components are reversed, it does not depend on
  the labelling of the code, the mirror image has the polynomial with `t` and `t⁻¹` exchanged, a
  further circle multiplies it by `-t ^ (1 / 2) - t ^ (-1 / 2)`, it specialises to the state
  sum at any unit of any commutative ring, and on a planar diagram of a knot it is a Laurent
  polynomial in `t`.
* Its values on the standard diagrams, each stated with the writhe and for every orientation of
  the diagram: `1` on three diagrams of the unknot, the two-component unlink, the Hopf link with
  crossings of either sign, the two trefoils and the figure-eight knot; and the skein triples at
  a crossing of the kink, of the Hopf link and of the trefoil, with the values of their three
  diagrams.
* What it tells apart: the trefoils from each other and from the unknot, and the two oriented
  Hopf links.
-/

namespace LinkPoly

namespace JonesSanity

open Diagram LaurentPolynomial

/-! ### General properties -/

/-- The Jones polynomial as a sum of monomials in `t ^ (1 / 2)`. -/
theorem jones_eq_sum (D : PD) (o : D.Orientation) :
    jones D o = (-1) ^ D.numCrossings *
      T (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
      ∑ s : D.State, T ((Finset.univ.filter fun c => s c = true).card : ℤ) *
        (-T 1 - T (-1)) ^ (D.numCircles s - 1) := by
  rw [jones, jonesAt, KauffmanBracketSanity.inv_unit_T, IsUnit.unit_spec]
  simp only [T_pow, mul_one]
  rw [mul_assoc ((-1) ^ _), ← T_add]
  congr 3
  push_cast
  ring

/-- The state sum at a unit of a commutative ring is carried along ring homomorphisms. -/
theorem map_jonesAt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Rˣ) (D : PD)
    (o : D.Orientation) : f (jonesAt x D o) = jonesAt (Units.map (f : R →* S) x) D o := by
  simp only [jonesAt, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, Units.coe_map,
    MonoidHom.coe_coe, ← map_inv]

/-- Substituting a unit `x` of a commutative ring for `t ^ (1 / 2)` in the Jones polynomial
gives the state sum at `x`. -/
theorem eval₂_jones {S : Type*} [CommRing S] (x : Sˣ) (D : PD) (o : D.Orientation) :
    eval₂ (Int.castRingHom S) x (jones D o) = jonesAt x D o := by
  rw [jones, map_jonesAt]
  congr 1
  ext
  simp

/-- The Jones polynomial from the Kauffman bracket: for an oriented diagram `D` with a crossing
or a loop and with writhe `w`, substituting `A ^ (-2)` for `t ^ (1 / 2)` and multiplying by
`δ = -A ^ 2 - A ^ (-2)` gives `(-A ^ 3) ^ (-w) * ⟨D⟩`. -/
theorem delta_mul_jones (D : PD) (o : D.Orientation) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) =
      (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) * kauffmanBracket D :=
  delta_mul_eval₂_jonesSum D o h

/-- The Jones polynomial depends on the orientation only through the signs of the crossings. -/
theorem jones_congr (D : PD) (o o' : D.Orientation) (h : ∀ c, D.sign o' c = D.sign o c) :
    jones D o' = jones D o := by
  unfold jones jonesAt
  simp only [h]

/-- Reversing all components does not change the Jones polynomial. -/
theorem jones_reverse (D : PD) (o o' : D.Orientation) (h : ∀ d, o'.out d = !o.out d) :
    jones D o' = jones D o := by
  refine jones_congr D o o' fun c => ?_
  unfold PD.sign
  rw [h, h]
  cases o.out (c, 0) <;> cases o.out (c, 1) <;> rfl

/-- A relabelling of the code that carries the orientation along does not change the Jones
polynomial. -/
theorem jones_mapOrientation {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) (o : D.Orientation) :
    jones D' (h.mapOrientation o) = jones D o := by
  unfold jones jonesAt
  have hn : (-1 : ℤ[T;T⁻¹]) ^ D'.numCrossings = (-1) ^ D.numCrossings := by
    rw [h.numCrossings_eq]
  rw [h.card_filter_sign o 1, h.card_filter_sign o (-1), hn]
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun s => ?_
  have hs : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) s = fun c => s (e c) := by
    funext c
    simp [Equiv.arrowCongr]
  rw [hs, h.card_filter_state s true, h.numCircles_eq s]

/-- If two codes differ by a relabelling, every orientation of the first corresponds to an
orientation of the second with the same writhe and the same Jones polynomial. -/
theorem exists_jones_eq_of_iso {D D' : PD} (h : D.Iso D') (o : D.Orientation) :
    ∃ o' : D'.Orientation, D'.writhe o' = D.writhe o ∧ jones D' o' = jones D o := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff D D').1 h
  exact ⟨h.mapOrientation o, h.writhe_mapOrientation o, jones_mapOrientation h o⟩

/-- In the mirror image every crossing has the opposite sign. -/
theorem sign_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : ∀ d, o'.out d = o.out d) (c : D.Crossing) : D.mirror.sign o' c = -D.sign o c := by
  have hb : ∀ x b : Bool, (if (x != !b) = true then (1 : ℤ) else -1) =
      -(if (x != b) = true then (1 : ℤ) else -1) := by decide
  show (if ((o'.out (c, 0) == o'.out (c, 1)) != !D.isOver (c, 1)) = true then (1 : ℤ) else -1) =
    -(if ((o.out (c, 0) == o.out (c, 1)) != D.isOver (c, 1)) = true then (1 : ℤ) else -1)
  rw [h, h, hb]
  rfl

/-- The mirror image has as many crossings of sign `ε` as the diagram has of sign `-ε`. -/
theorem card_sign_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : ∀ d, o'.out d = o.out d) (ε : ℤ) :
    (Finset.univ.filter fun c => D.mirror.sign o' c = ε).card =
      (Finset.univ.filter fun c => D.sign o c = -ε).card := by
  have key : (Finset.univ.filter fun c : D.Crossing => -D.sign o c = ε) =
      Finset.univ.filter fun c => D.sign o c = -ε := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro hc <;> omega
  rw [← key]
  exact congrArg Finset.card (Finset.filter_congr fun c _ => by rw [sign_mirror D o o' h c])

/-- The Jones polynomial of the mirror image, with the same directions of the strands, is the
Jones polynomial with `t` and `t⁻¹` exchanged. -/
theorem jones_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : ∀ d, o'.out d = o.out d) : jones D.mirror o' = invert (jones D o) := by
  have hsum : ∑ s : D.mirror.State, (T ((Finset.univ.filter fun c => s c = true).card : ℤ) :
        ℤ[T;T⁻¹]) * (-T 1 - T (-1)) ^ (D.mirror.numCircles s - 1) =
      ∑ s : D.State, T ((Finset.univ.filter fun c => s c = true).card : ℤ) *
        (-T 1 - T (-1)) ^ (D.numCircles (fun c => !s c) - 1) :=
    Fintype.sum_equiv (Equiv.refl _) _ _ fun s => by
      rw [KauffmanBracketSanity.numCircles_mirror D s]
      rfl
  have hd : invert (-T 1 - T (-1) : ℤ[T;T⁻¹]) = -T 1 - T (-1) := by
    rw [map_sub, map_neg, invert_T, invert_T, neg_neg]
    abel
  have hn1 : (-1 : ℤ[T;T⁻¹]) ^ D.mirror.numCrossings = (-1) ^ D.numCrossings := rfl
  rw [jones_eq_sum, card_sign_mirror D o o' h 1, card_sign_mirror D o o' h (-1), neg_neg, hsum,
    hn1, jones_eq_sum, map_mul, map_mul, map_pow, map_neg, map_one, invert_T, map_sum, mul_assoc,
    mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Eq.trans ?_ (KauffmanBracketSanity.sum_not D _)
  refine Finset.sum_congr rfl fun s _ => ?_
  have h3 : (Finset.univ.filter fun c : D.Crossing => (!s c) = true) =
      Finset.univ.filter fun c => s c = false := by
    ext c
    simp
  have hn : ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
      (Finset.univ.filter fun c => D.sign o c = -1).card = D.numCrossings := by
    exact_mod_cast card_pos_add_card_neg D o
  have ha : ((Finset.univ.filter fun c => s c = false).card : ℤ) +
      (Finset.univ.filter fun c => s c = true).card = D.numCrossings := by
    exact_mod_cast card_false_add_card_true D s
  rw [map_mul, map_pow, hd, invert_T, h3, ← mul_assoc, ← mul_assoc, ← T_add, ← T_add]
  congr 2
  linarith

/-- A further component without crossings multiplies the Jones polynomial of a nonempty diagram
by `-t ^ (1 / 2) - t ^ (-1 / 2)`. -/
theorem jones_addLoop (D : PD) (hD : 0 < D.numCrossings ∨ 0 < D.loops) (o : D.Orientation)
    (o' : D.addLoop.Orientation) (h : ∀ d, o'.out d = o.out d) :
    jones D.addLoop o' = (-T 1 - T (-1)) * jones D o := by
  revert o'
  unfold PD.addLoop
  intro o' h
  have hs : ∀ c, PD.sign { D with loops := D.loops + 1 } o' c = D.sign o c := by
    intro c
    show (if ((o'.out (c, 0) == o'.out (c, 1)) != D.isOver (c, 1)) = true then (1 : ℤ) else -1) =
      (if ((o.out (c, 0) == o.out (c, 1)) != D.isOver (c, 1)) = true then (1 : ℤ) else -1)
    rw [h, h]
  have hm : jones { D with loops := D.loops + 1 } o' = (-1) ^ D.numCrossings *
      T (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
      ∑ s : D.State, T ((Finset.univ.filter fun c => s c = true).card : ℤ) *
        (-T 1 - T (-1)) ^ (D.numCircles s + 1 - 1) := by
    rw [jones_eq_sum]
    simp only [hs]
    rfl
  rw [hm, jones_eq_sum, mul_comm (-T 1 - T (-1)), mul_assoc _ _ (-T 1 - T (-1)), Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := one_le_numCircles D hD s
  have e : D.numCircles s + 1 - 1 = (D.numCircles s - 1) + 1 := by omega
  rw [e, pow_succ, mul_assoc]

/-- The skein relation: for every skein triple `(L₊, L₋, L₀)` of oriented diagrams,
`t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)`. -/
theorem jones_skein {P M Z : Σ D : PD, D.Orientation} (h : PD.IsSkeinTriple P M Z) :
    T (-2) * jones P.1 P.2 - T 2 * jones M.1 M.2 = (T 1 - T (-1)) * jones Z.1 Z.2 := by
  have h1 : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 = T (-2) := by
    rw [KauffmanBracketSanity.inv_unit_T, T_pow]
    rfl
  have h2 : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 = T 2 := by
    rw [IsUnit.unit_spec, T_pow]
    rfl
  have h3 : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
      (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 - T (-1) := by
    rw [KauffmanBracketSanity.inv_unit_T, IsUnit.unit_spec]
  rw [← h1, ← h2, ← h3]
  exact jonesSum_skein (isUnit_T (R := ℤ) 1).unit h

/-- The Jones polynomial is an invariant of oriented links: oriented diagrams that are joined by
a sequence of relabellings and oriented Reidemeister moves, of any kinds, have the same Jones
polynomial. -/
theorem jones_eq_of_orientedReidemeisterEquivalent
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)} {X Y : Σ D : PD, D.Orientation}
    (h : PD.OrientedReidemeisterEquivalent S X Y) : jones X.1 X.2 = jones Y.1 Y.2 :=
  jonesSum_eq_of_orientedReidemeisterEquivalent _ h

/-- One oriented Reidemeister move, of any kind, does not change the Jones polynomial. -/
theorem jones_eq_of_isOrientedMove {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (h : PD.IsOrientedMove τ X Y) :
    jones X.1 X.2 = jones Y.1 Y.2 :=
  jonesSum_eq_of_isOrientedMove _ h

/-- A diagram without crossings, made of `k` disjoint circles, has Jones polynomial
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (k - 1)`. -/
theorem jones_of_numCrossings_eq_zero (D : PD) (o : D.Orientation) (h0 : D.numCrossings = 0) :
    jones D o = (-T 1 - T (-1)) ^ (D.loops - 1) := by
  have h3 : -(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
      (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T 1 - T (-1) := by
    rw [KauffmanBracketSanity.inv_unit_T, IsUnit.unit_spec]
  rw [← h3]
  exact jonesSum_of_crossingless (isUnit_T (R := ℤ) 1).unit D o h0

/-- The Jones polynomial of a planar diagram of a knot has no odd powers of `t ^ (1 / 2)`. -/
theorem jones_coeff_eq_zero_of_odd {D : PD} (h : D.IsPlanar) (hk : D.numComponentsB = 1)
    (o : D.Orientation) (j : ℤ) (hj : Odd j) : (jones D o).coeff j = 0 :=
  jonesSum_coeff_eq_zero_of_odd h hk o j hj

/-- The Jones polynomial of a planar diagram of a knot is a Laurent polynomial in `t`: it is
obtained from a Laurent polynomial `W` by substituting `T ^ 2` for the variable. -/
theorem exists_eval₂_eq_jones {D : PD} (h : D.IsPlanar) (hk : D.numComponentsB = 1)
    (o : D.Orientation) :
    ∃ W : ℤ[T;T⁻¹], eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 2).unit W = jones D o :=
  exists_eval₂_eq_jonesSum h hk o

/-- In the Jones polynomial of a planar diagram with `k ≥ 1` components only the powers of
`t ^ (1 / 2)` with the parity of `k - 1` occur. -/
theorem jones_coeff_eq_zero {D : PD} (h : D.IsPlanar) (hk : 0 < D.numComponentsB)
    (o : D.Orientation) (j : ℤ) (hj : Even (j + D.numComponentsB)) : (jones D o).coeff j = 0 :=
  jonesSum_coeff_eq_zero h hk o j hj

/-- The state sum of a planar diagram with `k ≥ 1` components at `-x` is `(-1) ^ (k - 1)` times
the state sum at `x`. -/
theorem jonesAt_neg {R : Type*} [CommRing R] (x : Rˣ) {D : PD} (h : D.IsPlanar)
    (hk : 0 < D.numComponentsB) (o : D.Orientation) :
    jonesAt (-x) D o = (-1) ^ (D.numComponentsB - 1) * jonesAt x D o :=
  jonesSum_neg x h hk o

/-! ### Values on the standard diagrams -/

/-- The Jones polynomial of an oriented diagram with `p + m` crossings and writhe `p - m`, from
the list of the states of the diagram: it depends on the orientation only through the writhe. -/
theorem jones_eq_profile (D : PD) (o : D.Orientation) (p m : ℕ) (hn : D.numCrossings = p + m)
    (hw : D.writhe o = (p : ℤ) - m) :
    jones D o = (-1) ^ (p + m) * T ((p : ℤ) - 2 * m) *
      ((KauffmanBracketSanity.profile D).map fun q : ℕ × ℕ =>
        (T (q.1 : ℤ) : ℤ[T;T⁻¹]) * (-T 1 - T (-1)) ^ (q.2 - 1)).sum := by
  have h1 := writhe_eq_sub D o
  have h2 := card_pos_add_card_neg D o
  have hp : (Finset.univ.filter fun c => D.sign o c = 1).card = p := by omega
  have hm : (Finset.univ.filter fun c => D.sign o c = -1).card = m := by omega
  have hn' : (-1 : ℤ[T;T⁻¹]) ^ D.numCrossings = (-1) ^ (p + m) := by rw [hn]
  rw [jones_eq_sum, hp, hm, hn', KauffmanBracketSanity.profile, Multiset.map_map]
  rfl

/-- The diagram of `k + 1` disjoint circles has Jones polynomial
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ k`, whatever the directions of the circles. -/
theorem jones_unlink (k : ℕ) (o : (Example.unlink (k + 1)).Orientation) :
    jones (Example.unlink (k + 1)) o = (-T 1 - T (-1)) ^ k := by
  have : IsEmpty (Example.unlink (k + 1)).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have hc : ∀ s : (Example.unlink (k + 1)).State,
      (Example.unlink (k + 1)).numCircles s = k + 1 := by
    intro s
    show numCycles _ / 2 + (k + 1) = k + 1
    rw [KauffmanBracketSanity.numCycles_of_isEmpty]
    simp
  have : Unique (Example.unlink (k + 1)).State := Pi.uniqueOfIsEmpty _
  have hn : (-1 : ℤ[T;T⁻¹]) ^ (Example.unlink (k + 1)).numCrossings = 1 := pow_zero _
  rw [jones_eq_sum, Fintype.sum_unique, hc, hn]
  simp

/-- The round circle has Jones polynomial `1`. -/
theorem jones_unknot (o : Example.unknot.Orientation) : jones Example.unknot o = 1 :=
  (jones_unlink 0 o).trans (pow_zero _)

/-- The two-component unlink has Jones polynomial `-t ^ (1 / 2) - t ^ (-1 / 2)`. -/
theorem jones_unlink_two (o : (Example.unlink 2).Orientation) :
    jones (Example.unlink 2) o = -T 1 - T (-1) :=
  (jones_unlink 1 o).trans (pow_one _)

/-- The empty diagram is given the Jones polynomial `1`. -/
theorem jones_empty (o : Example.empty.Orientation) : jones Example.empty o = 1 := by
  have : IsEmpty Example.empty.Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have hc : ∀ s : Example.empty.State, Example.empty.numCircles s = 0 := by
    intro s
    show numCycles _ / 2 + 0 = 0
    rw [KauffmanBracketSanity.numCycles_of_isEmpty]
  have : Unique Example.empty.State := Pi.uniqueOfIsEmpty _
  have hn : (-1 : ℤ[T;T⁻¹]) ^ Example.empty.numCrossings = 1 := pow_zero _
  rw [jones_eq_sum, Fintype.sum_unique, hc, hn]
  simp

set_option maxRecDepth 1000000 in
/-- The diagram `twoCrossingUnknot` has writhe `0`, whichever way it is oriented. -/
theorem writhe_twoCrossingUnknot (o : Example.twoCrossingUnknot.Orientation) :
    Example.twoCrossingUnknot.writhe o = 0 :=
  KauffmanBracketSanity.writhe_of_table Example.twoCrossingUnknot (· = 0) (by decide) o

set_option maxRecDepth 1000000 in
/-- The Hopf link diagram has writhe `2` or `-2`, according to its orientation. -/
theorem writhe_hopf (o : Example.hopf.Orientation) :
    Example.hopf.writhe o = 2 ∨ Example.hopf.writhe o = -2 :=
  KauffmanBracketSanity.writhe_of_table Example.hopf (fun w => w = 2 ∨ w = -2) (by decide) o

set_option maxRecDepth 1000000 in
/-- The diagram `figureEight` has writhe `0`, whichever way it is oriented. -/
theorem writhe_figureEight (o : Example.figureEight.Orientation) :
    Example.figureEight.writhe o = 0 :=
  KauffmanBracketSanity.writhe_of_table Example.figureEight (· = 0) (by decide) o

/-- The diagram of the unknot with one crossing of writhe `1` has Jones polynomial `1`, for every
orientation. -/
theorem jones_kink (o : Example.kink.Orientation) :
    Example.kink.writhe o = 1 ∧ jones Example.kink o = 1 := by
  have hw := KauffmanBracketSanity.writhe_kink o
  refine ⟨hw, ?_⟩
  rw [jones_eq_profile _ o 1 0 rfl (by rw [hw]; rfl), KauffmanBracketSanity.profile_kink]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The diagram of the unknot with one crossing of writhe `-1` has Jones polynomial `1`, for every
orientation. -/
theorem jones_kinkNeg (o : Example.kinkNeg.Orientation) :
    Example.kinkNeg.writhe o = -1 ∧ jones Example.kinkNeg o = 1 := by
  have hw := KauffmanBracketSanity.writhe_kinkNeg o
  refine ⟨hw, ?_⟩
  rw [jones_eq_profile _ o 0 1 rfl (by rw [hw]; rfl), KauffmanBracketSanity.profile_kinkNeg]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The diagram of the unknot with two crossings has writhe `0` and Jones polynomial `1`, for every
orientation. -/
theorem jones_twoCrossingUnknot (o : Example.twoCrossingUnknot.Orientation) :
    Example.twoCrossingUnknot.writhe o = 0 ∧ jones Example.twoCrossingUnknot o = 1 := by
  have hw := writhe_twoCrossingUnknot o
  refine ⟨hw, ?_⟩
  rw [jones_eq_profile _ o 1 1 rfl (by rw [hw]; rfl),
    KauffmanBracketSanity.profile_twoCrossingUnknot]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The Hopf link diagram, for every orientation: either both crossings are positive and the
Jones polynomial is `-t ^ (1 / 2) - t ^ (5 / 2)`, or both are negative and it is
`-t ^ (-5 / 2) - t ^ (-1 / 2)`. -/
theorem jones_hopf (o : Example.hopf.Orientation) :
    (Example.hopf.writhe o = 2 ∧ jones Example.hopf o = -T 1 - T 5) ∨
      (Example.hopf.writhe o = -2 ∧ jones Example.hopf o = -T (-5) - T (-1)) := by
  rcases writhe_hopf o with hw | hw
  · refine Or.inl ⟨hw, ?_⟩
    rw [jones_eq_profile _ o 2 0 rfl (by rw [hw]; rfl), KauffmanBracketSanity.profile_hopf]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      mul_neg, ← T_add, mul_one, neg_neg, T_zero]
    abel
  · refine Or.inr ⟨hw, ?_⟩
    rw [jones_eq_profile _ o 0 2 rfl (by rw [hw]; rfl), KauffmanBracketSanity.profile_hopf]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      mul_neg, ← T_add, mul_one, neg_neg, T_zero]
    abel

/-- The Hopf link with positive crossings: writhe `2` and `-t ^ (1 / 2) - t ^ (5 / 2)`. -/
theorem jones_hopfPositive :
    Example.hopf.writhe Example.hopfOrientation = 2 ∧
      jones Example.hopf Example.hopfOrientation = -T 1 - T 5 := by
  have hw : Example.hopf.writhe Example.hopfOrientation = 2 := by decide
  rcases jones_hopf Example.hopfOrientation with h | h
  · exact h
  · omega

/-- The Hopf link with negative crossings: writhe `-2` and `-t ^ (-5 / 2) - t ^ (-1 / 2)`. -/
theorem jones_hopfNegative :
    Example.hopf.writhe Example.hopfOrientationNeg = -2 ∧
      jones Example.hopf Example.hopfOrientationNeg = -T (-5) - T (-1) := by
  have hw : Example.hopf.writhe Example.hopfOrientationNeg = -2 := by decide
  rcases jones_hopf Example.hopfOrientationNeg with h | h
  · omega
  · exact h

/-- The left-handed trefoil, of writhe `-3`: `-t ^ (-4) + t ^ (-3) + t ^ (-1)`, for every
orientation. -/
theorem jones_trefoilLeft (o : Example.trefoilLeft.Orientation) :
    Example.trefoilLeft.writhe o = -3 ∧
      jones Example.trefoilLeft o = -T (-8) + T (-6) + T (-2) := by
  have hw := KauffmanBracketSanity.writhe_trefoilLeft o
  refine ⟨hw, ?_⟩
  rw [jones_eq_profile _ o 0 3 rfl (by rw [hw]; rfl), KauffmanBracketSanity.profile_trefoilLeft]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The right-handed trefoil, of writhe `3`: `t + t ^ 3 - t ^ 4`, for every orientation. -/
theorem jones_trefoilRight (o : Example.trefoilRight.Orientation) :
    Example.trefoilRight.writhe o = 3 ∧ jones Example.trefoilRight o = T 2 + T 6 - T 8 := by
  have hw := KauffmanBracketSanity.writhe_trefoilRight o
  refine ⟨hw, ?_⟩
  rw [jones_eq_profile _ o 3 0 rfl (by rw [hw]; rfl), KauffmanBracketSanity.profile_trefoilRight]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The figure-eight knot, of writhe `0`: `t ^ (-2) - t ^ (-1) + 1 - t + t ^ 2`, for every
orientation. -/
theorem jones_figureEight (o : Example.figureEight.Orientation) :
    Example.figureEight.writhe o = 0 ∧
      jones Example.figureEight o = T (-4) - T (-2) + 1 - T 2 + T 4 := by
  have hw := writhe_figureEight o
  refine ⟨hw, ?_⟩
  rw [jones_eq_profile _ o 2 2 rfl (by rw [hw]; rfl), KauffmanBracketSanity.profile_figureEight]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-! ### Skein triples of the standard diagrams

The three diagrams `L₊`, `L₋`, `L₀` at the first crossing of a diagram, with their Jones
polynomials; the values of `L₋` and `L₀` come from the Reidemeister moves that simplify them. -/

/-- The skein triple at the crossing of the diagram `kink`: `L₊` and `L₋` are diagrams of the
unknot and `L₀` is a diagram of two disjoint circles. -/
theorem jones_skeinTriple_kink :
    PD.IsSkeinTriple ⟨Example.kink, Example.kinkOrientation⟩
        ⟨Example.kink.crossingChange (0 : Fin 1),
          Example.kinkOrientation.crossingChange (0 : Fin 1)⟩
        ⟨Example.kink.resolve (0 : Fin 1) false, Example.kinkSmoothed⟩ ∧
      jones Example.kink Example.kinkOrientation = 1 ∧
      jones (Example.kink.crossingChange (0 : Fin 1))
        (Example.kinkOrientation.crossingChange (0 : Fin 1)) = 1 ∧
      jones (Example.kink.resolve (0 : Fin 1) false) Example.kinkSmoothed = -T 1 - T (-1) :=
  ⟨Example.isSkeinTriple_kink, (jones_kink _).2,
    (jones_eq_of_isOrientedMove
      (Example.isOrientedMove_unknot_kinkChanged fun _ => true)).symm.trans (jones_unknot _),
    (jones_of_numCrossings_eq_zero _ _ rfl).trans (pow_one _)⟩

/-- The skein triple at the first crossing of the Hopf link diagram with positive crossings:
`L₊` is the Hopf link, `L₋` a diagram of two unlinked circles, one pushed over the other, and
`L₀` a diagram of the unknot with one crossing. -/
theorem jones_skeinTriple_hopf :
    PD.IsSkeinTriple ⟨Example.hopf, Example.hopfOrientation⟩
        ⟨Example.hopf.crossingChange (0 : Fin 2),
          Example.hopfOrientation.crossingChange (0 : Fin 2)⟩
        ⟨Example.hopf.resolve (0 : Fin 2) false, Example.hopfSmoothed⟩ ∧
      jones Example.hopf Example.hopfOrientation = -T 1 - T 5 ∧
      jones (Example.hopf.crossingChange (0 : Fin 2))
        (Example.hopfOrientation.crossingChange (0 : Fin 2)) = -T 1 - T (-1) ∧
      jones (Example.hopf.resolve (0 : Fin 2) false) Example.hopfSmoothed = 1 :=
  ⟨Example.isSkeinTriple_hopf, jones_hopfPositive.2,
    (jones_eq_of_isOrientedMove
      (Example.isOrientedMove_unlink_hopfChanged fun _ => true)).symm.trans (jones_unlink_two _),
    (jones_eq_of_isOrientedMove
      (Example.isOrientedMove_unknot_hopfSmoothed fun _ => true)).symm.trans (jones_unknot _)⟩

/-- The skein triple at the first crossing of the right-handed trefoil diagram: `L₊` is the
trefoil, `L₋` a diagram of the unknot and `L₀` a diagram of the Hopf link with positive
crossings. -/
theorem jones_skeinTriple_trefoilRight :
    PD.IsSkeinTriple ⟨Example.trefoilRight, Example.trefoilRightOrientation⟩
        ⟨Example.trefoilRight.crossingChange (0 : Fin 3),
          Example.trefoilRightOrientation.crossingChange (0 : Fin 3)⟩
        ⟨Example.trefoilRight.resolve (0 : Fin 3) false, Example.trefoilRightSmoothed⟩ ∧
      jones Example.trefoilRight Example.trefoilRightOrientation = T 2 + T 6 - T 8 ∧
      jones (Example.trefoilRight.crossingChange (0 : Fin 3))
        (Example.trefoilRightOrientation.crossingChange (0 : Fin 3)) = 1 ∧
      jones (Example.trefoilRight.resolve (0 : Fin 3) false) Example.trefoilRightSmoothed =
        -T 1 - T 5 :=
  ⟨Example.isSkeinTriple_trefoilRight, (jones_trefoilRight _).2,
    (jones_eq_of_isOrientedMove Example.isOrientedMove_kink_trefoilRightChanged).symm.trans
      (jones_kink _).2,
    (jones_eq_of_orientedReidemeisterEquivalent (S := Set.univ)
      (X := ⟨Example.trefoilRight.resolve (0 : Fin 3) false, Example.trefoilRightSmoothed⟩)
      (Y := ⟨Example.hopf, Example.hopfOrientation⟩)
      (Relation.ReflTransGen.single (Or.inl Example.isoCarrying_trefoilRightSmoothed))).trans
      jones_hopfPositive.2⟩

/-- The values of the skein triple of the trefoil satisfy the skein relation, computed in the
ring of Laurent polynomials: `t⁻¹ (t + t ^ 3 - t ^ 4) - t = (t ^ (1 / 2) - t ^ (-1 / 2))
(-t ^ (1 / 2) - t ^ (5 / 2))`. -/
theorem jones_skein_trefoilRight :
    T (-2) * jones Example.trefoilRight Example.trefoilRightOrientation -
        T 2 * jones (Example.trefoilRight.crossingChange (0 : Fin 3))
          (Example.trefoilRightOrientation.crossingChange (0 : Fin 3)) =
      (T 1 - T (-1)) * (-T 1 - T 5) := by
  rw [jones_skeinTriple_trefoilRight.2.1, jones_skeinTriple_trefoilRight.2.2.1]
  norm_num only [one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero]
  abel

/-! ### Values at `t ^ (1 / 2) = 2` modulo `101`, and what the Jones polynomial tells apart -/

/-- The value of the Jones polynomial of an oriented diagram at `t ^ (1 / 2) = 2` in `ZMod 101`,
computed by the state sum. -/
def jonesMod (D : PD) (o : D.Orientation) :
    { v : ZMod 101 //
      eval₂ (Int.castRingHom (ZMod 101)) KauffmanBracketSanity.two (jones D o) = v } :=
  ⟨jonesAt KauffmanBracketSanity.two D o, eval₂_jones KauffmanBracketSanity.two D o⟩

/-- The unknot with one positive crossing at `t ^ (1 / 2) = 2`. -/
theorem jonesMod_kink : (jonesMod Example.kink Example.kinkOrientation).1 = 1 := by decide

/-- The unknot with one negative crossing at `t ^ (1 / 2) = 2`. -/
theorem jonesMod_kinkNeg : (jonesMod Example.kinkNeg Example.kinkNegOrientation).1 = 1 := by
  decide

/-- The Hopf link with positive crossings at `t ^ (1 / 2) = 2`: `-2 - 2 ^ 5`. -/
theorem jonesMod_hopfPositive :
    (jonesMod Example.hopf Example.hopfOrientation).1 = -2 - 2 ^ 5 := by
  decide

/-- The left-handed trefoil at `t ^ (1 / 2) = 2`: `-2 ^ (-8) + 2 ^ (-6) + 2 ^ (-2)`. -/
theorem jonesMod_trefoilLeft :
    (jonesMod Example.trefoilLeft Example.trefoilLeftOrientation).1 =
      -51 ^ 8 + 51 ^ 6 + 51 ^ 2 := by
  decide

/-- The right-handed trefoil at `t ^ (1 / 2) = 2`: `2 ^ 2 + 2 ^ 6 - 2 ^ 8`. -/
theorem jonesMod_trefoilRight :
    (jonesMod Example.trefoilRight Example.trefoilRightOrientation).1 = 2 ^ 2 + 2 ^ 6 - 2 ^ 8 := by
  decide

/-- The Jones polynomial tells the two trefoils apart. -/
theorem jones_trefoilLeft_ne_trefoilRight :
    jones Example.trefoilLeft Example.trefoilLeftOrientation ≠
      jones Example.trefoilRight Example.trefoilRightOrientation := by
  intro h
  have h2 := congrArg (fun p => eval₂ (Int.castRingHom (ZMod 101)) KauffmanBracketSanity.two p) h
  simp only [eval₂_jones] at h2
  revert h2
  decide

/-- The Jones polynomial tells the trefoil from the unknot. -/
theorem jones_trefoilLeft_ne_one :
    jones Example.trefoilLeft Example.trefoilLeftOrientation ≠ 1 := by
  intro h
  have h2 := congrArg (fun p => eval₂ (Int.castRingHom (ZMod 101)) KauffmanBracketSanity.two p) h
  simp only [eval₂_jones, map_one] at h2
  revert h2
  decide

/-- Reversing one component of a link can change its Jones polynomial. -/
theorem jones_hopfPositive_ne_hopfNegative :
    jones Example.hopf Example.hopfOrientation ≠ jones Example.hopf Example.hopfOrientationNeg := by
  intro h
  have h2 := congrArg (fun p => eval₂ (Int.castRingHom (ZMod 101)) KauffmanBracketSanity.two p) h
  simp only [eval₂_jones] at h2
  revert h2
  decide

end JonesSanity

end LinkPoly
