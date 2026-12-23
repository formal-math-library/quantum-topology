/-
Tests for the scaled Kauffman bracket of an oriented link diagram.
-/
import Canon.LinkPoly.ScaledKauffmanBracket
import Canon.LinkPoly.UnnormalizedJones.Sanity
import Canon.Lemmas.LinkPoly.UnnormalizedJonesInvariance
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.Khovanov.JonesStateSum

/-!
# Tests for the scaled Kauffman bracket

The scaled Kauffman bracket `LinkPoly.scaledKauffmanBracket` is compared with the unnormalized
Jones polynomial `LinkPoly.unnormalizedJones`, with the Kauffman bracket in the variable `A` and
with the Jones polynomial.  It is computed on the empty diagram, on the diagrams of unlinks
without crossings, on three diagrams of the unknot with crossings, on the Hopf link with both
relative directions of its components, on the two trefoils and on a knot with six crossings.
Two diagrams of one oriented link in space have the same scaled bracket, which the bracket alone
does not achieve, and the scaled bracket tells the two trefoils apart.
-/

namespace LinkPoly

namespace ScaledKauffmanBracketSanity

open scoped Manifold

open Diagram LaurentPolynomial UnnormalizedJonesSanity

/- The ambient space `ℝ³` is a manifold by its identity chart. -/
attribute [local instance 2000] chartedSpaceSelf

/-! ### Comparison with the unnormalized Jones polynomial -/

/-- Link. The scaled Kauffman bracket of an oriented diagram is its unnormalized Jones polynomial
`LinkPoly.unnormalizedJones`. -/
theorem scaledKauffmanBracket_eq_unnormalizedJones (D : PD) (o : D.Orientation) :
    scaledKauffmanBracket D o = unnormalizedJones D o :=
  (unnormalizedJones_eq D o _ _ rfl rfl).symm

/-- Property. The scaled bracket is read off the numbers `p` of positive and `m` of negative
crossings: it is `(-1) ^ m * q ^ (p - 2 * m)` times the bracket. -/
theorem scaledKauffmanBracket_eq (D : PD) (o : D.Orientation) (p m : ℕ)
    (hp : (Finset.univ.filter fun c => D.sign o c = 1).card = p)
    (hm : (Finset.univ.filter fun c => D.sign o c = -1).card = m) :
    scaledKauffmanBracket D o = (-1) ^ m * T ((p : ℤ) - 2 * m) * qBracket D := by
  subst hp hm
  rfl

/-- Property. On a diagram all of whose crossings are positive the scaled bracket is
`q ^ n * ⟨D⟩`, with `n` the number of crossings. -/
theorem scaledKauffmanBracket_of_forall_sign_eq_one (D : PD) (o : D.Orientation)
    (h : ∀ c, D.sign o c = 1) : scaledKauffmanBracket D o = T D.numCrossings * qBracket D := by
  have hp : (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1) = Finset.univ :=
    Finset.filter_true_of_mem fun c _ => h c
  have hn : (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) = ∅ :=
    Finset.filter_false_of_mem fun c _ => by rw [h c]; decide
  rw [scaledKauffmanBracket_eq D o D.numCrossings 0 (by rw [hp]; simp) (by rw [hn]; simp)]
  simp

/-- Property. On a diagram all of whose crossings are negative the scaled bracket is
`(-1) ^ n * q ^ (-2 n) * ⟨D⟩`, with `n` the number of crossings. -/
theorem scaledKauffmanBracket_of_forall_sign_eq_neg_one (D : PD) (o : D.Orientation)
    (h : ∀ c, D.sign o c = -1) :
    scaledKauffmanBracket D o = (-1) ^ D.numCrossings * T (-2 * D.numCrossings) * qBracket D := by
  have hn : (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) = Finset.univ :=
    Finset.filter_true_of_mem fun c _ => h c
  have hp : (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1) = ∅ :=
    Finset.filter_false_of_mem fun c _ => by rw [h c]; decide
  rw [scaledKauffmanBracket_eq D o 0 D.numCrossings (by rw [hp]; simp) (by rw [hn]; simp)]
  simp

/-- Property. The scaled bracket uses the orientation only through the signs of the crossings:
two orientations with the same directions at the crossings give the same polynomial, whatever the
directions of the circles without crossings. -/
theorem scaledKauffmanBracket_congr (D : PD) (o o' : D.Orientation) (h : o.out = o'.out) :
    scaledKauffmanBracket D o = scaledKauffmanBracket D o' := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, scaledKauffmanBracket_eq_unnormalizedJones]
  exact unnormalizedJones_congr D o o' h

/-! ### The bracket in `A` and the Jones polynomial -/

/-- Property. With `-A⁻²` put for `q`, the scaled bracket becomes `(-A³) ^ (-w)` times the
Kauffman bracket in the variable `A` that is `-A² - A⁻²` on a circle, where `w` is the writhe:
the sign `(-1) ^ w` is that of the number of crossings. -/
theorem eval₂_scaledKauffmanBracket (D : PD) (o : D.Orientation) (v : ℤ[T;T⁻¹]ˣ)
    (hv : (v : ℤ[T;T⁻¹]) = -T (-2)) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) v (scaledKauffmanBracket D o) =
      (-1) ^ D.numCrossings * T (-3 * D.writhe o) * kauffmanBracket D := by
  have hb := pow_mul_eval₂_qBracket D v hv
  have hw := writhe_eq_sub D o
  have hc := card_pos_add_card_neg D o
  unfold scaledKauffmanBracket
  generalize (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card = p at hw hc ⊢
  generalize (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card = m at hw hc ⊢
  have hvz : ∀ z : ℤ, ((v ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = (-1) ^ z.natAbs * T (-2 * z) := by
    have base : ∀ k : ℕ, ((v ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = (-1) ^ k * T (-2 * k) := by
      intro k
      rw [Units.val_pow_eq_pow_val, hv, neg_pow, T_pow]
      congr 2
      ring
    have hinv : ((v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T 2 := by
      rw [← Units.mul_eq_one_iff_inv_eq, hv, neg_mul_neg, ← T_add]
      exact T_zero
    intro z
    rcases Int.natAbs_eq z with hz | hz
    · rw [hz, zpow_natCast, base, Int.natAbs_natCast]
    · rw [hz, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hinv, neg_pow, T_pow,
        Int.natAbs_neg, Int.natAbs_natCast]
      congr 2
      ring
  rw [map_mul, map_mul, map_pow, map_neg, map_one, eval₂_T, hvz, ← hb, ← hc, hw]
  have hpar : ((-1 : ℤ[T;T⁻¹])) ^ ((p : ℤ) - 2 * m).natAbs = (-1) ^ p := by
    rcases Nat.even_or_odd p with he | ho
    · have : Even ((p : ℤ) - 2 * m).natAbs := by
        rw [Int.natAbs_even]
        exact Even.sub (by exact_mod_cast he) (even_two_mul _)
      rw [this.neg_one_pow, he.neg_one_pow]
    · have : Odd ((p : ℤ) - 2 * m).natAbs := by
        rw [Int.natAbs_odd]
        exact Odd.sub_even (by exact_mod_cast ho) (even_two_mul _)
      rw [this.neg_one_pow, ho.neg_one_pow]
  have e1 : (-2 * ((p : ℤ) - 2 * m) : ℤ) = -3 * ((p : ℤ) - m) + ((p + m : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hpar, pow_add, e1, T_add]
  ring

/-- Property. On a diagram with a crossing or a loop, the scaled bracket with `-A⁻²` put for `q`
is `-A² - A⁻²` times the Jones polynomial with `A⁻²` put for `t ^ (1 / 2)`, that is times the
bracket in `A` that is `1` on a circle, multiplied by `(-A³) ^ (-w)`. -/
theorem eval₂_scaledKauffmanBracket_eq_mul_jones (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) (v w : ℤ[T;T⁻¹]ˣ) (hv : (v : ℤ[T;T⁻¹]) = -T (-2))
    (hw : (w : ℤ[T;T⁻¹]) = T (-2)) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) v (scaledKauffmanBracket D o) =
      (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) w (jones D o) := by
  have hwv : w = -v := by
    apply Units.ext
    rw [Units.val_neg, hv, hw, neg_neg]
  have hinv : ((v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T 2 := by
    rw [← Units.mul_eq_one_iff_inv_eq, hv, neg_mul_neg, ← T_add]
    exact T_zero
  rw [scaledKauffmanBracket_eq_unnormalizedJones, eval₂_unnormalizedJones, eval₂_jones,
    unnormalizedJonesAt, qBracketAt, scaled_qSum v w hwv D o h, hinv, hv]
  unfold jonesAt
  ring

/-- Property. The relation with the Jones polynomial in the variable `q`: on a diagram with a
crossing or a loop the scaled bracket is `q + q⁻¹` times the Jones polynomial with `-q` put for
`t ^ (1 / 2)`. -/
theorem scaledKauffmanBracket_eq_mul_jones (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) (u : ℤ[T;T⁻¹]ˣ) (hu : (u : ℤ[T;T⁻¹]) = -T 1) :
    scaledKauffmanBracket D o =
      (T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones D o) := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones]
  exact unnormalizedJones_eq_mul_jones D o h u hu

/-! ### Invariance -/

/-- Property. The scaled bracket is an invariant of oriented links: two diagrams of one oriented
link in `ℝ³` have the same scaled Kauffman bracket. -/
theorem scaledKauffmanBracket_eq_of_isDiagramOf {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {D₁ D₂ : PD}
    {o₁ : D₁.Orientation} {o₂ : D₂.Orientation} (h₁ : D₁.IsDiagramOf o₁ L)
    (h₂ : D₂.IsDiagramOf o₂ L) :
    scaledKauffmanBracket D₁ o₁ = scaledKauffmanBracket D₂ o₂ := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, scaledKauffmanBracket_eq_unnormalizedJones]
  exact unnormalizedJones_eq_of_jones_eq h₁ h₂ fun _ => jones_eq_of_isDiagramOf h₁ h₂

/-- Property. Two codes of one diagram, which differ by a relabelling that carries the directions
of the one to the directions of the other, have the same numbers of positive and of negative
crossings and the same bracket, hence the same scaled bracket. -/
theorem scaledKauffmanBracket_eq_of_iso {D D' : PD} (h : D.Iso D') (o : D.Orientation)
    (o' : D'.Orientation)
    (hp : (Finset.univ.filter fun c => D.sign o c = 1).card =
      (Finset.univ.filter fun c => D'.sign o' c = 1).card)
    (hm : (Finset.univ.filter fun c => D.sign o c = -1).card =
      (Finset.univ.filter fun c => D'.sign o' c = -1).card) :
    scaledKauffmanBracket D o = scaledKauffmanBracket D' o' := by
  rw [scaledKauffmanBracket_eq D o _ _ rfl rfl, scaledKauffmanBracket_eq D' o' _ _ hp.symm hm.symm,
    qBracket_eq_of_iso h]

/-! ### Values -/

/-- Value. A diagram without crossings made of `k` circles: `(q + q⁻¹) ^ k`, whatever the
directions of the circles. -/
theorem scaledKauffmanBracket_unlink (k : ℕ) (o : (Example.unlink k).Orientation) :
    scaledKauffmanBracket (Example.unlink k) o = (T 1 + T (-1)) ^ k := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_unlink]

/-- Value. The empty diagram: `1`. -/
theorem scaledKauffmanBracket_empty (o : Example.empty.Orientation) :
    scaledKauffmanBracket Example.empty o = 1 := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_empty]

/-- Value. The round circle: `q + q⁻¹`. -/
theorem scaledKauffmanBracket_unknot (o : Example.unknot.Orientation) :
    scaledKauffmanBracket Example.unknot o = T 1 + T (-1) := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_unknot]

/-- Value. The diagram of the unknot with one positive crossing, where `n₊ = 1` and `n₋ = 0` and
the bracket is `1 + q⁻²`: the scaled bracket is `q + q⁻¹`, as for the round circle. -/
theorem scaledKauffmanBracket_kink :
    scaledKauffmanBracket Example.kink kinkOrientation = T 1 + T (-1) := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_kink]

/-- Value. The diagram of the unknot with one negative crossing, where `n₊ = 0` and `n₋ = 1` and
the bracket is `-q³ - q`: the scaled bracket is again `q + q⁻¹`. -/
theorem scaledKauffmanBracket_kinkNeg :
    scaledKauffmanBracket Example.kinkNeg kinkNegOrientation = T 1 + T (-1) := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_kinkNeg]

/-- Value. A diagram of the unknot with one positive and one negative crossing: `q + q⁻¹`. -/
theorem scaledKauffmanBracket_twoCrossingUnknot :
    scaledKauffmanBracket Example.twoCrossingUnknot twoCrossingUnknotOrientation =
      T 1 + T (-1) := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_twoCrossingUnknot]

/-- Value. The Hopf link with two positive crossings: `1 + q² + q⁴ + q⁶`. -/
theorem scaledKauffmanBracket_hopf_pos :
    scaledKauffmanBracket Example.hopf hopfOrientationPos = 1 + T 2 + T 4 + T 6 := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_hopf_pos]

/-- Value. The Hopf link with two negative crossings: `q⁻⁶ + q⁻⁴ + q⁻² + 1`. -/
theorem scaledKauffmanBracket_hopf_neg :
    scaledKauffmanBracket Example.hopf hopfOrientationNeg = T (-6) + T (-4) + T (-2) + 1 := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_hopf_neg]

/-- Value. The right-handed trefoil, with three positive crossings: `q + q³ + q⁵ - q⁹`. -/
theorem scaledKauffmanBracket_trefoilRight :
    scaledKauffmanBracket Example.trefoilRight trefoilRightOrientation =
      T 1 + T 3 + T 5 - T 9 := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_trefoilRight]

/-- Value. The left-handed trefoil, with three negative crossings:
`q⁻¹ + q⁻³ + q⁻⁵ - q⁻⁹`. -/
theorem scaledKauffmanBracket_trefoilLeft :
    scaledKauffmanBracket Example.trefoilLeft trefoilLeftOrientation =
      T (-1) + T (-3) + T (-5) - T (-9) := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_trefoilLeft]

/-- Value. A knot diagram with six crossings, four positive and two negative, whose bracket is
`q⁻³ + q - q⁹ + q¹¹`: the factor is `(-1)² q ^ (4 - 2 * 2) = 1`, and the scaled bracket is
`q + q⁻¹` times `q⁻² - 1 + 2 q² - 2 q⁴ + 2 q⁶ - 2 q⁸ + q¹⁰`. -/
theorem scaledKauffmanBracket_millerInstitute :
    scaledKauffmanBracket millerInstitute millerInstituteOrientation =
        qBracket millerInstitute ∧
      scaledKauffmanBracket millerInstitute millerInstituteOrientation =
        (T 1 + T (-1)) * (T (-2) - 1 + 2 * T 2 - 2 * T 4 + 2 * T 6 - 2 * T 8 + T 10) := by
  refine ⟨?_, ?_⟩
  · rw [scaledKauffmanBracket_eq _ _ 4 2 card_sign_millerInstitute.1 card_sign_millerInstitute.2]
    norm_num
  · rw [scaledKauffmanBracket_eq_unnormalizedJones, unnormalizedJones_millerInstitute]

/-! ### What the scaling achieves, and what the polynomial sees -/

/-- Non-example. The bracket without the factor is not an invariant: it changes when a curl is
added to the round circle, while the scaled bracket does not. -/
theorem qBracket_kink_ne_and_scaledKauffmanBracket_kink_eq (o : Example.unknot.Orientation) :
    qBracket Example.kink ≠ qBracket Example.unknot ∧
      scaledKauffmanBracket Example.kink kinkOrientation =
        scaledKauffmanBracket Example.unknot o :=
  ⟨qBracket_kink_ne_unknot, by rw [scaledKauffmanBracket_kink, scaledKauffmanBracket_unknot]⟩

/-- Property. The scaled bracket tells the two trefoils apart. -/
theorem scaledKauffmanBracket_trefoilRight_ne_trefoilLeft :
    scaledKauffmanBracket Example.trefoilRight trefoilRightOrientation ≠
      scaledKauffmanBracket Example.trefoilLeft trefoilLeftOrientation := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, scaledKauffmanBracket_eq_unnormalizedJones]
  exact unnormalizedJones_trefoilRight_ne_trefoilLeft

/-- Property. The scaled bracket depends on the orientation: reversing one component of the Hopf
link changes it, although the bracket is the same. -/
theorem scaledKauffmanBracket_hopf_pos_ne_neg :
    scaledKauffmanBracket Example.hopf hopfOrientationPos ≠
      scaledKauffmanBracket Example.hopf hopfOrientationNeg := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones, scaledKauffmanBracket_eq_unnormalizedJones]
  exact unnormalizedJones_hopf_pos_ne_neg

/-- Non-example. On the empty diagram the scaled bracket is `1` and is not `q + q⁻¹` times the
Jones polynomial: the relation between the two needs a component. -/
theorem scaledKauffmanBracket_empty_ne (o : Example.empty.Orientation) (u : ℤ[T;T⁻¹]ˣ) :
    scaledKauffmanBracket Example.empty o ≠
      (T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones Example.empty o) := by
  rw [scaledKauffmanBracket_eq_unnormalizedJones]
  exact unnormalizedJones_empty_ne o u

end ScaledKauffmanBracketSanity

end LinkPoly
