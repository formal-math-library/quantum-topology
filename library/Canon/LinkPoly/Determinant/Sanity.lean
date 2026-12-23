/-
Tests of the determinant of a link.
-/
import Canon.LinkPoly.Determinant
import Canon.LinkPoly.Conway
import Canon.LinkPoly.Jones.Sanity
import Canon.Alexander.Module
import Canon.Alexander.Normalized
import Canon.Knot.Determinant
import Canon.Knot.FigureEight
import Canon.Knot.Standard
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.BranchedCoverHomology
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.TwistKnotJones
import Canon.Lemmas.Knot.TwistKnotPlats
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.Lemmas.LinkPoly.JonesAlexanderNegOne
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesNegOne

/-!
# Tests of the determinant of a link

* General properties: the value does not depend on the square root of `-1` chosen for
  `t ^ (1 / 2)`, nor on the direction of the link as a whole; the mirror image has the same
  determinant; a diagram with a further circle that crosses nothing has determinant `0`.
* The values on the standard diagrams, for every orientation: `1` on the empty diagram and on
  four diagrams of the unknot, `0` on the unlinks with at least two components, `2` on the Hopf
  link, `3` on the two trefoils and `5` on the figure-eight knot.
* It is an invariant of oriented links of the 3-sphere, with the value `1` on the unknot, `0` on
  the trivial links with at least two components, `2` on the Hopf link, `3` on the two trefoil
  knots and `5` on the figure-eight knot, which it tells apart from the trefoils.
* The number `V(-1)` is the value `C(2 i)` of the Conway polynomial, so that the determinant is
  also `|C(2 i)|`.
* It is the determinant `|det (A + Aᵀ)|` read off a Seifert matrix `A`, in particular a natural
  number, and for a knot it is `|Δ(-1)|`, with `Δ` the Alexander polynomial.
-/

namespace LinkPoly

namespace DeterminantSanity

open Diagram LaurentPolynomial

open scoped Manifold

/-! ### The powers of `-i` -/

/-- At `t ^ (1 / 2) = -i` an integral power `t ^ k` of `t` takes the value `(-1) ^ k`. -/
theorem eval₂_T_two_mul (k : ℤ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
      (T (2 * k)) = (-1) ^ k := by
  rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_mul]
  norm_num

/-- At `t ^ (1 / 2) = -i` a half-integral power `t ^ (k + 1 / 2)` of `t` takes the value
`-(-1) ^ k * i`. -/
theorem eval₂_T_two_mul_add_one (k : ℤ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
      (T (2 * k + 1)) = -((-1) ^ k * Complex.I) := by
  rw [T_add, map_mul, eval₂_T_two_mul, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    zpow_one, mul_neg]

/-- With `t ^ (1 / 2) = -i` the number `t ^ (-1 / 2) - t ^ (1 / 2)` is `2 i`, and so
`-t ^ (1 / 2) - t ^ (-1 / 2)`, the value of a split circle, is `0`. -/
theorem eval₂_neg_T_sub_T :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
        (T (-1) - T 1) = 2 * Complex.I ∧
      eval₂ (Int.castRingHom ℂ) (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
        (-T 1 - T (-1)) = 0 := by
  constructor
  · rw [show (T (-1) - T 1 : ℤ[T;T⁻¹]) = T (2 * (-1) + 1) - T (2 * 0 + 1) from rfl, map_sub,
      eval₂_T_two_mul_add_one, eval₂_T_two_mul_add_one]
    norm_num
    ring
  · rw [show (-T 1 - T (-1) : ℤ[T;T⁻¹]) = -T (2 * 0 + 1) - T (2 * (-1) + 1) from rfl, map_sub,
      map_neg, eval₂_T_two_mul_add_one, eval₂_T_two_mul_add_one]
    norm_num

/-! ### General properties -/

/-- The determinant does not depend on the square root of `-1` that is substituted for
`t ^ (1 / 2)`: at `i` and at `-i` the Jones polynomial takes complex conjugate values. -/
theorem norm_eval₂_jones_of_sq_eq_neg_one (D : PD) (o : D.Orientation) (x : ℂˣ)
    (hx : (x : ℂ) ^ 2 = -1) :
    ‖eval₂ (Int.castRingHom ℂ) x (jones D o)‖ = determinant D o := by
  unfold determinant
  have h : (x : ℂ) = Complex.I ∨ (x : ℂ) = -Complex.I := by
    have h0 : ((x : ℂ) - Complex.I) * ((x : ℂ) + Complex.I) = 0 := by
      linear_combination hx - Complex.I_sq
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases h with h | h
  · have hx' : x = (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))⁻¹ := by
      ext
      rw [h, Units.val_inv_eq_inv_val, Units.val_mk0, inv_neg, Complex.inv_I, neg_neg]
    rw [hx', eval₂_inv_eq_conj _ (by rw [Units.val_mk0, norm_neg, Complex.norm_I]),
      RCLike.norm_conj]
  · have hx' : x = Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) := Units.ext h
    rw [hx']

/-- Reversing all components of the link does not change the determinant. -/
theorem determinant_reverse (D : PD) (o o' : D.Orientation) (h : ∀ d, o'.out d = !o.out d) :
    determinant D o' = determinant D o := by
  unfold determinant
  rw [JonesSanity.jones_reverse D o o' h]

/-- The mirror image of a diagram has the same determinant. -/
theorem determinant_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : ∀ d, o'.out d = o.out d) : determinant D.mirror o' = determinant D o := by
  unfold determinant
  rw [JonesSanity.jones_mirror D o o' h, eval₂_invert,
    eval₂_inv_eq_conj _ (by rw [Units.val_mk0, norm_neg, Complex.norm_I]), RCLike.norm_conj]

/-- A diagram with a further circle, which crosses nothing, has determinant `0`: the determinant
of a split link with an unknotted component vanishes. -/
theorem determinant_addLoop (D : PD) (hD : 0 < D.numCrossings ∨ 0 < D.loops) (o : D.Orientation)
    (o' : D.addLoop.Orientation) (h : ∀ d, o'.out d = o.out d) :
    determinant D.addLoop o' = 0 := by
  unfold determinant
  rw [JonesSanity.jones_addLoop D hD o o' h, map_mul, eval₂_neg_T_sub_T.2, zero_mul, norm_zero]

/-! ### Values on the standard diagrams -/

/-- The empty diagram is given the determinant `1`. -/
theorem determinant_empty (o : Example.empty.Orientation) : determinant Example.empty o = 1 := by
  unfold determinant
  rw [JonesSanity.jones_empty o, map_one, norm_one]

/-- The round circle has determinant `1`. -/
theorem determinant_unknot (o : Example.unknot.Orientation) :
    determinant Example.unknot o = 1 := by
  unfold determinant
  rw [JonesSanity.jones_unknot o, map_one, norm_one]

/-- The crossingless diagram of the unlink with at least two components has determinant `0`. -/
theorem determinant_unlink (k : ℕ) (o : (Example.unlink (k + 2)).Orientation) :
    determinant (Example.unlink (k + 2)) o = 0 := by
  unfold determinant
  rw [JonesSanity.jones_unlink (k + 1) o, map_pow, eval₂_neg_T_sub_T.2,
    zero_pow (Nat.succ_ne_zero k), norm_zero]

/-- The diagram of the unknot with one positive crossing has determinant `1`. -/
theorem determinant_kink (o : Example.kink.Orientation) : determinant Example.kink o = 1 := by
  unfold determinant
  rw [(JonesSanity.jones_kink o).2, map_one, norm_one]

/-- The diagram of the unknot with one negative crossing has determinant `1`. -/
theorem determinant_kinkNeg (o : Example.kinkNeg.Orientation) :
    determinant Example.kinkNeg o = 1 := by
  unfold determinant
  rw [(JonesSanity.jones_kinkNeg o).2, map_one, norm_one]

/-- The diagram of the unknot with two crossings has determinant `1`. -/
theorem determinant_twoCrossingUnknot (o : Example.twoCrossingUnknot.Orientation) :
    determinant Example.twoCrossingUnknot o = 1 := by
  unfold determinant
  rw [(JonesSanity.jones_twoCrossingUnknot o).2, map_one, norm_one]

/-- The number `V(-1)` of the Hopf link diagram: `2 i` if the crossings are positive and `-2 i`
if they are negative.  It is not real, and its absolute value is not its square. -/
theorem eval₂_jones_hopf (o : Example.hopf.Orientation) :
    (Example.hopf.writhe o = 2 ∧
        eval₂ (Int.castRingHom ℂ) (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
          (jones Example.hopf o) = 2 * Complex.I) ∨
      (Example.hopf.writhe o = -2 ∧
        eval₂ (Int.castRingHom ℂ) (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
          (jones Example.hopf o) = -(2 * Complex.I)) := by
  rcases JonesSanity.jones_hopf o with ⟨hw, h⟩ | ⟨hw, h⟩
  · refine Or.inl ⟨hw, ?_⟩
    rw [h, show (-T 1 - T 5 : ℤ[T;T⁻¹]) = -T (2 * 0 + 1) - T (2 * 2 + 1) from rfl, map_sub,
      map_neg, eval₂_T_two_mul_add_one, eval₂_T_two_mul_add_one]
    norm_num
    ring
  · refine Or.inr ⟨hw, ?_⟩
    rw [h, show (-T (-5) - T (-1) : ℤ[T;T⁻¹]) = -T (2 * (-3) + 1) - T (2 * (-1) + 1) from rfl,
      map_sub, map_neg, eval₂_T_two_mul_add_one, eval₂_T_two_mul_add_one]
    norm_num
    ring

/-- The Hopf link has determinant `2`, for every orientation. -/
theorem determinant_hopf (o : Example.hopf.Orientation) : determinant Example.hopf o = 2 := by
  unfold determinant
  rcases eval₂_jones_hopf o with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
  · rw [h, norm_neg, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]

/-- A diagram with the Jones polynomial `-t ^ (-4) + t ^ (-3) + t ^ (-1)` of the left-handed
trefoil has determinant `3`: there `V(-1) = -3`. -/
theorem determinant_of_jones_eq_trefoilLeft {D : PD} {o : D.Orientation}
    (h : jones D o = -T (-8) + T (-6) + T (-2)) : determinant D o = 3 := by
  unfold determinant
  rw [h, show (-T (-8) + T (-6) + T (-2) : ℤ[T;T⁻¹]) =
      -T (2 * (-4)) + T (2 * (-3)) + T (2 * (-1)) from rfl, map_add, map_add, map_neg,
    eval₂_T_two_mul, eval₂_T_two_mul, eval₂_T_two_mul]
  norm_num

/-- A diagram with the Jones polynomial `t ^ (-2) - t ^ (-1) + 1 - t + t ^ 2` of the figure-eight
knot has determinant `5`: there `V(-1) = 5`. -/
theorem determinant_of_jones_eq_figureEight {D : PD} {o : D.Orientation}
    (h : jones D o = T (-4) - T (-2) + 1 - T 2 + T 4) : determinant D o = 5 := by
  unfold determinant
  rw [h, show (T (-4) - T (-2) + 1 - T 2 + T 4 : ℤ[T;T⁻¹]) =
      T (2 * (-2)) - T (2 * (-1)) + 1 - T (2 * 1) + T (2 * 2) from rfl, map_add, map_sub,
    map_add, map_sub, map_one, eval₂_T_two_mul, eval₂_T_two_mul, eval₂_T_two_mul,
    eval₂_T_two_mul]
  norm_num

/-- The left-handed trefoil has determinant `3`. -/
theorem determinant_trefoilLeft (o : Example.trefoilLeft.Orientation) :
    determinant Example.trefoilLeft o = 3 :=
  determinant_of_jones_eq_trefoilLeft (JonesSanity.jones_trefoilLeft o).2

/-- The right-handed trefoil has determinant `3`: there `V(-1) = -3`. -/
theorem determinant_trefoilRight (o : Example.trefoilRight.Orientation) :
    determinant Example.trefoilRight o = 3 := by
  unfold determinant
  rw [(JonesSanity.jones_trefoilRight o).2, show (T 2 + T 6 - T 8 : ℤ[T;T⁻¹]) =
      T (2 * 1) + T (2 * 3) - T (2 * 4) from rfl, map_sub, map_add, eval₂_T_two_mul,
    eval₂_T_two_mul, eval₂_T_two_mul]
  norm_num

/-- The figure-eight knot has determinant `5`. -/
theorem determinant_figureEight (o : Example.figureEight.Orientation) :
    determinant Example.figureEight o = 5 :=
  determinant_of_jones_eq_figureEight (JonesSanity.jones_figureEight o).2

/-! ### The determinant of a link of the 3-sphere -/

section Sphere

variable {k : ℕ} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}

/-- **The determinant is an invariant of oriented links.**  Oriented diagrams of isotopic links
of the 3-sphere have the same determinant, which is therefore a number attached to the link. -/
theorem determinant_eq_of_isDiagramOfSphere
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (h' : P'.IsDiagramOfSphere o' K') (hK : K.IsotopicB K') :
    determinant P o = determinant P' o' := by
  unfold determinant
  rw [h.jones_eq h' hK]

/-- **The determinant of a link is well defined.**  Every oriented link of the 3-sphere has a
diagram, and exactly one real number is the determinant of a diagram of the link. -/
theorem existsUnique_determinant
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃! d : ℝ, ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ determinant P o = d := by
  obtain ⟨P, o, h⟩ := PD.exists_isDiagramOfSphere_link K
  refine ⟨determinant P o, ⟨P, o, h, rfl⟩, ?_⟩
  rintro d ⟨P', o', h', rfl⟩
  exact determinant_eq_of_isDiagramOfSphere h' h (Knot.Link.IsotopicB.refl _)

/-- Every diagram of the unknot of the 3-sphere has determinant `1`. -/
theorem determinant_of_isDiagramOfSphere_unknot
    (h : P.IsDiagramOfSphere o Knot.unknot.toSphere) : determinant P o = 1 := by
  have h0 := PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero Example.unknot
    (Example.unlinkOrientation 1 fun _ => true) rfl
  have h1 : (Knot.unlink Example.unknot.loops).toSphere = Knot.unknot.toSphere :=
    congrArg Knot.Link.toSphere Knot.unlink_one_eq_unknot
  rw [h1] at h0
  rw [determinant_eq_of_isDiagramOfSphere h h0 (Knot.Link.IsotopicB.refl _)]
  exact determinant_unknot _

/-- Every diagram of the trivial link with `n + 2` components has determinant `0`. -/
theorem determinant_of_isDiagramOfSphere_trivialLink (n : ℕ)
    (h : P.IsDiagramOfSphere o (Knot.trivialLink (n + 2)).toSphere) : determinant P o = 0 := by
  have h0 := PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero (Example.unlink (n + 2))
    (Example.unlinkOrientation (n + 2) fun _ => true) rfl
  rw [determinant_eq_of_isDiagramOfSphere h h0
    (Knot.Link.isotopic_toSphere_iff.2 (Knot.trivialLink_isotopic_unlink (n + 2)))]
  exact determinant_unlink n _

/-- Every diagram of the Hopf link has determinant `2`. -/
theorem determinant_of_isDiagramOfSphere_hopfLink
    (h : P.IsDiagramOfSphere o Knot.hopfLink.toSphere) : determinant P o = 2 := by
  rw [determinant_eq_of_isDiagramOfSphere h PD.isDiagramOf_hopfCode_hopfLink.toSphere
    (Knot.Link.IsotopicB.refl _)]
  exact determinant_hopf Example.hopfCodeOrientation

/-- Every diagram of the left-handed trefoil knot has determinant `3`. -/
theorem determinant_of_isDiagramOfSphere_leftTrefoil
    (h : P.IsDiagramOfSphere o Knot.leftTrefoil.toSphere) : determinant P o = 3 := by
  rw [determinant_eq_of_isDiagramOfSphere h PD.isDiagramOf_trefoilCode_leftTrefoil.toSphere
    (Knot.Link.IsotopicB.refl _)]
  exact determinant_trefoilLeft (Example.trefoilCodeOrientation true)

/-- Every diagram of the right-handed trefoil knot has determinant `3`: the determinant does not
tell a knot from its mirror image. -/
theorem determinant_of_isDiagramOfSphere_rightTrefoil
    (h : P.IsDiagramOfSphere o Knot.rightTrefoil.toSphere) : determinant P o = 3 := by
  rw [determinant_eq_of_isDiagramOfSphere h
    PD.isDiagramOf_trefoilCode_leftTrefoil.mirror.toSphere (Knot.Link.IsotopicB.refl _),
    determinant_mirror _ (Example.trefoilCodeOrientation true) _ fun _ => rfl]
  exact determinant_trefoilLeft (Example.trefoilCodeOrientation true)

/-- Every diagram of the figure-eight knot has determinant `5`. -/
theorem determinant_of_isDiagramOfSphere_figureEight
    (h : P.IsDiagramOfSphere o Knot.figureEight.toSphere) : determinant P o = 5 :=
  determinant_of_jones_eq_figureEight (Knot.TwistKnotJones.jones_of_twoBridge_two_two
    (Knot.isDiagramOfSphere_twoBridge_figureEightCurve Knot.figureEight
      fun t => by simp [Knot.figureEight]) h)

/-- The determinant tells the figure-eight knot from the left-handed trefoil: the two knots are
not isotopic, their determinants being `5` and `3`. -/
theorem not_isotopic_leftTrefoil_figureEight :
    ¬ Knot.leftTrefoil.toSphere.IsotopicB Knot.figureEight.toSphere := by
  intro hK
  have h3 := determinant_of_isDiagramOfSphere_leftTrefoil
    PD.isDiagramOf_trefoilCode_leftTrefoil.toSphere
  have h5 := determinant_of_isDiagramOfSphere_figureEight
    (PD.isDiagramOf_trefoilCode_leftTrefoil.toSphere.of_isotopic hK)
  rw [h3] at h5
  norm_num at h5

/-! ### The Conway polynomial at `2 i` -/

/-- **`V(-1) = C(2 i)`.**  On a diagram of a link of the 3-sphere, the value of the Jones
polynomial at `t = -1`, with `t ^ (1 / 2) = -i`, is the value of the Conway polynomial at
`z = 2 i`. -/
theorem eval₂_jones_eq_eval₂_conway
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
        (jones P o) =
      Polynomial.eval₂ (Int.castRingHom ℂ) (2 * Complex.I) (conway P o) := by
  rcases k with _ | k
  · -- the link without components: its diagram is empty, and both polynomials are `1`
    obtain ⟨h0, hl⟩ := P.numComponents_eq_zero_iff.1 h.numComponents_eq
    rw [JonesSanity.jones_of_numCrossings_eq_zero P o h0,
      conway.conway_of_numCrossings_eq_zero P o h0, hl]
    simp
  · have h2 : IsLeftRegular (2 : ℂ) := (IsRegular.of_ne_zero two_ne_zero).left
    have hx : ((Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) : ℂˣ) : ℂ) ^ 2 =
        -1 := by
      rw [Units.val_mk0, neg_sq, Complex.I_sq]
    have key := jonesAt_eq_eval₂_of_sq_eq_neg_one _ hx h2 isHomflyPT_conway (D := ⟨P, o⟩)
      (D' := ⟨P, o⟩) h h
    rw [JonesSanity.eval₂_jones, key, Units.val_mk0, mul_neg, neg_neg]

/-- The determinant of a link is the absolute value `|C(2 i)|` of its Conway polynomial at
`z = 2 i`. -/
theorem determinant_eq_norm_eval₂_conway
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) :
    determinant P o = ‖Polynomial.eval₂ (Int.castRingHom ℂ) (2 * Complex.I) (conway P o)‖ := by
  unfold determinant
  rw [eval₂_jones_eq_eval₂_conway h]

/-! ### Seifert matrices and the Alexander polynomial -/

/-- **The determinant is the one read off a Seifert matrix.**  A link of the 3-sphere with at
least one component is isotopic to the image of a link of `ℝ³` with a Seifert matrix, and for
every Seifert matrix `A` of such a link the determinant of any diagram of the link is the natural
number `|det (A + Aᵀ)|`. -/
theorem determinant_eq_of_isDeterminant (hk : 1 ≤ k)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) :
    (∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (d : ℕ),
        K.IsotopicB L.toSphere ∧ Knot.IsDeterminant L d) ∧
      ∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (d : ℕ),
        K.IsotopicB L.toSphere → Knot.IsDeterminant L d → determinant P o = d := by
  obtain ⟨N, w, L₀, hw, ⟨f, hf⟩, hK, hPL, hQ⟩ :=
    Knot.Link.exists_isClosedBraid_isDiagramOf_closureDiagram (by omega) h
  have hx : ((Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_mk0, neg_sq, Complex.I_sq]
  have hV : determinant P o = ((Burau.alex (-1 : ℤˣ) 1
      (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w))).natAbs : ℝ) := by
    unfold determinant
    rw [JonesSanity.eval₂_jones, jonesAt_eq_of_isDiagramOf _ hPL hQ,
      norm_jonesAt_closureDiagram_of_sq_eq_neg_one w _ hx]
  refine ⟨?_, fun L d hKL hd => ?_⟩
  · obtain ⟨r, A, hA⟩ := Braid.IsClosedBraid.exists_isSeifertMatrix_of_word N.succ_pos ⟨f, hf⟩
    exact ⟨L₀, _, hK, r, A, hA, rfl⟩
  · obtain ⟨r, A, ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩, rfl⟩ := hd
    have hiso : L.IsotopicB L₀ := Knot.Link.isotopic_toSphere_iff.1 (hKL.symm.trans hK)
    have hA₀ : Knot.IsSeifertMatrix L₀ A :=
      Knot.exists_seifertSurface_of_isotopic hiso hF hint hedge hν h1 ho hon
    have key := hf.natAbs_det_add_transpose_eq_natAbs_alex hw hA₀
    rw [hV, ← key]
    rfl

/-- The determinant of a knot is `|Δ(-1)|`, where `Δ` is the Alexander polynomial of the knot in
Conway's normalisation. -/
theorem determinant_eq_natAbs_eval₂_alexander
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsDiagramOfSphere o K) {Δ : LaurentPolynomial ℤ}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ)
    (hΔn : Alexander.IsConwayNormalized Δ) :
    determinant P o = (eval₂ (RingHom.id ℤ) (-1) Δ).natAbs := by
  have h2 : IsLeftRegular (2 : ℂ) := (IsRegular.of_ne_zero two_ne_zero).left
  have hx : ((Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_mk0, neg_sq, Complex.I_sq]
  unfold determinant
  rw [eval₂_jones_eq_eval₂_neg_one_of_knot K h hΔ hΔn _ hx h2, Complex.norm_intCast,
    Nat.cast_natAbs, Int.cast_abs]

end Sphere

end DeterminantSanity

end LinkPoly
