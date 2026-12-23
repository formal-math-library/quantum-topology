/-
Tests of the HOMFLY-PT relations.
-/
import Canon.LinkPoly.Homfly
import Canon.LinkPoly.Jones
import Canon.Diagram.Witnesses.SkeinTriples
import Canon.Lemmas.LinkPoly.DescentInvariance
import Canon.Lemmas.LinkPoly.HomflyMove
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.LinkPoly.SkeinVanishing
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the HOMFLY-PT relations

The values that the relations force on the standard diagrams (the unknot with one crossing, any
number of circles, the Hopf link with either orientation, the two trefoils and the figure-eight
knot, the last three as in the table of the HOMFLY polynomial), the functions that do and do not
satisfy the relations, base change, the relations of the framed version `a ^ w(L) * P L`, the
existence of a function with the relations and its uniqueness on the non-empty diagrams, the Jones
polynomial as the function that satisfies the relations with `a = t⁻¹` and
`z = t ^ (1 / 2) - t ^ (-1 / 2)`, and the values of the Conway and Alexander polynomials, the case
`a = 1`.
-/

namespace LinkPoly

namespace HomflySanity

open Diagram Diagram.PD Diagram.Example

section Values

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {P : (Σ D : PD, D.Orientation) → R}

/-- The round circle has the value `1`, whatever its direction. -/
theorem unknot_value (h : IsHomflyPT a z P) (dir : Fin 1 → Bool) :
    P ⟨unlink 1, unlinkOrientation 1 dir⟩ = 1 :=
  h.unknot _ rfl rfl

/-- The diagram of the unknot with one positive crossing has the value `1`: the first
Reidemeister move does not change the value. -/
theorem kink_value (h : IsHomflyPT a z P) : P ⟨kink, kinkOrientation⟩ = 1 :=
  (h.invariant ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ ⟨kink, kinkOrientation⟩
    Fact.out Fact.out
    (Or.inr ⟨_, (isOrientedMove_unknot_kink _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (h.unknot _ rfl rfl)

/-- The diagram of the unknot with one negative crossing has the value `1`. -/
theorem kinkNeg_value (h : IsHomflyPT a z P) : P ⟨kinkNeg, kinkNegOrientation⟩ = 1 :=
  (h.invariant ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ ⟨kinkNeg, kinkNegOrientation⟩
    Fact.out Fact.out
    (Or.inr ⟨_, (isOrientedMove_unknot_kinkNeg _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (h.unknot _ rfl rfl)

/-- On diagrams without crossings the value depends only on the number of circles, not on their
directions. -/
theorem crossingless_value_eq (h : IsHomflyPT a z P) (D D' : Σ D : PD, D.Orientation)
    (hD : D.1.numCrossings = 0) (hD' : D'.1.numCrossings = 0) (hl : D.1.loops = D'.1.loops) :
    P D = P D' :=
  h.invariant D D' Fact.out Fact.out
    (Or.inl (isoCarrying_of_numCrossings_eq_zero _ _ hD hD' hl _ _))

/-- The value `δ` of a diagram of two circles satisfies `z * δ = a - a⁻¹`. -/
theorem unlink_two_value (h : IsHomflyPT a z P) (E : Σ D : PD, D.Orientation)
    (hE : E.1.numCrossings = 0) (hl : E.1.loops = 2) :
    z * P E = (a : R) - ((a⁻¹ : Rˣ) : R) := by
  have h1 := h.skein ⟨kink, kinkOrientation⟩ _ _ Fact.out isSkeinTriple_kink
  have h2 : P ⟨kink.crossingChange (0 : Fin 1), kinkOrientation.crossingChange (0 : Fin 1)⟩ = 1 :=
    (h.invariant ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ _ Fact.out Fact.out
      (Or.inr ⟨_, (isOrientedMove_unknot_kinkChanged _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (h.unknot _ rfl rfl)
  have h3 : P ⟨kink.resolve (0 : Fin 1) false, kinkSmoothed⟩ = P E :=
    crossingless_value_eq h _ _ kinkSmoothed_data.1 hE (kinkSmoothed_data.2.trans hl.symm)
  rw [kink_value h, h2, h3] at h1
  linear_combination -h1

/-- The Hopf link with two positive crossings: `a * z * P = z ^ 2 + 1 - a⁻²`, that is
`P = a⁻¹ * z + (a⁻¹ - a⁻³) * z⁻¹` when `z` is invertible. -/
theorem hopf_value (h : IsHomflyPT a z P) :
    (a : R) * z * P ⟨hopf, hopfOrientation⟩ = z ^ 2 + 1 - ((a⁻¹ : Rˣ) : R) ^ 2 := by
  have h1 := h.skein ⟨hopf, hopfOrientation⟩ _ _ Fact.out isSkeinTriple_hopf
  have h2 := h.invariant ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ _ Fact.out Fact.out
    (Or.inr ⟨_, (isOrientedMove_unlink_hopfChanged _).isOrientedReidemeisterMove_of_loops rfl⟩)
  have h3 : P ⟨hopf.resolve (0 : Fin 2) false, hopfSmoothed⟩ = 1 :=
    (h.invariant ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ _ Fact.out Fact.out
      (Or.inr ⟨_, (isOrientedMove_unknot_hopfSmoothed _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (h.unknot _ rfl rfl)
  have h4 := unlink_two_value h ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ rfl rfl
  have ha : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := Units.inv_mul a
  rw [← h2, h3] at h1
  linear_combination z * h1 + ((a⁻¹ : Rˣ) : R) * h4 + ha

/-- The Hopf link with two negative crossings: `a⁻¹ * z * P = a ^ 2 - 1 - z ^ 2`, that is
`P = (a ^ 3 - a) * z⁻¹ - a * z` when `z` is invertible. -/
theorem hopfNeg_value (h : IsHomflyPT a z P) :
    ((a⁻¹ : Rˣ) : R) * z * P ⟨hopf, hopfOrientationNeg⟩ = (a : R) ^ 2 - 1 - z ^ 2 := by
  have h1 := h.skein
    ⟨hopf.crossingChange (0 : Fin 2), hopfOrientationNeg.crossingChange (0 : Fin 2)⟩ _ _ Fact.out
    isSkeinTriple_hopfNeg
  have h2 := h.invariant ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ _ Fact.out Fact.out
    (Or.inr ⟨_, (isOrientedMove_unlink_hopfNegChanged _).isOrientedReidemeisterMove_of_loops rfl⟩)
  have h3 : P ⟨(hopf.crossingChange (0 : Fin 2)).resolve (0 : Fin 2) false, hopfNegSmoothed⟩ = 1 :=
    (h.invariant ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ _ Fact.out Fact.out
      (Or.inr ⟨_, (isOrientedMove_unknot_hopfNegSmoothed _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans
      (h.unknot _ rfl rfl)
  have h4 := unlink_two_value h ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ rfl rfl
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  rw [← h2, h3] at h1
  linear_combination -z * h1 + (a : R) * h4 - ha

/-- The left-handed trefoil has the value `(2 a² - a⁴) + a² z²`, the entry of the knot `3₁` in
the table of HOMFLY polynomials. -/
theorem trefoilLeft_value (h : IsHomflyPT a z P) :
    P ⟨trefoilLeft, trefoilLeftOrientation⟩ =
      2 * (a : R) ^ 2 - (a : R) ^ 4 + (a : R) ^ 2 * z ^ 2 := by
  have h1 := h.skein
    ⟨trefoilLeft.crossingChange (0 : Fin 3), trefoilLeftOrientation.crossingChange (0 : Fin 3)⟩
    _ _ Fact.out isSkeinTriple_trefoilLeft
  have h2 : P ⟨trefoilLeft.crossingChange (0 : Fin 3),
      trefoilLeftOrientation.crossingChange (0 : Fin 3)⟩ = 1 :=
    (h.invariant ⟨kinkNeg, kinkNegOrientation⟩ _ Fact.out Fact.out
      (Or.inr ⟨_, isOrientedMove_kinkNeg_trefoilLeftChanged.isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (kinkNeg_value h)
  have h3 := h.invariant
    ⟨(trefoilLeft.crossingChange (0 : Fin 3)).resolve (0 : Fin 3) false, trefoilLeftSmoothed⟩
    ⟨hopf, hopfOrientationNeg⟩ Fact.out Fact.out
    (Or.inl isoCarrying_trefoilLeftSmoothed)
  have h4 := hopfNeg_value h
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  rw [h2, h3] at h1
  linear_combination (-(a : R)) * h1 - (a : R) ^ 2 * h4 -
    (P ⟨trefoilLeft, trefoilLeftOrientation⟩ - (a : R) * z * P ⟨hopf, hopfOrientationNeg⟩) * ha

/-- The right-handed trefoil has the value `(2 a⁻² - a⁻⁴) + a⁻² z²`, the value of the left-handed
trefoil with `a` replaced by `a⁻¹`. -/
theorem trefoilRight_value (h : IsHomflyPT a z P) :
    P ⟨trefoilRight, trefoilRightOrientation⟩ =
      2 * ((a⁻¹ : Rˣ) : R) ^ 2 - ((a⁻¹ : Rˣ) : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 2 * z ^ 2 := by
  have h1 := h.skein ⟨trefoilRight, trefoilRightOrientation⟩ _ _ Fact.out
    isSkeinTriple_trefoilRight
  have h2 : P ⟨trefoilRight.crossingChange (0 : Fin 3),
      trefoilRightOrientation.crossingChange (0 : Fin 3)⟩ = 1 :=
    (h.invariant ⟨kink, kinkOrientation⟩ _ Fact.out Fact.out
      (Or.inr ⟨_, isOrientedMove_kink_trefoilRightChanged.isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (kink_value h)
  have h3 := h.invariant ⟨trefoilRight.resolve (0 : Fin 3) false, trefoilRightSmoothed⟩
    ⟨hopf, hopfOrientation⟩ Fact.out Fact.out
    (Or.inl isoCarrying_trefoilRightSmoothed)
  have h4 := hopf_value h
  have ha : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := Units.inv_mul a
  rw [h2, h3] at h1
  linear_combination ((a⁻¹ : Rˣ) : R) * h1 + ((a⁻¹ : Rˣ) : R) ^ 2 * h4 -
    (P ⟨trefoilRight, trefoilRightOrientation⟩ +
      ((a⁻¹ : Rˣ) : R) * z * P ⟨hopf, hopfOrientation⟩) * ha

/-- The figure-eight knot has the value `(a⁻² - 1 + a²) - z²`, the entry of the knot `4₁` in the
table of HOMFLY polynomials. -/
theorem figureEight_value (h : IsHomflyPT a z P) :
    P ⟨figureEight, figureEightOrientation⟩ =
      ((a⁻¹ : Rˣ) : R) ^ 2 - 1 + (a : R) ^ 2 - z ^ 2 := by
  have h1 := h.skein ⟨figureEight, figureEightOrientation⟩ _ _ Fact.out
    isSkeinTriple_figureEight
  have h2 : P ⟨twoCrossingUnknot.crossingChange (0 : Fin 2),
      twoCrossingUnknotOrientation.crossingChange (0 : Fin 2)⟩ = 1 :=
    (h.invariant ⟨kinkNeg, kinkNegOrientation⟩ _ Fact.out Fact.out
      (Or.inr ⟨_, isOrientedMove_kinkNeg_twoCrossingUnknotChanged.isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans
      (kinkNeg_value h)
  have h3 : P ⟨figureEight.crossingChange (0 : Fin 4),
      figureEightOrientation.crossingChange (0 : Fin 4)⟩ = 1 :=
    (h.invariant
      ⟨twoCrossingUnknot.crossingChange (0 : Fin 2),
        twoCrossingUnknotOrientation.crossingChange (0 : Fin 2)⟩
      ⟨figureEight.crossingChange (0 : Fin 4), figureEightOrientation.crossingChange (0 : Fin 4)⟩
      Fact.out Fact.out
      (Or.inr ⟨_, isOrientedMove_twoCrossingUnknotChanged_figureEightChanged.isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans h2
  have h4 := h.invariant ⟨hopf, hopfOrientationNeg⟩
    ⟨figureEight.resolve (0 : Fin 4) false, figureEightSmoothed⟩ Fact.out Fact.out
    (Or.inr ⟨_, isOrientedMove_hopf_figureEightSmoothed.isOrientedReidemeisterMove_of_loops rfl⟩)
  have h5 := hopfNeg_value h
  have ha : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := Units.inv_mul a
  rw [h3, ← h4] at h1
  linear_combination ((a⁻¹ : Rˣ) : R) * h1 + h5 -
    P ⟨figureEight, figureEightOrientation⟩ * ha

end Values

section Models

variable {R : Type*} [CommRing R]

/-- The constant function `1` satisfies the relations exactly when `z = a - a⁻¹`: at these
parameters the HOMFLY-PT polynomial of every link is `1`, and at no others. -/
theorem isHomflyPT_one_iff (a : Rˣ) (z : R) :
    IsHomflyPT a z (fun _ => (1 : R)) ↔ z = (a : R) - ((a⁻¹ : Rˣ) : R) := by
  constructor
  · intro h
    obtain ⟨P, M, Z, hs, -⟩ := exists_isSkeinTriple_isPlanar
    have h1 := h.skein P M Z Fact.out hs
    linear_combination -h1
  · intro h
    exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => by rw [h]; ring⟩

/-- The zero function does not satisfy the relations: the round circle must have the
value `1`. -/
theorem not_isHomflyPT_zero [Nontrivial R] (a : Rˣ) (z : R) :
    ¬ IsHomflyPT a z (fun _ => (0 : R)) := fun h =>
  zero_ne_one (unknot_value h fun _ => true)

/-- The powers of a unit `x` with the writhe as exponent satisfy the skein relation with
`z = a * x - a⁻¹ * x⁻¹`. -/
theorem homflySkein_zpow_writhe (a x : Rˣ) :
    HomflySkein a ((a : R) * (x : R) - ((a⁻¹ : Rˣ) : R) * ((x⁻¹ : Rˣ) : R))
      (fun D => ((x ^ D.1.writhe D.2 : Rˣ) : R)) :=
  fun _ _ _ _ h => h.zpow_writhe a x

/-- The powers of a unit `x ≠ 1` with the writhe as exponent satisfy the skein relation and take
the value `1` on the round circle, but they do not satisfy the relations of the HOMFLY-PT
polynomial: the first Reidemeister move changes the writhe. -/
theorem not_isHomflyPT_zpow_writhe (a x : Rˣ) (hx : (x : R) ≠ 1) :
    ¬ IsHomflyPT a ((a : R) * (x : R) - ((a⁻¹ : Rˣ) : R) * ((x⁻¹ : Rˣ) : R))
      (fun D => ((x ^ D.1.writhe D.2 : Rˣ) : R)) := by
  intro h
  have h1 := kink_value h
  have h2 : kink.writhe kinkOrientation = 1 := by decide
  simp only [h2, zpow_one] at h1
  exact hx h1

/-- Base change: the image of a function satisfying the relations under a ring homomorphism `f`
satisfies the relations with the images of the parameters. -/
theorem isHomflyPT_map {S : Type*} [CommRing S] (f : R →+* S) {a : Rˣ} {z : R}
    {P : (Σ D : PD, D.Orientation) → R} (h : IsHomflyPT a z P) :
    IsHomflyPT (Units.map (f : R →* S) a) (f z) (fun D => f (P D)) := by
  refine ⟨fun D D' hD hD' hm => congrArg f (h.invariant D D' hD hD' hm),
    fun D hn hl => by rw [h.unknot D hn hl, map_one], fun Dp Dm D0 hp hs => ?_⟩
  have h1 := congrArg f (h.skein Dp Dm D0 hp hs)
  simpa only [map_sub, map_mul, ← map_inv, Units.coe_map, MonoidHom.coe_coe] using h1

end Models

section Properties

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {P : (Σ D : PD, D.Orientation) → R}

/-- The hypotheses of planarity in the relations cost nothing, the code of every diagram being
planar: a function satisfies the relations exactly when it takes the same value on any two diagrams
that differ by a relabelling or by one Reidemeister move, is `1` on the round circle and satisfies
the skein relation for every skein triple. -/
theorem isHomflyPT_iff_forall :
    IsHomflyPT a z P ↔
      (∀ D D' : Σ D : PD, D.Orientation,
        (IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ D D') →
          P D = P D') ∧
      (∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → P D = 1) ∧
      ∀ Dp Dm D0 : Σ D : PD, D.Orientation, IsSkeinTriple Dp Dm D0 →
        (a : R) * P Dp - ((a⁻¹ : Rˣ) : R) * P Dm = z * P D0 :=
  ⟨fun h => ⟨fun D D' => h.invariant D D' Fact.out Fact.out, h.unknot,
      fun Dp Dm D0 => h.skein Dp Dm D0 Fact.out⟩,
    fun h => ⟨fun D D' _ _ => h.1 D D', h.2.1, fun Dp Dm D0 _ => h.2.2 Dp Dm D0⟩⟩

/-- The value of a diagram does not depend on the directions given to its components without
crossings. -/
theorem value_eq_of_out_eq (h : IsHomflyPT a z P) (D : PD)
    (o o' : D.Orientation) (ho : o.out = o'.out) : P ⟨D, o⟩ = P ⟨D, o'⟩ :=
  h.invariant ⟨D, o⟩ ⟨D, o'⟩ Fact.out Fact.out (Or.inl ⟨rfl, Equiv.refl _, fun _ => 0,
    fun c i => by simp, fun c i => by simp, fun c i => by simp [ho]⟩)

/-- The skein relation at a negative crossing `c` of a diagram `D`, which is then the
diagram `L₋`: `L₊` is `D` with `c` changed and `L₀` is the smoothing of `c` that respects the
directions. -/
theorem skein_of_neg (h : IsHomflyPT a z P) (D : PD) (o : D.Orientation)
    (c : D.Crossing) (b : Bool) (hs : D.sign o c = -1)
    (hb : (D.crossingChange c).orientedState (o.crossingChange c) c = b)
    (o' : ((D.crossingChange c).resolve c b).Orientation)
    (hi : (o.crossingChange c).IsInduced c b o') :
    (a : R) * P ⟨D.crossingChange c, o.crossingChange c⟩ - ((a⁻¹ : Rˣ) : R) * P ⟨D, o⟩ =
      z * P ⟨(D.crossingChange c).resolve c b, o'⟩ :=
  h.skein ⟨D.crossingChange c, o.crossingChange c⟩ ⟨D, o⟩ _ Fact.out
    (isSkeinTriple_of_neg D o c b hs hb o' hi)

/-- The value is the same at the two ends of a sequence of diagrams in which each is obtained
from the one before by a relabelling or by a Reidemeister move, applied in either direction: the
function is an invariant of the link that the diagrams present. -/
theorem value_eq_of_sequence (h : IsHomflyPT a z P) {D D' : Σ D : PD, D.Orientation}
    (hs : Relation.ReflTransGen (fun E E' : Σ D : PD, D.Orientation =>
      IsoCarrying E.1 E'.1 E.2.out E'.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ E E') D D') :
    P D = P D' := by
  induction hs with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (h.invariant _ _ Fact.out Fact.out hstep)

/-- The parameter `z` is determined on the value of two circles: if a function satisfies the
relations for `z` and for `z'`, then `z` and `z'` have the same product with that value. -/
theorem z_mul_unlink_two_eq {z' : R} (h : IsHomflyPT a z P) (h' : IsHomflyPT a z' P)
    (E : Σ D : PD, D.Orientation) (hE : E.1.numCrossings = 0) (hl : E.1.loops = 2) :
    z * P E = z' * P E :=
  (unlink_two_value h E hE hl).trans (unlink_two_value h' E hE hl).symm

end Properties

section Framed

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {P : (Σ D : PD, D.Orientation) → R}

/-- The framed version `a ^ w(L) * P L` of a function `P` with the relations, `w` being the
writhe, satisfies the skein relation without coefficients on the left:
`a ^ w(L₊) * P L₊ - a ^ w(L₋) * P L₋ = z * (a ^ w(L₀) * P L₀)`. -/
theorem framed_skein (h : IsHomflyPT a z P) (Dp Dm D0 : Σ D : PD, D.Orientation)
    (hs : IsSkeinTriple Dp Dm D0) :
    ((a ^ Dp.1.writhe Dp.2 : Rˣ) : R) * P Dp - ((a ^ Dm.1.writhe Dm.2 : Rˣ) : R) * P Dm =
      z * (((a ^ D0.1.writhe D0.2 : Rˣ) : R) * P D0) := by
  have h1 := h.skein Dp Dm D0 Fact.out hs
  have h2 : a ^ (Dp.1.writhe Dp.2 - 2) = a ^ Dp.1.writhe Dp.2 * a⁻¹ * a⁻¹ := by
    rw [zpow_sub, mul_assoc, ← mul_inv, ← sq, zpow_ofNat]
  have h3 : a ^ (Dp.1.writhe Dp.2 - 1) = a ^ Dp.1.writhe Dp.2 * a⁻¹ := by
    rw [zpow_sub, zpow_one]
  have ha : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := Units.inv_mul a
  rw [hs.writhe_minus, hs.writhe_zero, h2, h3]
  simp only [Units.val_mul]
  linear_combination ((a ^ Dp.1.writhe Dp.2 : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) * h1 -
    ((a ^ Dp.1.writhe Dp.2 : Rˣ) : R) * P Dp * ha

/-- The framed version `a ^ w(L) * P L` is multiplied by `a` when a first Reidemeister move adds
a positive curl, and by `a⁻¹` when it adds a negative curl. -/
theorem framed_curl (h : IsHomflyPT a z P) {ccw firstOver : Bool}
    (X Y : Σ D : PD, D.Orientation) (hm : IsOrientedMove (.inl (ccw, firstOver)) X Y) :
    ((a ^ Y.1.writhe Y.2 : Rˣ) : R) * P Y =
      ((a ^ (if (ccw != firstOver) = true then (1 : ℤ) else -1) : Rˣ) : R) *
        (((a ^ X.1.writhe X.2 : Rˣ) : R) * P X) := by
  rw [hm.writhe_curl, ← h.eq_of_isOrientedMove hm, zpow_add,
    Units.val_mul]
  ring

/-- The framed version takes the value `1` on the round circle, `a` on the diagram of the unknot
with one positive crossing and `a⁻¹` on the one with one negative crossing. -/
theorem framed_values (h : IsHomflyPT a z P) :
    ((a ^ (unlink 1).writhe (unlinkOrientation 1 fun _ => true) : Rˣ) : R) *
        P ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ = 1 ∧
      ((a ^ kink.writhe kinkOrientation : Rˣ) : R) * P ⟨kink, kinkOrientation⟩ = a ∧
      ((a ^ kinkNeg.writhe kinkNegOrientation : Rˣ) : R) * P ⟨kinkNeg, kinkNegOrientation⟩ =
        ((a⁻¹ : Rˣ) : R) := by
  have h1 : (unlink 1).writhe (unlinkOrientation 1 fun _ => true) = 0 := by decide
  have h2 : kink.writhe kinkOrientation = 1 := by decide
  have h3 : kinkNeg.writhe kinkNegOrientation = -1 := by decide
  rw [h1, h2, h3, h.unknot _ rfl rfl, kink_value h, kinkNeg_value h]
  simp

end Framed

section Uniqueness

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {P P' : (Σ D : PD, D.Orientation) → R}

/-- The value `P` of a diagram of `k + 1` circles without crossings satisfies
`z ^ k * P = (a - a⁻¹) ^ k`: when `z` is invertible, every further circle multiplies the value
by `(a - a⁻¹) * z⁻¹`. -/
theorem unlink_value (h : IsHomflyPT a z P) (k : ℕ) (E : Σ D : PD, D.Orientation)
    (hE : E.1.numCrossings = 0) (hl : E.1.loops = k + 1) :
    z ^ k * P E = ((a : R) - ((a⁻¹ : Rˣ) : R)) ^ k := by
  induction k generalizing E with
  | zero => rw [pow_zero, pow_zero, one_mul, h.unknot E hE hl]
  | succ k ih =>
    have e := mul_unlink_succ_of_skein (fun X Y _ _ hm => h.eq_of_step hm)
      (fun Dp Dm D0 _ ht => h.skein Dp Dm D0 Fact.out ht) k E.2
      (unlinkOrientation (k + 1) fun _ => true) hE hl rfl rfl
    have e' := ih ⟨unlink (k + 1), unlinkOrientation (k + 1) fun _ => true⟩ rfl rfl
    linear_combination z ^ k * e + ((a : R) - ((a⁻¹ : Rˣ) : R)) * e'

/-- Uniqueness: two functions that satisfy the relations for the same parameters, with `z`
regular, take the same value on every diagram other than the empty one. -/
theorem eq_of_isHomflyPT (hz : IsLeftRegular z) (h : IsHomflyPT a z P) (h' : IsHomflyPT a z P')
    (D : PD) (o : D.Orientation) (hne : 0 < D.numCrossings + D.loops) :
    P ⟨D, o⟩ = P' ⟨D, o⟩ := by
  refine sub_eq_zero.mp (eq_zero_of_isPlanar_of_skein hz (a := a) (Q := fun X => P X - P' X)
    (fun X Y _ _ hm => ?_) (fun X h0 hl => ?_) (fun Dp Dm D0 _ ht => ?_) D o D.isPlanar hne)
  · rw [h.eq_of_step hm, h'.eq_of_step hm]
  · rw [h.unknot X h0 hl, h'.unknot X h0 hl, sub_self]
  · linear_combination h.skein Dp Dm D0 Fact.out ht - h'.skein Dp Dm D0 Fact.out ht

/-- Existence: a function that satisfies the relations with the parameters `a` and `z` exists
exactly when `a - a⁻¹` is a multiple of `z`; the quotient is the value of two circles. -/
theorem exists_isHomflyPT_iff (a : Rˣ) (z : R) :
    (∃ P, IsHomflyPT a z P) ↔ ∃ δ, z * δ = (a : R) - ((a⁻¹ : Rˣ) : R) := by
  constructor
  · rintro ⟨P, h⟩
    exact ⟨P ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩, unlink_two_value h _ rfl rfl⟩
  · rintro ⟨δ, hδ⟩
    refine ⟨Descent.homflyValue a z δ, fun X Y _ _ h => ?_, Descent.homflyValue_unknot,
      fun Dp Dm D0 _ => Descent.homflyValue_skein hδ Dp Dm D0 Dp.1.isPlanar⟩
    rcases h with h | ⟨τ, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact Descent.homflyValue_eq_of_move hδ X Y X.1.isPlanar Y.1.isPlanar (Or.inl h)
    · exact Descent.homflyValue_eq_of_move hδ X Y X.1.isPlanar Y.1.isPlanar (Or.inr ⟨τ, h⟩)
    · exact (Descent.homflyValue_eq_of_move hδ Y X Y.1.isPlanar X.1.isPlanar (Or.inr ⟨τ, h⟩)).symm

/-- No function satisfies the relations with `z = 0` unless `a = a⁻¹`. -/
theorem not_exists_isHomflyPT_zero (a : Rˣ) (ha : (a : R) ≠ ((a⁻¹ : Rˣ) : R)) :
    ¬ ∃ P, IsHomflyPT a (0 : R) P := by
  rw [exists_isHomflyPT_iff]
  rintro ⟨δ, hδ⟩
  rw [zero_mul] at hδ
  exact ha (sub_eq_zero.mp hδ.symm)

/-- Existence and uniqueness: when `z` is invertible there is a function that satisfies the
relations, and every function that satisfies them agrees with it on every diagram other than the
empty one. -/
theorem exists_isHomflyPT_of_isUnit (a : Rˣ) {z : R} (hz : IsUnit z) :
    ∃ P, IsHomflyPT a z P ∧ ∀ P', IsHomflyPT a z P' → ∀ (D : PD) (o : D.Orientation),
      0 < D.numCrossings + D.loops → P' ⟨D, o⟩ = P ⟨D, o⟩ := by
  obtain ⟨u, rfl⟩ := hz
  obtain ⟨P, h⟩ := (exists_isHomflyPT_iff a (u : R)).mpr
    ⟨((u⁻¹ : Rˣ) : R) * ((a : R) - ((a⁻¹ : Rˣ) : R)), by rw [← mul_assoc, u.mul_inv, one_mul]⟩
  exact ⟨P, h, fun P' h' D o hne => eq_of_isHomflyPT u.isUnit.isRegular.left h' h D o hne⟩

end Uniqueness

section Laurent

open LaurentPolynomial

/-- **The HOMFLY-PT polynomial.**  With values in the Laurent polynomials in `a` and `z` over the
integers, `a` the constant `C (T 1)` and `z` the variable `T 1`, there is a function that
satisfies the relations, and every function that satisfies them agrees with it on every diagram
other than the empty one. -/
theorem exists_isHomflyPT_laurent (a : (ℤ[T;T⁻¹][T;T⁻¹])ˣ)
    (_ : (a : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1)) :
    ∃ P, IsHomflyPT a (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) P ∧
      ∀ P', IsHomflyPT a (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) P' → ∀ (D : PD) (o : D.Orientation),
        0 < D.numCrossings + D.loops → P' ⟨D, o⟩ = P ⟨D, o⟩ :=
  exists_isHomflyPT_of_isUnit a (isUnit_T 1)

end Laurent

section Conway

open LaurentPolynomial

variable {R : Type*} [CommRing R] {z : R} {P : (Σ D : PD, D.Orientation) → R}

/-- The Conway polynomial, the case `a = 1`: two circles have the value `0` when `z` is
regular. -/
theorem unlink_two_value_conway (hz : IsLeftRegular z) (h : IsHomflyPT 1 z P)
    (E : Σ D : PD, D.Orientation) (hE : E.1.numCrossings = 0) (hl : E.1.loops = 2) : P E = 0 := by
  refine hz ?_
  change z * P E = z * 0
  rw [unlink_two_value h E hE hl, inv_one, Units.val_one, sub_self, mul_zero]

/-- The Conway polynomial of the Hopf link with two positive crossings is `z`, when `z` is
regular. -/
theorem hopf_value_conway (hz : IsLeftRegular z) (h : IsHomflyPT 1 z P) :
    P ⟨hopf, hopfOrientation⟩ = z := by
  refine hz ?_
  have e := hopf_value h
  rw [inv_one, Units.val_one] at e
  change z * P ⟨hopf, hopfOrientation⟩ = z * z
  linear_combination e

/-- The Conway polynomial of the trefoil is `1 + z ^ 2`. -/
theorem trefoilLeft_value_conway (h : IsHomflyPT 1 z P) :
    P ⟨trefoilLeft, trefoilLeftOrientation⟩ = 1 + z ^ 2 := by
  rw [trefoilLeft_value h, Units.val_one]
  ring

/-- The Conway polynomial of the figure-eight knot is `1 - z ^ 2`. -/
theorem figureEight_value_conway (h : IsHomflyPT 1 z P) :
    P ⟨figureEight, figureEightOrientation⟩ = 1 - z ^ 2 := by
  rw [figureEight_value h, inv_one, Units.val_one]
  ring

/-- The Alexander polynomial, the case `a = 1` and `z = t ^ (1 / 2) - t ^ (-1 / 2)`, of the
trefoil is `t - 1 + t⁻¹`; the variable `T` is `t ^ (1 / 2)`. -/
theorem trefoilLeft_value_alexander {P : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹]}
    (h : IsHomflyPT 1 (T 1 - T (-1)) P) :
    P ⟨trefoilLeft, trefoilLeftOrientation⟩ = T 2 - 1 + T (-2) := by
  have hz : (T 1 - T (-1) : ℤ[T;T⁻¹]) ^ 2 = T 2 - 2 + T (-2) := by
    rw [sub_sq, T_pow, T_pow, mul_assoc, ← T_add]
    norm_num
  rw [trefoilLeft_value_conway h, hz]
  ring

/-- The Alexander polynomial of the figure-eight knot is `-t + 3 - t⁻¹`. -/
theorem figureEight_value_alexander {P : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹]}
    (h : IsHomflyPT 1 (T 1 - T (-1)) P) :
    P ⟨figureEight, figureEightOrientation⟩ = -T 2 + 3 - T (-2) := by
  have hz : (T 1 - T (-1) : ℤ[T;T⁻¹]) ^ 2 = T 2 - 2 + T (-2) := by
    rw [sub_sq, T_pow, T_pow, mul_assoc, ← T_add]
    norm_num
  rw [figureEight_value_conway h, hz]
  ring

end Conway

section Jones

open LaurentPolynomial

/-- **The Jones polynomial is a value of the HOMFLY-PT polynomial.**  The Jones state sum at a
unit `x` of a commutative ring, `x` standing for `t ^ (1 / 2)`, satisfies the HOMFLY-PT relations
with `a = x⁻² = t⁻¹` and `z = x - x⁻¹ = t ^ (1 / 2) - t ^ (-1 / 2)`. -/
theorem isHomflyPT_jonesAt {R : Type*} [CommRing R] (x : Rˣ) :
    IsHomflyPT (x⁻¹ ^ 2) ((x : R) - ((x⁻¹ : Rˣ) : R)) fun D => jonesAt x D.1 D.2 :=
  ⟨fun _ _ _ _ h => h.elim (jonesAt_eq_of_isoCarrying x) fun ⟨_, hm⟩ =>
      hm.elim (fun hm' => jonesAt_eq_of_isOrientedMove x hm'.1) fun hm' =>
        (jonesAt_eq_of_isOrientedMove x hm'.1).symm,
    fun D h0 h1 => by rw [jonesAt_of_crossingless x D.1 D.2 h0, h1, pow_zero],
    fun _ _ _ _ h => jonesAt_skein_units x h⟩

/-- The Jones polynomial, a Laurent polynomial in `T = t ^ (1 / 2)`, satisfies the HOMFLY-PT
relations with `a = t⁻¹` and `z = t ^ (1 / 2) - t ^ (-1 / 2)`. -/
theorem isHomflyPT_jones (a : (ℤ[T;T⁻¹])ˣ) (ha : (a : ℤ[T;T⁻¹]) = T (-2)) :
    IsHomflyPT a (T 1 - T (-1)) fun D => jones D.1 D.2 := by
  have h := isHomflyPT_jonesAt (isUnit_T (R := ℤ) 1).unit
  have ha' : a = (isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2 := by
    ext
    rw [ha, Units.val_pow_eq_pow_val, inv_unit_T, T_pow]
    norm_num
  rw [ha']
  rw [inv_unit_T, IsUnit.unit_spec] at h
  exact h

/-- With `a = t⁻¹` and `z = t ^ (1 / 2) - t ^ (-1 / 2)` the relations give the left-handed trefoil
the value `t⁻¹ + t⁻³ - t⁻⁴`, its Jones polynomial in the tables. -/
theorem trefoilLeft_value_jones {P : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹]} (a : (ℤ[T;T⁻¹])ˣ)
    (ha : (a : ℤ[T;T⁻¹]) = T (-2)) (h : IsHomflyPT a (T 1 - T (-1)) P) :
    P ⟨trefoilLeft, trefoilLeftOrientation⟩ = T (-2) + T (-6) - T (-8) := by
  have hz : (T 1 - T (-1) : ℤ[T;T⁻¹]) ^ 2 = T 2 - 2 + T (-2) := by
    rw [sub_sq, T_pow, T_pow, mul_assoc, ← T_add]
    norm_num
  have e1 : (T (-4) : ℤ[T;T⁻¹]) * T 2 = T (-2) := by rw [← T_add]; norm_num
  have e2 : (T (-4) : ℤ[T;T⁻¹]) * T (-2) = T (-6) := by rw [← T_add]; norm_num
  have e3 : (T (-2) : ℤ[T;T⁻¹]) ^ 2 = T (-4) := by rw [T_pow]; norm_num
  have e4 : (T (-2) : ℤ[T;T⁻¹]) ^ 4 = T (-8) := by rw [T_pow]; norm_num
  rw [trefoilLeft_value h, ha, hz, e3, e4]
  linear_combination e1 + e2

/-- A function that satisfies the relations with `a = t⁻¹` and `z = t ^ (1 / 2) - t ^ (-1 / 2)`
agrees with the Jones polynomial on the left-handed trefoil. -/
theorem trefoilLeft_value_eq_jones {P : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹]}
    (a : (ℤ[T;T⁻¹])ˣ) (ha : (a : ℤ[T;T⁻¹]) = T (-2)) (h : IsHomflyPT a (T 1 - T (-1)) P) :
    P ⟨trefoilLeft, trefoilLeftOrientation⟩ = jones trefoilLeft trefoilLeftOrientation :=
  (trefoilLeft_value_jones a ha h).trans (trefoilLeft_value_jones a ha (isHomflyPT_jones a ha)).symm

end Jones

end HomflySanity

end LinkPoly
