/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CapExchange
import Canon.Lemmas.Skein.Cut.CapLeg
import Canon.Lemmas.Skein.Cut.CapReduce
import Canon.Lemmas.Skein.Cut.HeightExchange
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleGluingUnique
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.TurnBackArcValue

/-!
# The cup move in normal form and the state sum of a cut

Let `j` cut the oriented surface `S` along the wall `W`, and let `T`, `T'` be the two members of
a cup move in normal form at the wall (`Skein.StatedTangle.IsWallCapMove`): the cap beside the
wall and the cap pushed through the wall.  The lifts of `T'` are the lifts of `T` with two more
states `μ`, `ν`, on the two new wall ends.  In the cut surface such a lift `Y μ ν` is a *leg
tangle* together with a returning arc at the boundary, whose value is that of a trivial arc (for
the sign `-1`) or of the reflected trivial arc (for the sign `1`); it vanishes unless
`μ ≠ ν`.  The two remaining leg tangles are, in the other half of the chart, two strands ending
on the boundary, where the lift `X` of `T` is a cap:

* for the sign `1` the ends of the strands are in positive order, and the defining relation of
  the exchange of states writes the class of `X` through the two leg tangles, with the
  coefficients that the returning arcs give;
* for the sign `-1` the ends of the strands are in negative order; the height exchange of two
  consecutive ends writes the two leg tangles through tangles with the ends in positive order,
  and then the exchange of states applies as before.

In both cases the sum over `μ`, `ν` of the classes of the `Y μ ν` is the class of `X`.

## Main statements

* `Skein.arcCoeff_self`, `Skein.arcCoeff_one_neg_one`, `Skein.arcCoeff_neg_one_one`: the values
  of a trivial arc.
* `Skein.IsCapMoveLift.disjoint_ends_neg`: no end of the lift of the cap lies in the half-box
  where it is the standard cap.
* `Skein.IsCapMoveLift.sum_mk_eq_of_one`, `Skein.IsCapMoveLift.sum_mk_eq_of_neg_one`: the classes
  of the lifts of the finger add up to the class of the lift of the cap.
* `Skein.IsWallCut.finsum_lifts_eq_of_isWallCapMove`: the two members of a cup move in normal
  form have the same sum of lifts.

-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein

variable {R : Type*} [CommRing R] {r : Rˣ}

/-! ### The values of a trivial arc -/

/-- A trivial arc with equal states on its two ends has the value `0`. -/
theorem arcCoeff_self (r : Rˣ) (μ : ℤˣ) : arcCoeff r μ μ = (0 : R) :=
  if_pos rfl

/-- A trivial arc with the states `(+, -)` on its higher and its lower end has the value
`r⁻¹`. -/
theorem arcCoeff_one_neg_one (r : Rˣ) : arcCoeff r 1 (-1) = ((r⁻¹ : Rˣ) : R) := by
  unfold arcCoeff
  rw [if_neg (by decide), if_pos rfl]

/-- A trivial arc with the states `(-, +)` on its higher and its lower end has the value
`-r⁻⁵`. -/
theorem arcCoeff_neg_one_one (r : Rˣ) : arcCoeff r (-1) 1 = -(((r⁻¹) ^ 5 : Rˣ) : R) := by
  unfold arcCoeff
  rw [if_neg (by decide), if_neg (by decide)]

/-! ### The algebra of the two signs -/

/-- The algebra of the cup move of sign `1`: with `y = x⁻¹`, the exchange of states
`Pmp = x⁴ Ppm + y C` and the values `-x⁶ · y` and `-x⁶ · (-y⁵)` of the returning arcs give the
class `C` of the cap. -/
private theorem cap_algebra_one {M : Type*} [AddCommGroup M] [Module R M] (x y : R)
    (hxy : x * y = 1) (Pmp Ppm C A B : M) (hSX : Pmp = x ^ 4 • Ppm + y • C) :
    (-(x ^ 6) * 0) • A + (-(x ^ 6) * y) • Ppm + ((-(x ^ 6) * -(y ^ 5)) • Pmp +
      (-(x ^ 6) * 0) • B) = C := by
  subst hSX
  have h5 : x ^ 6 * y ^ 5 = x := by
    calc x ^ 6 * y ^ 5 = x * (x * y) ^ 5 := by ring
      _ = x := by rw [hxy]; ring
  have h1 : x ^ 6 * y = x ^ 5 := by
    calc x ^ 6 * y = x ^ 5 * (x * y) := by ring
      _ = x ^ 5 := by rw [hxy]; ring
  have e : (-(x ^ 6) * 0) • A + (-(x ^ 6) * y) • Ppm +
      ((-(x ^ 6) * -(y ^ 5)) • (x ^ 4 • Ppm + y • C) + (-(x ^ 6) * 0) • B) =
      (-(x ^ 6 * y) + x ^ 6 * y ^ 5 * x ^ 4) • Ppm + (x ^ 6 * y ^ 5 * y) • C := by
    module
  rw [e, h5, h1, hxy]
  have : -(x ^ 5) + x * x ^ 4 = 0 := by ring
  rw [this, zero_smul, zero_add, one_smul]

/-- The algebra of the cup move of sign `-1`: with `y = x⁻¹`, the exchange of states
`Pmp = x⁴ Ppm + y C`, the height exchange `Npm = (y² - x⁶) Ppm + x² Pmp`, `Nmp = x² Ppm` and the
values `y` and `-y⁵` of the returning arcs give the class `C` of the cap. -/
private theorem cap_algebra_neg_one {M : Type*} [AddCommGroup M] [Module R M] (x y : R)
    (hxy : x * y = 1) (Pmp Ppm Npm Nmp C A B : M) (hSX : Pmp = x ^ 4 • Ppm + y • C)
    (h1 : Npm = (y ^ 2 - x ^ 6) • Ppm + x ^ 2 • Pmp) (h2 : Nmp = x ^ 2 • Ppm) :
    (0 : R) • A + y • Npm + ((-(y ^ 5)) • Nmp + (0 : R) • B) = C := by
  subst h1 h2 hSX
  have e : (0 : R) • A + y • ((y ^ 2 - x ^ 6) • Ppm + x ^ 2 • (x ^ 4 • Ppm + y • C)) +
      ((-(y ^ 5)) • (x ^ 2 • Ppm) + (0 : R) • B) =
      (y * (y ^ 2 - x ^ 6) + y * x ^ 2 * x ^ 4 - y ^ 5 * x ^ 2) • Ppm +
        (y * x ^ 2 * y) • C := by
    module
  rw [e]
  have a1 : y * x ^ 2 * y = 1 := by
    calc y * x ^ 2 * y = (x * y) ^ 2 := by ring
      _ = 1 := by rw [hxy]; ring
  have a2 : y * (y ^ 2 - x ^ 6) + y * x ^ 2 * x ^ 4 - y ^ 5 * x ^ 2 = 0 := by
    have : y ^ 5 * x ^ 2 = y ^ 3 := by
      calc y ^ 5 * x ^ 2 = y ^ 3 * (x * y) ^ 2 := by ring
        _ = y ^ 3 := by rw [hxy]; ring
    rw [this]
    ring
  rw [a1, a2, zero_smul, zero_add, one_smul]

/-! ### Downstairs: the lifts in one oriented surface with boundary -/

section Down

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψp ψm : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {ε : ℝ} {X : StatedSurfaceTangle (𝓡∂ 2) S}
  {Y : ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S}

/-- No end of the lift of the cap lies in the half-box of the chart `ψm`: there the lift is the
standard cap, which does not meet the boundary. -/
theorem IsCapMoveLift.disjoint_ends_neg (h : IsCapMoveLift o ψp ψm f ε X Y) (l : ℤˣ) :
    Disjoint (X.1.2 l) (Prod.map ψm f '' standardHalfBall) := by
  rw [Set.disjoint_left]
  intro p hp hbox
  have hpX : p ∈ X.1.1 := (X.ends_subset_inter_boundary l hp).1
  have hpb : p.1 ∈ (𝓡∂ 2).boundary S := X.fst_mem_of_mem_ends hp
  have hcap : p ∈ Prod.map ψm f '' (endCap ∩ standardHalfBall) := by
    rw [← h.inter_neg]
    exact ⟨hpX, hbox⟩
  obtain ⟨q, ⟨⟨hq, -⟩, -⟩, rfl⟩ := hcap
  have h0 : q.1.1 0 = 0 := (h.isOrientedHalfDisc_neg.2.2.2 q.1).1 hpb
  rw [h0, sub_zero, Real.smoothTransition.one_of_one_le (by norm_num)] at hq
  nlinarith [mul_self_nonneg (q.1.1 1)]

/-- **The cup move of sign `1`, downstairs.**  For lifts of the two members of a cup move in
normal form of sign `1`, the classes of the lifts of the finger, over the states of the two new
wall ends, add up to the class of the lift of the cap: the returning arcs have the values of the
reflected arc, and the leg tangles and the cap are related by the state exchange relation. -/
theorem IsCapMoveLift.sum_mk_eq_of_one [T2Space S] (h : IsCapMoveLift o ψp ψm f 1 X Y) :
    ∑ μ : ℤˣ, ∑ ν : ℤˣ, StatedSkein.mk o R r (Y μ ν) = StatedSkein.mk o R r X := by
  choose L hL1 hL2 hL3 using fun μ ν => h.exists_isTurnArcUnion (Or.inl rfl) μ ν
  have hSE := StatedSkein.mk_stateExchange (R := R) (r := r) (h.isStateExchange hL2 hL3)
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
  simp only [huniv, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide)]
  rw [StatedSkein.mk_turnArc_one (hL1 1 1), StatedSkein.mk_turnArc_one (hL1 1 (-1)),
    StatedSkein.mk_turnArc_one (hL1 (-1) 1), StatedSkein.mk_turnArc_one (hL1 (-1) (-1)),
    arcCoeff_self, arcCoeff_self, arcCoeff_one_neg_one, arcCoeff_neg_one_one]
  simp only [Units.val_pow_eq_pow_val] at hSE ⊢
  exact cap_algebra_one (r : R) ((r⁻¹ : Rˣ) : R) (by simp) _ _ _ _ _ hSE

/-- **The cup move of sign `-1`, downstairs.**  For lifts of the two members of a cup move in
normal form of sign `-1`, the classes of the lifts of the finger, over the states of the two new
wall ends, add up to the class of the lift of the cap: the returning arcs have the values of the
trivial arc, the leg tangles, whose ends are in negative order, are expressed by the height
exchange of two consecutive ends (`Skein.StatedSkein.exists_endStrands_of_endStrandsNeg`) through
tangles with the ends in positive order, and these and the cap are related by the state exchange
relation. -/
theorem IsCapMoveLift.sum_mk_eq_of_neg_one [T2Space S] (h : IsCapMoveLift o ψp ψm f (-1) X Y) :
    ∑ μ : ℤˣ, ∑ ν : ℤˣ, StatedSkein.mk o R r (Y μ ν) = StatedSkein.mk o R r X := by
  choose L hL1 hL2 hL3 using fun μ ν => h.exists_isTurnArcUnion (Or.inr rfl) μ ν
  simp only [neg_neg] at hL3
  have hpic : {p : EuclideanHalfSpace 2 × ℝ |
      ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallCapFinger (-1)} = endStrandsNeg :=
    Set.ext fun p => mem_wallCapFinger_neg_one_neg_iff p
  have hbox : ∀ μ ν, (L μ ν).1.1 ∩ Prod.map ψm f '' standardHalfBall =
      Prod.map ψm f '' (endStrandsNeg ∩ standardHalfBall) := fun μ ν => by
    rw [h.leg_inter_neg (hL2 μ ν), hpic]
  have hdiff : ∀ μ ν, (L μ ν).1.1 \ Prod.map ψm f '' standardHalfBall =
      X.1.1 \ Prod.map ψm f '' standardHalfBall := fun μ ν => h.leg_diff_neg (hL2 μ ν)
  have hfst : ∀ μ ν, (L μ ν).1.1 = (L 1 1).1.1 := fun μ ν => by
    rw [hL2 μ ν, hL2 1 1, h.fst_eq μ ν 1 1]
  have hno : NoEndBetween (𝓡∂ 2) ((L 1 1).1.1 \ Prod.map ψm f '' standardHalfBall) (ψm 0)
      (Prod.map ψm f '' turnEndLower 1) (Prod.map ψm f '' turnEndUpper 1) := by
    rw [hdiff 1 1]
    exact fun p hp => h.noEndBetween_neg 1 p hp.1
  obtain ⟨P, hP1, hP2, hP3⟩ := StatedSkein.exists_endStrands_of_endStrandsNeg o R r
    h.isOrientedHalfDisc_neg h.isHeightChange (hbox 1 1) hno ⟨1, 1, hL3 1 1⟩ h.disjoint_ends_neg
  -- the tangles with the ends in positive order and the cap
  have hlow : turnEndLower (-1) = lowerEnd := by
    ext p
    simp only [mem_ofPred_eq, neg_neg]
  have hSE : StatedTangle.IsStateExchange o (-1) 1 (P (-1) 1) (P 1 (-1)) X := by
    have himg : Prod.map ψm f '' (endStrands ∩ standardHalfBall) ⊆
        Prod.map ψm f '' standardHalfBall := image_mono inter_subset_right
    refine ⟨ψm, f, h.isOrientedHalfDisc_neg, h.isHeightChange, ?_, h.inter_neg, ?_, ?_, ?_,
      hP2 (-1) 1, hP2 1 (-1)⟩
    · rw [hP1, union_inter_distrib_right, sdiff_inter_self, empty_union,
        inter_eq_left.2 himg]
    · rw [hP1, union_sdiff_distrib, sdiff_sdiff, union_self, sdiff_eq_empty.2 himg, union_empty,
        hdiff 1 1]
    · rw [hP1, hP1]
    · have := h.noEndBetween_neg (-1)
      rwa [hlow] at this
  have hSE' := StatedSkein.mk_stateExchange (R := R) (r := r) hSE
  have h1 := (hP3 (L 1 (-1)) (hfst 1 (-1))).2.2.2 (hL3 1 (-1))
  have h2 := (hP3 (L (-1) 1) (hfst (-1) 1)).2.2.1 (hL3 (-1) 1)
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
  simp only [huniv, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide)]
  rw [StatedSkein.mk_turnArc_neg_one (hL1 1 1), StatedSkein.mk_turnArc_neg_one (hL1 1 (-1)),
    StatedSkein.mk_turnArc_neg_one (hL1 (-1) 1), StatedSkein.mk_turnArc_neg_one (hL1 (-1) (-1)),
    arcCoeff_self, arcCoeff_self, arcCoeff_one_neg_one, arcCoeff_neg_one_one]
  have hinv : (((r ^ 2)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  simp only [Units.val_pow_eq_pow_val, hinv] at hSE' h1 h2 ⊢
  exact cap_algebra_neg_one (r : R) ((r⁻¹ : Rˣ) : R) (by simp) _ _ _ _ _ _ _ hSE' h1 h2

end Down

/-! ### The cut -/

section Cut

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₁ → S} {W : Set S}

open IsSplittingHom

/-- **The cup move in normal form and the state sum of a cut.**  Let `j` cut the oriented
surface `S` along the wall `W`, and let the stated tangles `T` and `T'`, transverse to the wall,
be the two members of a cup move in normal form.  Then the sums of the classes of the lifts of
`T` and of `T'`, in the stated skein module of the cut surface, are equal. -/
theorem IsWallCut.finsum_lifts_eq_of_isWallCapMove [T2Space S₁] (h : IsWallCut o₁ o j W)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {T T' : StatedSurfaceTangle (𝓡∂ 2) S}
    (hT : T.IsWallTransverse W) (hT' : T'.IsWallTransverse W)
    (hm : StatedTangle.IsWallCapMove o W ε T T') :
    ∑ᶠ T₁ ∈ lifts j T, StatedSkein.mk o₁ R r T₁ =
      ∑ᶠ T₁ ∈ lifts j T', StatedSkein.mk o₁ R r T₁ := by
  obtain ⟨ψp, ψm, f, Y, hY, hsum⟩ := h.exists_isCapMoveLift hε hT hT' hm
  rw [hsum (StatedSkein.mk o₁ R r)]
  refine finsum_mem_congr rfl fun T₁ hT₁ => ?_
  rcases hε with rfl | rfl
  · exact ((hY T₁ hT₁).sum_mk_eq_of_one).symm
  · exact ((hY T₁ hT₁).sum_mk_eq_of_neg_one).symm

end Cut

end Skein
