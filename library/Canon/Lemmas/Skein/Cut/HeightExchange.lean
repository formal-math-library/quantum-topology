/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CrossSlide
import Canon.Lemmas.Skein.Cut.CrossSurgery
import Canon.Lemmas.Skein.Cut.CrossArc
import Canon.Lemmas.Skein.Cut.CrossCapIsotopy
import Canon.Lemmas.Skein.Wall.CapExists
import Canon.Lemmas.Skein.EndRelabel
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Lemmas.Skein.BoundaryOrder

/-!
# The height exchange of two ends at the boundary

Two strands of a stated tangle which end on the same boundary component at consecutive ends can
be slid past each other along the boundary.  In the stated skein module the result is a
combination of the tangles with the two ends in the other order: this is the height exchange of
Lê's stated skein algebras, here for the standard pictures in a chart of the surface at a
boundary point.  The tangle `T` is the two strands `Skein.endStrandsNeg`, whose ends are in
negative order, and the tangles `P μ ν` are the standard strands `Skein.endStrands`, whose ends
are in positive order, with the states `μ` on the higher and `ν` on the lower end.  With `q = r²`
the classes satisfy

* `[T(μ, μ)] = q⁻¹ [P(μ, μ)]`,
* `[T(-, +)] = q [P(+, -)]`,
* `[T(+, -)] = (q⁻¹ - q³) [P(+, -)] + q [P(-, +)]`.

The proof slides the two ends past each other, which makes the strands cross once
(`Skein.KRel.exists_isotopicB_crossStrands`), and resolves the crossing
(`Skein.StatedTangle.exists_isSkeinTriple_crossStrands`): one smoothing is the standard
strands, the other is a cap together with an arc returning to the boundary
(`Skein.StatedSkein.mk_union_crossArc`), and the cap is expressed by the standard strands through
the exchange of states (`Skein.StatedSkein.mk_stateExchange`).

## Main statements

* `Skein.StatedTangle.exists_isSkeinTriple_of_endStrandsNeg`: the slide and the resolution of
  the crossing.
* `Skein.StatedSkein.exists_endStrands_of_endStrandsNeg`: the height exchange.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-! ### The pictures -/

/-- The arc of the crossing lies in the standard half-ball. -/
theorem crossArc_subset_standardHalfBall : crossArc ⊆ standardHalfBall := by
  rintro p ⟨s, h0, h1, h2⟩
  have hs := one_le_smoothAbs s
  have hst0 := Real.smoothTransition.nonneg (-(3 / 8) - s / 16)
  have hst1 := Real.smoothTransition.le_one (-(3 / 8) - s / 16)
  have hp0 : 0 ≤ p.1.1 0 := p.1.2
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · simp only [Fin.zero_eta]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · simp only [Fin.mk_one]
      rw [h1, twistCoord]
      set D := smoothAbs s * smoothAbs s + s * s +
        Real.smoothTransition (2 - smoothAbs s * smoothAbs s) with hD
      have hD0 : s * s ≤ D := by
        have := Real.smoothTransition.nonneg (2 - smoothAbs s * smoothAbs s)
        nlinarith [mul_self_nonneg (smoothAbs s)]
      have hsq : |s| ≤ Real.sqrt D := by
        rw [← Real.sqrt_mul_self_eq_abs]
        exact Real.sqrt_le_sqrt hD0
      have h2le : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have h20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      rcases eq_or_lt_of_le (Real.sqrt_nonneg D) with h | h
      · rw [← h, div_zero, abs_zero]
        norm_num
      · rw [abs_div, abs_mul, abs_of_nonneg h20, abs_of_pos h, div_le_iff₀ h]
        nlinarith [abs_nonneg s]
  · have := abs_le.1 h2
    exact ⟨by linarith, by linarith⟩

/-- The cap of the crossing lies over the part `x₀ > 7/5` of the half-plane. -/
theorem lt_of_mem_crossCap {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ crossCap) :
    7 / 5 < p.1.1 0 := by
  obtain ⟨s, h0, -, -⟩ := hp
  have hs := one_le_smoothAbs s
  rw [h0]
  linarith

/-! ### The slide and the resolution of the crossing -/

/-- **The slide and the resolution of the crossing.**  Let the stated tangle `T` be the two
strands `endStrandsNeg` in the box of the half-disc chart `ψ × f`, with the labels `μ`, `ν` on
its higher and lower end there, and let `E` be the state of its other ends.  Then `T` is isotopic
to the first member `X` of a skein triple `(X, TA, TB)` in which `TA` is the cap and the
returning arc (`crossCap ∪ crossArc`) and `TB` the standard strands (`endStrands`) in the box,
both being `T` outside the box and carrying the state `E` with the labels `μ` on `upperEnd` and
`ν` on `lowerEnd`. -/
theorem StatedTangle.exists_isSkeinTriple_of_endStrandsNeg [T2Space S]
    {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) {T : StatedSurfaceTangle I S}
    {E : ℤˣ → Set (S × ℝ)} {μ ν : ℤˣ}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrandsNeg ∩ standardHalfBall))
    (hE : T.1.2 =
      addEnds E (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1) μ ν)
    (hEout : ∀ l, Disjoint (E l) (Prod.map ψ f '' standardHalfBall)) :
    ∃ X TA TB : StatedSurfaceTangle I S, T.IsotopicB X ∧
      StatedTangle.IsSkeinTriple o X TA TB ∧
      TA.1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' ((crossCap ∪ crossArc) ∩ standardHalfBall) ∧
      TB.1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' (endStrands ∩ standardHalfBall) ∧
      TA.1.2 = addEnds E (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν ∧
      TB.1.2 = addEnds E (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν := by
  obtain ⟨TX, hiso, hTX1, hTX2, hTXst, n, m, c, a, σ, h, j, e, rfl, hup, hlo⟩ :=
    KRel.exists_isotopicB_crossStrands hψ hf hT
  obtain ⟨TA, TB, hTA1, hTB1, hTA2, hTB2, htri⟩ :=
    StatedTangle.exists_isSkeinTriple_crossStrands (o := o) hψ hf h σ hTX1 hup hlo
  have hst := hTXst E μ ν hEout hE
  refine ⟨_, TA, TB, hiso, htri, ?_, ?_, hTA2.trans hst, hTB2.trans hst⟩
  · rw [hTA1, ← hTX2]
    rfl
  · rw [hTB1, ← hTX2]
    rfl

/-! ### The height exchange -/

/-- The algebra of the height exchange, states `(-, +)`. -/
private theorem heightExchange_neg_pos {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (x y : R) (hxy : x * y = 1) (Pmp Ppm C : M) (hSX : Pmp = x ^ 4 • Ppm + y • C) :
    x ^ 2 • (-(y ^ 5)) • C + y ^ 2 • Pmp = x ^ 2 • Ppm := by
  subst hSX
  have e : x ^ 2 • (-(y ^ 5)) • C + y ^ 2 • (x ^ 4 • Ppm + y • C) =
      (y ^ 2 * x ^ 4) • Ppm + (y ^ 3 - x ^ 2 * y ^ 5) • C := by
    module
  have h1 : y ^ 2 * x ^ 4 = x ^ 2 := by
    calc y ^ 2 * x ^ 4 = x ^ 2 * (x * y) ^ 2 := by ring
      _ = x ^ 2 := by rw [hxy]; ring
  have h2 : y ^ 3 - x ^ 2 * y ^ 5 = 0 := by
    have : x ^ 2 * y ^ 5 = y ^ 3 := by
      calc x ^ 2 * y ^ 5 = y ^ 3 * (x * y) ^ 2 := by ring
        _ = y ^ 3 := by rw [hxy]; ring
    rw [this, sub_self]
  rw [e, h1, h2, zero_smul, add_zero]

/-- The algebra of the height exchange, states `(+, -)`. -/
private theorem heightExchange_pos_neg {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (x y : R) (Pmp Ppm C : M) (hSX : Pmp = x ^ 4 • Ppm + y • C) :
    x ^ 2 • y • C + y ^ 2 • Ppm = (y ^ 2 - x ^ 6) • Ppm + x ^ 2 • Pmp := by
  subst hSX
  have e : (y ^ 2 - x ^ 6) • Ppm + x ^ 2 • (x ^ 4 • Ppm + y • C) =
      y ^ 2 • Ppm + (x ^ 2 * y) • C := by
    module
  rw [e, smul_smul, add_comm]

/-- **The height exchange of two ends at the boundary.**  Let the stated tangle `T` be the two
strands `endStrandsNeg` in the box of the half-disc chart `ψ × f`, whose ends `turnEndUpper 1`
(the higher one) and `turnEndLower 1` are in negative order, with no other end of `T` on the same
boundary component between them, and let `E` be the state of the other ends of `T`, none of
which lies in the box.  Then there are stated tangles `P μ ν`, for all states `μ`, `ν`, which
are the standard strands `endStrands` in the box and `T` outside, with the state `E` and the
states `μ` on `upperEnd` and `ν` on `lowerEnd`, such that every stated tangle `T'` with the bands
of `T`, the state `E` and the states `μ` on the higher and `ν` on the lower end in the box has
the class, for `q = r²`:

* `q⁻¹ [P μ μ]` if `μ = ν`;
* `q [P + -]` for the states `(-, +)`;
* `(q⁻¹ - q³) [P + -] + q [P - +]` for the states `(+, -)`. -/
theorem StatedSkein.exists_endStrands_of_endStrandsNeg [T2Space S]
    (o : Manifold.Orientation I S)
    (R : Type*) [CommRing R] (r : Rˣ) {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) {T : StatedSurfaceTangle I S}
    {E : ℤˣ → Set (S × ℝ)}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrandsNeg ∩ standardHalfBall))
    (hno : NoEndBetween I (T.1.1 \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      (Prod.map ψ f '' turnEndLower 1) (Prod.map ψ f '' turnEndUpper 1))
    (hE : ∃ μ ν : ℤˣ, T.1.2 =
      addEnds E (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1) μ ν)
    (hEout : ∀ l, Disjoint (E l) (Prod.map ψ f '' standardHalfBall)) :
    ∃ P : ℤˣ → ℤˣ → StatedSurfaceTangle I S,
      (∀ μ ν, (P μ ν).1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' (endStrands ∩ standardHalfBall)) ∧
      (∀ μ ν, (P μ ν).1.2 =
        addEnds E (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν) ∧
      ∀ T' : StatedSurfaceTangle I S, T'.1.1 = T.1.1 →
        (T'.1.2 = addEnds E (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1)
            1 1 →
          StatedSkein.mk o R r T' =
            (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (P 1 1)) ∧
        (T'.1.2 = addEnds E (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1)
            (-1) (-1) →
          StatedSkein.mk o R r T' =
            (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (P (-1) (-1))) ∧
        (T'.1.2 = addEnds E (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1)
            (-1) 1 →
          StatedSkein.mk o R r T' = ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (P 1 (-1))) ∧
        (T'.1.2 = addEnds E (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1)
            1 (-1) →
          StatedSkein.mk o R r T' =
            ((((r ^ 2)⁻¹ : Rˣ) : R) - ((r ^ 6 : Rˣ) : R)) • StatedSkein.mk o R r (P 1 (-1)) +
              ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (P (-1) 1)) := by
  classical
  -- the part of `T` outside the box, and pictures glued into the box
  have hin : ∀ Q : Set (EuclideanHalfSpace 2 × ℝ),
      (T.1.1 \ Prod.map ψ f '' standardHalfBall ∪ Prod.map ψ f '' (Q ∩ standardHalfBall)) ∩
        Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (Q ∩ standardHalfBall) := by
    intro Q
    rw [union_inter_distrib_right, sdiff_inter_self, empty_union]
    exact inter_eq_left.2 (image_mono inter_subset_right)
  have hout : ∀ Q : Set (EuclideanHalfSpace 2 × ℝ),
      (T.1.1 \ Prod.map ψ f '' standardHalfBall ∪ Prod.map ψ f '' (Q ∩ standardHalfBall)) \
        Prod.map ψ f '' standardHalfBall = T.1.1 \ Prod.map ψ f '' standardHalfBall := by
    intro Q
    rw [union_sdiff_distrib, sdiff_sdiff, union_self,
      sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
  -- no end between the two ends, read at the new ends
  have hno' : NoEndBetween I (T.1.1 \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) := by
    intro p hp hpb hpc q hq q' hq'
    obtain ⟨⟨y, h⟩, ⟨-, -, hh⟩, rfl⟩ := hq
    obtain ⟨⟨y', h'⟩, ⟨-, -, hh'⟩, rfl⟩ := hq'
    exact hno p hp hpb hpc (Prod.map ψ f (HalfPlaneBoundary.bpt (-1), h))
      (mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero (-1),
        HalfPlaneBoundary.bpt_val_one (-1), hh⟩)
      (Prod.map ψ f (HalfPlaneBoundary.bpt 1, h'))
      (mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero 1,
        HalfPlaneBoundary.bpt_val_one 1, hh'⟩)
  -- the standard strands, with all labels: the `B`-smoothing of `T`, relabelled
  obtain ⟨μ₀, ν₀, hE₀⟩ := hE
  obtain ⟨-, -, TB₀, -, -, -, hTB₀1, -, hTB₀2⟩ :=
    StatedTangle.exists_isSkeinTriple_of_endStrandsNeg hψ hf hT hE₀ hEout
  choose P hP1 hPst using fun μ ν : ℤˣ =>
    StatedTangle.exists_addEnds_relabel hψ hf TB₀ hTB₀2 hEout μ ν
  have hPset : ∀ μ ν, (P μ ν).1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
      Prod.map ψ f '' (endStrands ∩ standardHalfBall) := fun μ ν => (hP1 μ ν).trans hTB₀1
  -- the standard cap and the cap of the crossing
  obtain ⟨C, hC1, hC2⟩ := StatedTangle.exists_endCap_of_endStrands hψ hf
    (T := P 1 1) (by rw [hPset]; exact hin _) ⟨1, 1, hPst 1 1⟩ hEout
  have hCset : C.1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
      Prod.map ψ f '' (endCap ∩ standardHalfBall) := by
    rw [hC1, hPset, hout]
  obtain ⟨CX, hCiso, hCX1, hCX2⟩ := StatedTangle.exists_isotopicB_crossCap hψ hf
    (C := C) (by rw [hCset]; exact hin _)
  have hCXset : CX.1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
      Prod.map ψ f '' (crossCap ∩ standardHalfBall) := by
    rw [hCX1, hCset, hout]
  have hinj := KRel.injOn_prodMap hψ hf
  -- the cap of the crossing is off the part `x₀ ≤ 7/5` of the box and has no end
  have hCXdisj : Disjoint (Prod.map ψ f '' {p ∈ standardHalfBall | p.1.1 0 ≤ 7 / 5})
      CX.1.1 := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp, hp7⟩, rfl⟩ hq
    rw [hCXset] at hq
    rcases hq with hq | ⟨q, ⟨hq, hqb⟩, hqp⟩
    · exact hq.2 ⟨p, hp, rfl⟩
    · have : q = p := hinj hqb hp hqp
      subst this
      exact absurd (lt_of_mem_crossCap hq) (not_lt.2 hp7)
  have hCXno : NoEndBetween I CX.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd)
      (Prod.map ψ f '' upperEnd) := by
    intro p hp hpb hpc q hq q' hq'
    rw [hCXset] at hp
    rcases hp with hp | ⟨y, ⟨hy, -⟩, rfl⟩
    · exact hno' p hp hpb hpc q hq q' hq'
    · exfalso
      have h0 : y.1.1 0 = 0 := (hψ.2.2.2 y.1).1 hpb
      have := lt_of_mem_crossCap hy
      rw [h0] at this
      norm_num at this
  -- the state exchange of the standard strands and the standard cap
  have hSX : StatedTangle.IsStateExchange o (-1) 1 (P (-1) 1) (P 1 (-1)) C := by
    refine ⟨ψ, f, hψ, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hPset]; exact hin _
    · rw [hCset]; exact hin _
    · rw [hPset, hCset, hout, hout]
    · rw [hPset, hPset]
    · intro p hp hpb hpc q hq q' hq'
      rw [hCset] at hp
      rcases hp with hp | ⟨⟨y, h⟩, ⟨⟨hy, -⟩, -⟩, rfl⟩
      · exact hno' p hp hpb hpc q hq q' hq'
      · exfalso
        have h0 : y.1 0 = 0 := (hψ.2.2.2 y).1 hpb
        rw [h0, Real.smoothTransition.one_of_one_le (by norm_num)] at hy
        nlinarith [mul_self_nonneg (y.1 1)]
    · rw [hPst, hC2]
    · rw [hPst, hC2]
  have hrel := StatedSkein.mk_stateExchange (R := R) (r := r) hSX
  -- the skein relation at the crossing
  have key : ∀ (μ ν : ℤˣ) (T' : StatedSurfaceTangle I S), T'.1.1 = T.1.1 →
      T'.1.2 = addEnds E (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1)
        μ ν →
      StatedSkein.mk o R r T' = ((r ^ 2 : Rˣ) : R) • arcCoeff r μ ν • StatedSkein.mk o R r C +
        (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (P μ ν) := by
    intro μ ν T' hT'1 hT'2
    obtain ⟨X, TA, TB, hiso, htriple, hTA1, hTB1, hTA2, hTB2⟩ :=
      StatedTangle.exists_isSkeinTriple_of_endStrandsNeg hψ hf (T := T') (by rw [hT'1]; exact hT)
        hT'2 hEout
    have hTB : TB = P μ ν :=
      Subtype.ext (Prod.ext (by rw [hTB1, hT'1, hPset]) (by rw [hTB2, hPst]))
    have hTAV : TA.1.1 = CX.1.1 ∪ Prod.map ψ f '' crossArc := by
      rw [hTA1, hT'1, hCXset, union_inter_distrib_right, image_union, ← union_assoc,
        inter_eq_left.2 crossArc_subset_standardHalfBall]
    have hTAst : TA.1.2 =
        addEnds CX.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν := by
      rw [hTA2, hCX2, hC2]
    have harc := StatedSkein.mk_union_crossArc (R := R) (r := r) hψ hf hCXdisj hCXno hTAV hTAst
    have h1 := congrArg (StatedSkein.ofTangleSkein o R r)
      (TangleSkein.mk_of_isSkeinTriple o (I.boundary S) ℤˣ R (r ^ 2) htriple)
    rw [map_add, map_smul, map_smul, StatedSkein.ofTangleSkein_mk, StatedSkein.ofTangleSkein_mk,
      StatedSkein.ofTangleSkein_mk] at h1
    rw [StatedSkein.mk_eq_of_isotopic hiso, h1, harc, hTB,
      ← StatedSkein.mk_eq_of_isotopic hCiso]
  have hxy : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := r.mul_inv
  have e2 : ((r ^ 2 : Rˣ) : R) = (r : R) ^ 2 := Units.val_pow_eq_pow_val r 2
  have e2' : (((r ^ 2)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have e4 : ((r ^ 4 : Rˣ) : R) = (r : R) ^ 4 := Units.val_pow_eq_pow_val r 4
  have e6 : ((r ^ 6 : Rˣ) : R) = (r : R) ^ 6 := Units.val_pow_eq_pow_val r 6
  have e5 : (((r⁻¹) ^ 5 : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 5 := Units.val_pow_eq_pow_val _ 5
  rw [e4] at hrel
  refine ⟨P, hPset, hPst, fun T' hT' => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · rw [key 1 1 T' hT' h]
    simp [arcCoeff]
  · rw [key (-1) (-1) T' hT' h]
    simp [arcCoeff]
  · rw [key (-1) 1 T' hT' h]
    have hc : arcCoeff r (-1) 1 = -(((r⁻¹ : Rˣ) : R) ^ 5) := by
      rw [arcCoeff, if_neg (by decide), if_neg (by decide), e5]
    rw [hc, e2, e2']
    exact heightExchange_neg_pos _ _ hxy _ _ _ hrel
  · rw [key 1 (-1) T' hT' h]
    have hc : arcCoeff r 1 (-1) = ((r⁻¹ : Rˣ) : R) := by
      rw [arcCoeff, if_neg (by decide), if_pos rfl]
    rw [hc, e2, e2', e6]
    exact heightExchange_pos_neg _ _ _ _ _ hrel

end Skein
