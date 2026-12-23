/-
The names of two-bridge knots by the double branched covering and by rational tangles.
-/
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkSmoothEquivalence
import Canon.Bridge.Proofs.Knot.TwoBridgeRational
import Canon.Bridge.Proofs.Knot.TwoBridgeSufficiency
import Canon.Bridge.Proofs.Manifold3.LensClassification
import Canon.Bridge.Proofs.QHolonomic.TwoBridgeNames
import Canon.Lemmas.Checks.TwoBridgeClosure
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.FurtherTheory.RationalTangleDirections
import Canon.Lemmas.Knot.BranchedCoverUnique
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph

/-!
# Two names of two-bridge knots

`Knot.IsTwoBridge p m` names a two-bridge knot by the lens space `L(p, m)` that doubly covers the
3-sphere with branching along the knot.  `Knot.IsTwoBridgeLink p q` closes a rational tangle of
fraction `p / q`, as in the classification of two-bridge links, and keeps mirror images apart.  The
first name is the second one up to mirror images.

## Main results

* `Links5.TwoBridge.isTwoBridgeLink_of_modEq`: for knots the closed rational tangles `b(p, q)` and
  `b(p, q')` with `q' ≡ q` or `q q' ≡ 1` modulo `p` are the same.
* `Links5.TwoBridge.isTwoBridge_iff`: a knot has the name `b(p, m)` by its double branched covering
  exactly if `p > 1` and it is the closed rational tangle `b(p, m)` or `b(p, -m)`.
-/

open scoped Manifold
open Metric Knot

namespace Links5.TwoBridge

variable {p : ℕ} {m q : ℤ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The two recursions for the value of a continued fraction are the same. -/
theorem continuedFractionPair_eq_fraction (l : List ℤ) :
    Canon.continuedFractionPair l = Diagram.fraction l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Canon.continuedFractionPair, Diagram.fraction, ih]

/-- A number coprime to `p > 1` is not zero. -/
theorem ne_zero_of_isCoprime (hp : 1 < p) (h : IsCoprime (p : ℤ) q) : q ≠ 0 := by
  rintro rfl
  have := Int.isUnit_iff.1 (isCoprime_zero_right.1 h)
  omega

/-- A link of the sphere onto which a homeomorphism carries a knot has one component. -/
theorem eq_one_of_image_carrier {k : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : g '' K.carrier = L.carrier) : k = 1 := by
  have hK : K.carrier = Set.range (K 0) := by
    ext x
    simp [Link.mem_carrier]
  have hc : IsConnected L.carrier := by
    rw [← h, hK]
    exact (isConnected_range (K.contMDiff 0).continuous).image _ g.continuous.continuousOn
  obtain ⟨i, hi⟩ := L.exists_subset_range_of_subset_carrier hc.isPreconnected hc.nonempty subset_rfl
  have hs : Subsingleton (Fin k) := by
    refine subsingleton_of_forall_eq i fun j => ?_
    obtain ⟨t, ht⟩ := hi (Link.apply_mem_carrier L j 0)
    exact (L.injective ht).1.symm
  exact le_antisymm (Fin.subsingleton_iff_le_one.1 hs) i.pos

/-- For knots the closed rational tangles `b(p, q)` and `b(p, q')` with `q' ≡ q` or `q q' ≡ 1`
modulo `p` are the same. -/
theorem isTwoBridgeLink_of_modEq (hp : 1 < p) {q' : ℤ} (h : IsTwoBridgeLink p q K)
    (hc : q' ≡ q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p]) : IsTwoBridgeLink p q' K := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  obtain ⟨hq, l, hl, o, hK⟩ := h
  have hq' : IsCoprime (p : ℤ) q' := by
    rcases hc with hc | hc
    · obtain ⟨c, hc⟩ := hc.symm.dvd
      rw [show q' = q + p * c by linear_combination hc]
      exact hq.add_mul_left_right c
    · obtain ⟨c, hc⟩ := hc.dvd
      exact ⟨c, q, by linear_combination -hc⟩
  -- a link drawn by the other tangle
  obtain ⟨l', hl'⟩ := FurtherTheory.exists_hasValue hq'
  obtain ⟨k, m, v, hv⟩ :=
    (Diagram.numerator (Diagram.rationalTangle l')).isPlanar.exists_isDiagramOfPolygons
  obtain ⟨o', L, hL, -⟩ := hv.exists_isDiagramOf one_pos one_pos
  obtain ⟨σ, hσ⟩ := Diagram.exists_units_fraction_eq hp0 hq hl
  obtain ⟨σ', hσ'⟩ := Diagram.exists_units_fraction_eq hp0 hq' hl'
  -- it is the given knot up to direction
  obtain ⟨g, hg, hgi⟩ := TwoBridgeCover.exists_isotopicB_refl_image_carrier hp0
    (ne_zero_of_isCoprime hp hq) (ne_zero_of_isCoprime hp hq') hσ hσ' hc hK
    ⟨L, Link.IsotopicB.refl _, hL⟩
  obtain rfl := eq_one_of_image_carrier hgi
  have hu := Link.unorientedEquivalent_of_orientationPreservingEquivalent K L.toSphere
    ⟨g, TwoBridgeCover.isOrientationPreserving_of_isotopicB_refl hg isOpen_univ fun _ => rfl, hgi⟩
  rcases Link.unorientedEquivalent_iff.1 hu with h1 | h1
  · exact ⟨hq', l', hl', o', L, h1, hL⟩
  · obtain ⟨o₁, ho₁⟩ := Diagram.PD.Orientation.exists_reverse o'
    refine ⟨hq', l', hl', o₁, L.reverse, ?_, hL.reverse ho₁⟩
    rw [Link.toSphere_reverse]
    simpa using h1.reverse

/-- A knot that is the closed rational tangle `b(p, q)` is, in period one, two-bridge of the type
`p, -q`. -/
theorem exists_isTwoBridgeOfType_neg (hp : 1 < p) (h : IsTwoBridgeLink p q K) :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.IsotopicB K₀.toSphere ∧
      K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p (-q) := by
  obtain ⟨hc, b, hb, o, L, hL, hP⟩ := Checks.TwoBridgeClosure.isTwoBridgeLink_iff_denominator.1 h
  refine ⟨L, hL, b, (Diagram.PD.exists_isDiagramOf_iff_represents.1 ⟨o, hP⟩).of_isIso
    (Diagram.isIso_denominatorClosure_rationalTangle b).symm, ?_⟩
  obtain ⟨σ, hσ⟩ := Diagram.exists_units_fraction_eq
    (neg_ne_zero.2 (ne_zero_of_isCoprime hp hc)) hc.symm.neg_left hb
  rw [continuedFractionPair_eq_fraction, hσ]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact .inl ⟨by simp, .inl (by simp)⟩
  · exact .inr ⟨by simp, .inl (by simp)⟩

/-- A knot of space that is, in period one, two-bridge of the type `p, m` gives the closed rational
tangle `b(p, -m)` of the sphere. -/
theorem isTwoBridgeLink_of_isTwoBridgeOfType (hp : 1 < p)
    (h : K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p m) : IsTwoBridgeLink p (-m) K₀.toSphere := by
  obtain ⟨l, hl, hs⟩ := h
  rw [continuedFractionPair_eq_fraction] at hs
  obtain ⟨o, ho⟩ := Diagram.PD.exists_isDiagramOf_iff_represents.2
    (hl.of_isIso (Diagram.isIso_denominatorClosure_rationalTangle l))
  obtain ⟨n, hn, hpn, hnm⟩ : ∃ n : ℤ, Diagram.HasValue l n p ∧ IsCoprime (p : ℤ) n ∧
      ((p : ℤ) ∣ m - n ∨ (p : ℤ) ∣ m * n - 1) := by
    have hc := (Diagram.isCoprime_fraction l).symm
    rcases hs with ⟨h2, h⟩ | ⟨h2, h⟩ <;> rw [h2] at hc
    · exact ⟨_, by rw [Diagram.HasValue, h2, mul_comm], hc, h⟩
    · refine ⟨-(Diagram.fraction l).1, by rw [Diagram.HasValue, h2]; ring, ?_, ?_⟩
      · exact (IsCoprime.neg_left_iff _ _).1 hc.neg_right
      · rw [sub_neg_eq_add, mul_neg, ← neg_add', dvd_neg]
        exact h
  have hK : IsTwoBridgeLink p (-n) K₀.toSphere :=
    Checks.TwoBridgeClosure.isTwoBridgeLink_iff_denominator.2
      ⟨hpn.neg_right, l, by rwa [neg_neg], o, K₀, Link.IsotopicB.refl _, ho⟩
  refine isTwoBridgeLink_of_modEq hp hK (hnm.imp (fun h => ?_) fun h => ?_)
  · exact Int.modEq_iff_dvd.2 (by simpa [sub_eq_add_neg, add_comm] using h)
  · exact Int.modEq_iff_dvd.2 (by rw [← dvd_neg]; simpa [mul_comm] using h)

/-- The name by the double branched covering does not tell `m` from `-m`. -/
theorem isTwoBridge_of_neg (h : IsTwoBridge p (-m) K) : IsTwoBridge p m K := by
  obtain ⟨hc, K₀, hK, hb, π, hπ⟩ := h
  obtain ⟨e, -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_modEq_neg
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (Manifold3.LensSpace.mk p (-m)))
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (Manifold3.LensSpace.mk p m))
    (Circle.exp_two_pi_div_pow_self p) (fun _ _ => Quotient.eq) (fun _ _ => Quotient.eq)
    (show m ≡ - -m [ZMOD p] by rw [neg_neg])
  exact ⟨by simpa using hc.neg_right, K₀, hK, hb, π ∘ e.symm,
    BranchedCover.isDoubleBranchedCover_comp_homeomorph hπ e.symm⟩

/-- **The two names of two-bridge knots agree up to mirror images.**  For odd `p` a knot has the
name `b(p, m)` by its double branched covering exactly if `p > 1` and it is the closed rational
tangle `b(p, m)` or `b(p, -m)`, which are mirror images of each other. -/
theorem isTwoBridge_iff (hp : Odd p) :
    IsTwoBridge p m K ↔ 1 < p ∧ (IsTwoBridgeLink p m K ∨ IsTwoBridgeLink p (-m) K) := by
  constructor
  · intro h
    obtain ⟨hp1, K₀, n, hiso, -, -, hty'⟩ := h.exists_isTwoBridgeOfType hp
    obtain ⟨r, hty⟩ : ∃ r : ℤ, K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p r := by
      rcases hty' with h' | h' <;> exact ⟨_, h'⟩
    -- the lens spaces of the two names are homeomorphic
    obtain ⟨hr, K₂, hiso₂, -, π', hπ'⟩ := isTwoBridge_toSphere_of_isTwoBridgeOfType hp1 hp hty
    obtain ⟨hm, K₁, hiso₁, -, π, hπ⟩ := h
    obtain ⟨e⟩ := Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic
      (hiso₂.symm.trans (hiso.symm.trans hiso₁)) hπ' hπ
    have key : ∀ {q : ℤ}, K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p q →
        IsTwoBridgeLink p (-q) K := fun hq => by
      obtain ⟨hc, a, ha, o, L, hL, hP⟩ := isTwoBridgeLink_of_isTwoBridgeOfType hp1 hq
      exact ⟨hc, a, ha, o, L, hiso.trans hL, hP⟩
    refine ⟨hp1, (hty.of_modEq (Manifold3.LensSpace.modEq_of_homeomorph hp.pos hr hm e)).symm.imp
      (fun h => ?_) key⟩
    simpa using key h
  · rintro ⟨hp1, h⟩
    have key : ∀ {q : ℤ}, IsTwoBridgeLink p q K → IsTwoBridge p (-q) K := fun hq => by
      obtain ⟨K₀, hK, hty⟩ := exists_isTwoBridgeOfType_neg hp1 hq
      obtain ⟨hc, K₁, h₁, hb⟩ := isTwoBridge_toSphere_of_isTwoBridgeOfType hp1 hp hty
      exact ⟨hc, K₁, hK.trans h₁, hb⟩
    rcases h with h | h
    · exact isTwoBridge_of_neg (key h)
    · simpa using key h

end Links5.TwoBridge
