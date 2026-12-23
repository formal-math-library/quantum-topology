/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Polynomial
import Canon.Lemmas.Skein.Kauffman.TrivialUnionRelation
import Canon.Lemmas.Skein.FramingPushoff
import Canon.Lemmas.LinkPoly.KauffmanTrefoil
import Canon.Lemmas.Knot.PushoffLinkingNumber

/-!
# The Kauffman polynomial of a framed trefoil

A Kauffman polynomial of framed links of `ℝ³` is computed on the framed links swept out by one
band along the left trefoil: over the Laurent polynomials in `a` and `z` its value is
`a ^ f` times the polynomial `(-2 a ^ 2 - a ^ 4) + (a ^ 3 + a ^ 5) z + (a ^ 2 + a ^ 4) z ^ 2` of
the knot, where `f` is the total framing of the band.

## Main results

* `Skein.KauffmanSphere.apply_eq_zpow_mul_of_isDiagramOf`: the value of a Kauffman polynomial on a
  band along a knot, from a diagram of the knot.
* `Skein.KauffmanSphere.apply_of_core_eq_trefoil`: the value on a band along the left trefoil.
* `Skein.KauffmanSphere.exists_core_eq_trefoil_apply`: a band along the left trefoil with
  total framing `-3`, and the value of every Kauffman polynomial on it.
-/

open scoped Manifold ContDiff

open Diagram LinkPoly LinkPoly.KauffmanDescent LaurentPolynomial

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- A link with one component has total linking number `0`. -/
theorem totalLinkingNumber_one (K : Knot.Link 𝓘(ℝ, E3) E3 1) : K.totalLinkingNumber = 0 := by
  simp [Knot.Link.totalLinkingNumber]

/-- **The Kauffman polynomial of a framed knot from a diagram.**  Let `Λ` be Kauffman's invariant
of regular isotopy of diagrams at `a`, `x`.  A Kauffman polynomial `F` of framed links of `ℝ³`
takes, on a framed link `L` swept out by one band, the value `a ^ f * (a ^ (-w) * Λ(P))` for every
oriented diagram `P` of the core of the band, where `f` is the total framing of `L` and `w` the
writhe of `P`. -/
theorem apply_eq_zpow_mul_of_isDiagramOf {R : Type*} [CommRing R] {a x : Rˣ}
    {F : FramedLink 𝓘(ℝ, E3) E3 → R}
    (hF : IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F) {Λ : PD → R}
    (hΛ : IsKauffmanLambda a (x : R) Λ) {L : FramedLink 𝓘(ℝ, E3) E3}
    {b : Fin 1 → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) (hL : (L : Set E3) = bandSet b)
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o (coreLink b hb)) :
    F L = ((a ^ L.framing : Rˣ) : R) * (((a ^ (-P.writhe o) : Rˣ) : R) * Λ P) := by
  have hL0 : L ≠ ∅ := fun h0 => one_ne_zero
    ((bandSet_eq_empty_iff b).1 (hL.symm.trans ((FramedLink.eq_empty_iff L).1 h0)))
  rw [hF.eq_of_ne_empty_euclidean (isKauffmanPolynomial_kauffman hΛ) hL0,
    FramedLink.kauffman_eq hΛ hb hL one_ne_zero hP, hP.writhe_eq_selfWrithe_add,
    totalLinkingNumber_one, mul_zero, add_zero, sub_eq_add_neg, zpow_add, Units.val_mul, mul_assoc]

/-- **The Kauffman polynomial of a framed left trefoil.**  Over the Laurent polynomials in
`a` and `z` with integer coefficients, a Kauffman polynomial `F` of framed links of `ℝ³` at `a`,
`z` takes the value `a ^ f ((-2 a ^ 2 - a ^ 4) + (a ^ 3 + a ^ 5) z + (a ^ 2 + a ^ 4) z ^ 2)` on
every framed link `L` swept out by one band whose core is the left trefoil
`θ ↦ ((2 + cos 3θ) cos 2θ, (2 + cos 3θ) sin 2θ, sin 3θ)`, where `f` is the total framing of
`L`. -/
theorem apply_of_core_eq_trefoil {a x : (ℤ[T;T⁻¹][T;T⁻¹])ˣ}
    (ha : (a : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1)) (hx : (x : ℤ[T;T⁻¹][T;T⁻¹]) = T 1)
    {F : FramedLink 𝓘(ℝ, E3) E3 → ℤ[T;T⁻¹][T;T⁻¹]}
    (hF : IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F)
    {L : FramedLink 𝓘(ℝ, E3) E3} {b : Fin 1 → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (hL : (L : Set E3) = bandSet b)
    (hcore : ∀ θ : ℝ, b 0 (θ / (2 * Real.pi), 0) =
      !₂[(2 + Real.cos (3 * θ)) * Real.cos (2 * θ), (2 + Real.cos (3 * θ)) * Real.sin (2 * θ),
        Real.sin (3 * θ)]) :
    F L = ((a ^ L.framing : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
      (C (-2 * T 2 - T 4) + C (T 3 + T 5) * T 1 + C (T 2 + T 4) * T 2) := by
  obtain rfl : a = kauffmanA := Units.ext ha
  have hcoreLink : coreLink b hb = Knot.leftTrefoil := by
    refine Knot.Link.ext fun i θ => ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hcore θ
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda_kauffmanA
  have hΛ' : IsKauffmanLambda kauffmanA (x : ℤ[T;T⁻¹][T;T⁻¹]) Λ := by rw [hx]; exact hΛ
  have hP : (Example.trefoilCode true).IsDiagramOf (Example.trefoilCodeOrientation true)
      (coreLink b hb) := by
    rw [hcoreLink]
    exact PD.isDiagramOf_trefoilCode_leftTrefoil
  rw [apply_eq_zpow_mul_of_isDiagramOf hF hΛ' hb hL hP,
    hΛ.zpow_mul_leftTrefoil PD.isDiagramOf_trefoilCode_leftTrefoil]

/-- A band along the left trefoil: there is a framed link of `ℝ³` swept out by one band
whose core is the curve `θ ↦ ((2 + cos 3θ) cos 2θ, (2 + cos 3θ) sin 2θ, sin 3θ)` and whose total
framing is `-3`, the writhe of the standard diagram of the knot: a band of small width along the
knot in the direction of the third coordinate axis. -/
theorem exists_core_eq_trefoil :
    ∃ (L : FramedLink 𝓘(ℝ, E3) E3) (b : Fin 1 → ℝ × ℝ → E3),
      IsBandFamily 𝓘(ℝ, E3) b ∧ (L : Set E3) = bandSet b ∧
      (∀ θ : ℝ, b 0 (θ / (2 * Real.pi), 0) =
        !₂[(2 + Real.cos (3 * θ)) * Real.cos (2 * θ),
          (2 + Real.cos (3 * θ)) * Real.sin (2 * θ), Real.sin (3 * θ)]) ∧
      L.framing = -3 := by
  obtain ⟨K, hK, hKL⟩ := Knot.FramedLink.exists_isBlackboard_leftTrefoil
  obtain ⟨ε₀, hε₀, hlink⟩ :=
    Knot.FramedLink.exists_pos_linkingIntegral_pushoff_leftTrefoil_of_isBlackboard hK hKL
  obtain ⟨w, hw, hfam⟩ := K.exists_pos_isBandFamily
  have hbw := hfam w hw le_rfl
  refine ⟨K.bandLink w hbw, K.bandOfWidth w, hbw, rfl, fun θ => ?_, ?_⟩
  · exact congrArg (fun K' : Knot.Link 𝓘(ℝ, E3) E3 1 => K' 0 θ)
      ((K.toLink_ofBands_bandOfWidth hbw).trans hKL)
  · have hεpos : 0 < min w (ε₀ / 2) := lt_min hw (half_pos hε₀)
    have hε0 : min w (ε₀ / 2) < ε₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀)
    have h1 := K.framing_bandLink hbw hw hεpos (min_le_left _ _)
    rw [Fin.sum_univ_one, show Knot.linkingIntegral (K.toFun 0) (K.pushoff 0 (min w (ε₀ / 2))) =
      4 * Real.pi * (-3) from hlink _ hεpos hε0] at h1
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    exact_mod_cast mul_left_cancel₀ hpi h1

/-- **The Kauffman polynomial of the left trefoil with framing `-3`.**  There is a framed
link of `ℝ³` swept out by one band whose core is the left trefoil
`θ ↦ ((2 + cos 3θ) cos 2θ, (2 + cos 3θ) sin 2θ, sin 3θ)` and whose total framing is `-3`, on
which every Kauffman polynomial over the Laurent polynomials in `a` and `z` takes the value
`a ^ (-3) ((-2 a ^ 2 - a ^ 4) + (a ^ 3 + a ^ 5) z + (a ^ 2 + a ^ 4) z ^ 2)`. -/
theorem exists_core_eq_trefoil_apply :
    ∃ (L : FramedLink 𝓘(ℝ, E3) E3) (b : Fin 1 → ℝ × ℝ → E3),
      IsBandFamily 𝓘(ℝ, E3) b ∧ (L : Set E3) = bandSet b ∧
      (∀ θ : ℝ, b 0 (θ / (2 * Real.pi), 0) =
        !₂[(2 + Real.cos (3 * θ)) * Real.cos (2 * θ),
          (2 + Real.cos (3 * θ)) * Real.sin (2 * θ), Real.sin (3 * θ)]) ∧
      L.framing = -3 ∧
      ∀ a x : (ℤ[T;T⁻¹][T;T⁻¹])ˣ, (a : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1) →
        (x : ℤ[T;T⁻¹][T;T⁻¹]) = T 1 → ∀ F : FramedLink 𝓘(ℝ, E3) E3 → ℤ[T;T⁻¹][T;T⁻¹],
          IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F →
            F L = C (T (-3)) *
              (C (-2 * T 2 - T 4) + C (T 3 + T 5) * T 1 + C (T 2 + T 4) * T 2) := by
  obtain ⟨L, b, hb, hL, hcore, hfr⟩ := exists_core_eq_trefoil
  refine ⟨L, b, hb, hL, hcore, hfr, fun a x ha hx F hF => ?_⟩
  have ha3 : ((a ^ (-3 : ℤ) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = C (T (-3)) := by
    obtain rfl : a = kauffmanA := Units.ext ha
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val, show ((kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) =
        C (T (-1)) from rfl, ← map_pow, T_pow]
    rfl
  rw [apply_of_core_eq_trefoil ha hx hF hb hL hcore, hfr, ha3]

end KauffmanSphere

end Skein
