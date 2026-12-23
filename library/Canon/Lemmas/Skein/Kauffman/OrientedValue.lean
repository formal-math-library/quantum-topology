/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Polynomial
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# The Kauffman polynomial of framed links of `ℝ³`, for either orientation, with its values

For units `a`, `x` of a commutative ring and either orientation of `ℝ³` there is a Kauffman
polynomial of framed links which a trivial component added to a nonempty link multiplies by
`δ = (a + a⁻¹) x⁻¹ - 1`, and whose value on a link made of `N > 0` bands is a power of `a` times
the value `LinkPoly.KauffmanDescent.value (-1) a x δ` of a link diagram with `N` components.

For the standard orientation this is the polynomial of
`Skein.KauffmanSphere.isKauffmanPolynomial_kauffman`; for the other one it is its composite with
the reflection `(x, y, z) ↦ (x, -y, z)`.

## Main results

* `Skein.KauffmanSphere.kauffman_value_eq`: the value of the polynomial of the standard
  orientation on a link made of `N > 0` bands.
* `Skein.KauffmanSphere.exists_kauffman_value`: the polynomial for either orientation.
-/

open scoped Manifold ContDiff Topology

open Set Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The value of the Kauffman polynomial of framed links of `ℝ³` on a link made of `N > 0`
bands: a power of `a` times the value of Kauffman's invariant of regular isotopy on a diagram
with `N` components. -/
theorem kauffman_value_eq {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Λ : PD → R}
    (hΛ : IsKauffmanLambda a z Λ) {K : FramedLink 𝓘(ℝ, E3) E3} {N : ℕ} {B : Fin N → ℝ × ℝ → E3}
    (hB : IsBandFamily 𝓘(ℝ, E3) B) (hK : (K : Set E3) = bandSet B) (hN : 0 < N) :
    ∃ (P : PD) (e : ℤ), P.numComponentsB = N ∧
      FramedLink.kauffman a Λ K = ((a ^ e : Rˣ) : R) * Λ P := by
  obtain ⟨P, hP⟩ := exists_isCode K
  have hK0 : K ≠ ∅ := fun h =>
    hN.ne' ((bandSet_eq_empty_iff B).1 (hK.symm.trans ((FramedLink.eq_empty_iff K).1 h)))
  refine ⟨P, K.framing - selfWrithe P, ?_, kauffman_eq_of_isCode hΛ hP hK0⟩
  obtain ⟨n, b, hb, o, h₀, hD⟩ := hP
  rw [hD.numComponents_eq]
  exact hB.card_eq_of_bandSet_eq hb (h₀.symm.trans hK)

/-- **The Kauffman polynomial of framed links of `ℝ³`, for either orientation, with its
values.**  For units `a`, `x` of a commutative ring and an orientation of `ℝ³` there is a Kauffman
polynomial of framed links which is multiplied by `δ = (a + a⁻¹) x⁻¹ - 1` when a trivial
component is added to a nonempty link, and whose value on a link made of `N > 0` bands is a power
of `a` times the value `LinkPoly.KauffmanDescent.value (-1) a x δ` of a link diagram with `N`
components. -/
theorem exists_kauffman_value (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*} [CommRing R]
    (a x : Rˣ) :
    ∃ F : FramedLink 𝓘(ℝ, E3) E3 → R, IsKauffmanPolynomial o a x F ∧
      (∀ L L' : FramedLink 𝓘(ℝ, E3) E3, L ≠ ∅ → IsTrivialUnion o L L' →
        F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L) ∧
      ∀ (K : FramedLink 𝓘(ℝ, E3) E3) (N : ℕ) (B : Fin N → ℝ × ℝ → E3),
        IsBandFamily 𝓘(ℝ, E3) B → (K : Set E3) = bandSet B → 0 < N →
        ∃ (P : PD) (e : ℤ), P.numComponentsB = N ∧
          F K = ((a ^ e : Rˣ) : R) * value (-1) a (x : R)
            (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) P := by
  set δ : R := ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1 with hδ
  have hzδ : (x : R) * (δ + 1) = (a : R) + ((a⁻¹ : Rˣ) : R) := by
    rw [hδ, sub_add_cancel, mul_comm, mul_assoc, Units.inv_mul, mul_one]
  have hΛ := isKauffmanLambda_value a (x : R) δ hzδ
  set F : FramedLink 𝓘(ℝ, E3) E3 → R := FramedLink.kauffman a (value (-1) a (x : R) δ) with hF
  have hpoly : IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F :=
    isKauffmanPolynomial_kauffman hΛ
  -- a trivial component, for the standard orientation
  have hloop : ∀ L L' : FramedLink 𝓘(ℝ, E3) E3, L ≠ ∅ →
      IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' → F L' = δ * F L := by
    intro L L' hL h
    obtain ⟨P, hP⟩ := exists_isCode L
    have hL' : L' ≠ ∅ := FramedLink.ne_empty_of_coe_nonempty h.nonempty
    have hpos : 0 < P.numComponentsB := by
      rcases Nat.eq_zero_or_pos P.numComponentsB with h0 | h0
      · have h1 := (PD.numComponents_eq_zero_iff P).1 h0
        have h2 := hP.pos hL
        omega
      · exact h0
    have hκ : (-1 : R) * (-1) = 1 := by ring
    have hz : (x : R) * (δ - (-1)) = (a : R) - (-1) * ((a⁻¹ : Rˣ) : R) := by
      linear_combination hzδ
    rw [hF, kauffman_eq_of_isCode hΛ hP hL,
      kauffman_eq_of_isCode hΛ (IsTrivialUnion.isCode_addLoop h hP) hL',
      IsTrivialUnion.framing_eq h, selfWrithe_addLoop,
      (good hκ hz (a := a) P.numCrossings).loop P hP.isPlanar le_rfl hpos, mul_left_comm]
  rcases Manifold.Orientation.eq_or_eq_neg o (Manifold.Orientation.euclidean 3) with rfl | rfl
  · exact ⟨F, hpoly, hloop, fun K N B hB hK hN => kauffman_value_eq hΛ hB hK hN⟩
  · -- the other orientation: compose with the reflection
    have hρ : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (ballReflection : E3 → E3) :=
      ballReflection.contDiff.contMDiff
    have hinj : Function.Injective (ballReflection : E3 → E3) := ballReflection.injective
    have ho : (-Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
        (ballReflection : E3 → E3) :=
      Manifold.Orientation.neg_preserves_iff.2 preserves_neg_ballReflection
    obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink 𝓘(ℝ, E3) E3).exists_bands
    have hce : (∅ : Set E3) = bandSet c := hce
    have hdisj : Disjoint (range (ballReflection : E3 → E3)) (bandSet c) := by
      rw [← hce]
      exact disjoint_empty _
    have hcoe : ∀ L : FramedLink 𝓘(ℝ, E3) E3,
        ((L.map (ballReflection : E3 → E3) : FramedLink 𝓘(ℝ, E3) E3) : Set E3) =
          (ballReflection : E3 → E3) '' (L : Set E3) ∪ bandSet c := fun L => by
      rw [FramedLink.coe_map hρ hinj ho, ← hce, Set.union_empty]
    have hcoe' : ∀ L : FramedLink 𝓘(ℝ, E3) E3,
        ((L.map (ballReflection : E3 → E3) : FramedLink 𝓘(ℝ, E3) E3) : Set E3) =
          (ballReflection : E3 → E3) '' (L : Set E3) ∪ ∅ := fun L => by
      rw [FramedLink.coe_map hρ hinj ho, Set.union_empty]
    have hunion : ∀ L L' : FramedLink 𝓘(ℝ, E3) E3,
        IsTrivialUnion (-Manifold.Orientation.euclidean 3) L L' →
        IsTrivialUnion (Manifold.Orientation.euclidean 3)
          (L.map (ballReflection : E3 → E3)) (L'.map (ballReflection : E3 → E3)) :=
      fun L L' h => h.of_image_union hρ hinj ho (U := ∅) (disjoint_empty _) (hcoe' L) (hcoe' L')
    obtain ⟨hiso, hknot, htwist, hquad⟩ := hpoly
    refine ⟨fun L => F (L.map (ballReflection : E3 → E3)),
      ⟨fun L L' h => hiso _ _ (FramedLink.IsotopicB.map hρ hinj ho h), fun T hT => ?_,
        fun L L' h => htwist _ _ (h.image_union hρ hinj ho hc hdisj (hcoe L) (hcoe L')),
        fun Lp Lm L0 Li h => hquad _ _ _ _
          (h.image_union hρ hinj ho hc hdisj (hcoe Lp) (hcoe Lm) (hcoe L0) (hcoe Li))⟩,
      fun L L' hL h => ?_, fun K N B hB hK hN => ?_⟩
    · have h1 := hunion ∅ T (isTrivialUnion_empty_iff.2 hT)
      rw [FramedLink.map_empty] at h1
      exact hknot _ (isTrivialUnion_empty_iff.1 h1)
    · refine hloop _ _ (fun h0 => hL ?_) (hunion L L' h)
      have h1 := FramedLink.coe_map hρ hinj ho L
      rw [h0, FramedLink.coe_empty] at h1
      exact FramedLink.ext (image_eq_empty.1 h1.symm)
    · refine kauffman_value_eq hΛ (hB.comp_of_preserves hρ hinj ho) ?_ hN
      rw [FramedLink.coe_map hρ hinj ho, hK, bandSet_comp]

end KauffmanSphere

end Skein
