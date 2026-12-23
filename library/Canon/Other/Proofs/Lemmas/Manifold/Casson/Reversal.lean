import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Separation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing
import Canon.Other.Proofs.Manifold.Casson.Basic

/-!
# Reversal of the orientation and Casson's axioms

The conjugation of the disc factor turns a Seifert-framed tube of a knot into one for the opposite
orientation, with the same longitude and the opposite meridian, so surgery with coefficient `1 / n`
becomes surgery with coefficient `1 / (-n)`. Hence negating an invariant with Casson's axioms on
the reversed homology spheres gives one again, and a unique one changes sign under reversal.

## Main results

* `Canon.IsReciprocalSurgery.neg`
* `Canon.IsCassonInvariant.neg_reverse`
* `Canon.IsCassonInvariant.apply_reverse`
-/

noncomputable section

open Topology Module ComplexConjugate
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {K : Set M} {τ : Circle × ℂ → M} {n : ℤ}

/-- The conjugation of the disc factor, evaluated. -/
theorem discConj_apply (q : Circle × ℂ) : discConj q = (q.1, conj q.2) := rfl

/-- The reflected tube has the same longitude, so it is Seifert framed as well. -/
theorem IsSeifertFramedTube.comp_discConj (hτ : IsSeifertFramedTube o K τ) :
    IsSeifertFramedTube (-o) K (τ ∘ discConj) := by
  obtain ⟨h, hl⟩ := hτ
  refine ⟨h.comp_discConj, ?_⟩
  have e : h.comp_discConj.longitude = h.longitude := ContinuousMap.ext fun z =>
    Subtype.ext (by simp [IsOrientedTube.longitude, discConj_apply])
  rwa [e]

/-- The reflection carries the twist with `-n` to the twist with `n`. -/
theorem reciprocalTwist_discConj (n : ℤ) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    reciprocalTwist n (discConj q) = discConj (reciprocalTwist (-n) q) := by
  have h : Circle.exp (conj q.2).arg = (Circle.exp q.2.arg)⁻¹ := Circle.ext <| by
    rw [Circle.coe_inv_eq_conj, coe_exp_arg_eq_div ((map_ne_zero _).2 hq),
      coe_exp_arg_eq_div hq, map_div₀, Complex.norm_conj, Complex.conj_ofReal]
  simp only [reciprocalTwist, discConj_apply, h, inv_zpow', neg_neg]

/-- Reversing both manifolds changes surgery with coefficient `1 / n` into `1 / (-n)`. -/
theorem IsReciprocalSurgery.neg (h : IsReciprocalSurgery o o' K n) :
    IsReciprocalSurgery (-o) (-o') K (-n) := by
  obtain ⟨τ, σ, ψ, h⟩ := h
  refine ⟨τ ∘ discConj, σ ∘ discConj, ψ,
    { tube := h.tube.comp_discConj
      newTube_isOpenEmbedding :=
        h.newTube_isOpenEmbedding.comp discConj.toHomeomorph.isOpenEmbedding
      newTube_isLocalDiffeomorph := fun q =>
        (discConj.isLocalDiffeomorph q).comp _ _ (h.newTube_isLocalDiffeomorph _)
      contMDiffOn := h.contMDiffOn
      injOn := h.injOn
      image_compl := by simpa [discConj_apply] using h.image_compl
      orientation := fun p hp => preservesOrientation_neg_iff.2 (h.orientation p hp)
      gluing := fun z x hx => ?_ }⟩
  have hc : conj x ≠ 0 := (map_ne_zero _).2 hx
  show ψ (τ (discConj (z, x))) = σ (discConj (reciprocalTwist (-n) (z, x)))
  rw [discConj_apply, h.gluing z _ hc, ← reciprocalTwist_discConj n (q := (z, x)) hx]
  rfl

/-- An invariant with Casson's axioms, negated on the reversed spheres, has them again. -/
theorem IsCassonInvariant.neg_reverse {lam : OrientedHomologySphere → ℤ}
    (h : IsCassonInvariant lam) : IsCassonInvariant fun M => -lam M.reverse where
  surgery M N K n Δ hN hΔ := by
    have e := h.surgery M.reverse N.reverse K (-n) Δ hN.neg hΔ
    unfold IsSurgeryChange at e ⊢
    linear_combination -e
  sphere M hM := neg_eq_zero.2 (h.sphere M.reverse hM)
  invariant M N f hf := congrArg Neg.neg <| h.invariant M.reverse N.reverse f ⟨hf.1, fun x hx => by
    obtain ⟨L, hL, hd⟩ := hf.2 x hx
    exact ⟨L, preservesOrientation_neg_iff.2 hL, hd⟩⟩

/-- Where Casson's axioms determine the invariant, it changes sign under reversal. -/
theorem IsCassonInvariant.apply_reverse {lam : OrientedHomologySphere → ℤ}
    (h : IsCassonInvariant lam) (huniq : ∀ mu, IsCassonInvariant mu → mu = lam)
    (M : OrientedHomologySphere) : lam M.reverse = -lam M := by
  have := congrFun (huniq _ h.neg_reverse) M
  omega

end Canon

end
