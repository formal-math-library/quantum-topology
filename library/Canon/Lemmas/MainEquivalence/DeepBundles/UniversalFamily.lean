import Canon.Lemmas.MainEquivalence.DeepBundles.FamilySections

/-!
# The universal family with a given family for the quotient group

Let `P → M` be a retraction of affine groups such that every torsor under `P` on an affine scheme
comes from its torsor under `M`. A family of torsors under `P` on a two-chart curve is then given by
its family of torsors under `M` and a twisted point of it over the overlap, up to twisted points
over the charts. So a universal twisted point gives a universal family.

## Main results

* `LanglandsSpectral.ChartFamily.exists_universal`: the universal family.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {C : TwoChartCurve k} {i : H →ₐc[k] L} {r : L →ₐc[k] H} [Algebra.FinitePresentation k H]
  [Algebra.FinitePresentation k L]

/-- **The universal family with a given family for the quotient group**, from a universal twisted
point over the overlap. -/
theorem ChartFamily.exists_universal (hir : ∀ x, i (r x) = x) {F U : ChartFamily L C} (u : F ⟶ U)
    (s : twistedPoints i r U.family.P)
    (hs : ∀ (D : ChartFamily L C) (φ : F ⟶ D) (g : twistedPoints i r D.family.P),
      ∃! p : (U ⟶ D) × twistedPoints i r D.family.P₀ × twistedPoints i r D.family.P₁,
        u ≫ p.1 = φ ∧ mapTwisted D.family.ι₀ p.2.1 * mapTwisted p.1.map.homOverlap s =
          g * mapTwisted D.family.ι₁ p.2.2)
    (hsec : ∀ {A : Type u} [CommRing A] [Algebra k A] {E : AffineTorsor k H A}
      {V : AffineTorsor k L A} (h : HomAlong r (AlgHom.id k A) V E),
      ∃ σ : HomAlong i (AlgHom.id k A) E V, σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A) :
    ∃ (E : TwoChartTorsor H C U.base) (κ : MapAlong r F ⟨U.base, E⟩)
      (σ₀ : HomAlong i (AlgHom.id k _) E.P₀ U.family.P₀)
      (σ₁ : HomAlong i (AlgHom.id k _) E.P₁ U.family.P₁), κ.base = u.base ∧
      (σ₀.map E.ι₀ U.family.ι₀).move s = σ₁.map E.ι₁ U.family.ι₁ ∧
      ∀ (D : ChartFamily H C) (κ' : MapAlong r F D),
        ∃! f : (⟨U.base, E⟩ : ChartFamily H C) ⟶ D, κ.comp f = κ' := by
  obtain ⟨E, κ, σ₀, σ₁, hσ⟩ := exists_sections hir u s
  refine ⟨E, κ, σ₀, σ₁, hσ.base, hσ.move_eq, fun D κ' ↦ ?_⟩
  obtain ⟨T, φ, τ₀, τ₁, g, hτ⟩ := exists_isSplit (i := i) hsec κ'
  obtain ⟨p, ⟨hp, hp'⟩, hu⟩ := hs _ φ g
  obtain ⟨f, hf, hfp⟩ := exists_comp_eq_of_eq hσ hτ hp hp'
  refine ⟨f, hf, fun f' hf' ↦ ?_⟩
  obtain ⟨p', h, hq⟩ := exists_isMapOf hσ hτ hf'
  exact h.left_unique (hu p' hq ▸ hfp)

end LanglandsSpectral
