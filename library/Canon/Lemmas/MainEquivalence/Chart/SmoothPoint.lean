import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Chart.Submersive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families

/-!
# Bundles with submersive families are smooth over the stack of bundles

A bundle over a smooth algebra whose family on the two charts is submersive lifts along square-zero
thickenings of points of the stack of bundles.

## Main results

* `SatakeTheory.CoarseFunctor.IsSubmersive.hasInfinitesimalLifting`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry RightComodule
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **A bundle with a submersive family is smooth over the stack of bundles.** -/
theorem IsSubmersive.hasInfinitesimalLifting {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {W : Restriction C w}
    [Algebra.FormallySmooth k w.algebra] (hW : IsSubmersive W.family) :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w := by
  intro (t : BunPoint X _) (t₀ : BunPoint X _) (p : t ⟶ t₀) hs hz (f : w ⟶ t₀)
  replace hs : Function.Surjective p.map.hom := hs
  obtain ⟨T⟩ : Nonempty (Restriction C t) := ⟨restriction C t⟩
  obtain ⟨T₀⟩ : Nonempty (Restriction C t₀) := ⟨restriction C t₀⟩
  have hsq : RingHom.ker p.map.hom.toRingHom ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    exact fun x hx y hy ↦ hz x y hx hy
  obtain ⟨φ, F, hφ, hF⟩ := hW.exists_lift hμ (T.hom T₀ p) hs hsq (W.hom T₀ f)
  obtain ⟨g, hg⟩ := W.exists_hom_eq T (f := CommAlgCat.ofHom φ) F
  refine ⟨⟨CommAlgCat.ofHom φ, g⟩, ?_⟩
  have hm : (⟨CommAlgCat.ofHom φ, g⟩ ≫ p : w ⟶ t₀).map = f.map := CommAlgCat.hom_ext hφ
  obtain ⟨fm, ft⟩ := f
  subst hm
  refine W.eq_of_hom_eq T₀ ?_
  have h : (W.hom T₀ (⟨CommAlgCat.ofHom φ, g⟩ ≫ p)).maps = _ :=
    (congrArg TwoChartTorsor.Hom.maps ((W.hom_comp T T₀ ⟨CommAlgCat.ofHom φ, g⟩ p).trans
      (congrArg (T.hom T₀ p).comp hg))).trans hF
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at h
  exact TwoChartTorsor.Hom.ext h.1 h.2.1 h.2.2

end SatakeTheory.CoarseFunctor
