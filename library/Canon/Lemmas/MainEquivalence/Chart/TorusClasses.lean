import Canon.Lemmas.MainEquivalence.Chart.InducedDerivations
import Canon.Lemmas.MainEquivalence.Chart.PointClasses
import Canon.Lemmas.MainEquivalence.Chart.WeightZero

/-!
# Kodaira–Spencer classes of weight zero

Let a family of bundles be induced from a family of bundles of a maximal torus that is submersive at
a point. At this point the classes of the family are all vertical derivations of weight zero for a
regular cocharacter.

## Main results

* `SatakeTheory.CoarseFunctor.exists_extendChartLifts_torus`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor BorelTorus)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {z : R →ₐ[k] k}

/-- **Vertical derivations of weight zero are classes** of the family induced from a family of
bundles of a maximal torus that is submersive at the point. -/
theorem exists_extendChartLifts_torus (hG : HopfAlgebra.IsReductive k H) (P : BorelTorus k H Λ)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {T : TwoChartTorsor H C R}
    {F : TwoChartTorsor (AddMonoidAlgebra k Λ) C R}
    {T₀ : TwoChartTorsor H C k} {F₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
    {r : FamilyAlong P.torus T F} {r₀ : FamilyAlong P.torus T₀ F₀} {p : TwoChartTorsor.Hom z T T₀}
    {q : TwoChartTorsor.Hom z F F₀} (hpq : r.Commutes r₀ p q) (hq : IsSubmersiveAt q) {ν : Λ →+ ℤ}
    (hν : ∀ α ∈ P.roots, ν α ≠ 0) {e : Module.End k T₀.P} (he : e ∈ verticalDerivations T₀.P)
    (her : ∀ a χ, F₀.P.coaction.coact (r₀.hom.toAlgHom a) = r₀.hom.toAlgHom a ⊗ₜ .single χ 1 →
      r₀.hom.toAlgHom (e a) = (ν χ : k) • r₀.hom.toAlgHom a) {η : Module.End k T₀.P}
    (hη : η ∈ weightDerivations T₀.P e 0) :
    ∃ D e₀ e₁, ExtendChartLifts T D e₀ e₁ ∧ ∀ a, η (p.map a) = p.map (e₀ a - e₁ a) := by
  have hz : Function.Surjective z := fun a ↦ ⟨algebraMap k R a, z.commutes a⟩
  obtain ⟨δ, hδ, hr⟩ := exists_derivation_torus hG P r₀.hom hν he her hη
  obtain ⟨D, ε₀, ε₁, h, hε⟩ := hq δ hδ
  obtain ⟨e₀, e₁, h', h₀, h₁⟩ := h.exists_along hμ r
  obtain ⟨θ, hθ, hp⟩ := h'.exists_class hz p
  have hc (a) : r₀.hom.toAlgHom (p.map a) = q.map (r.hom.toAlgHom a) :=
    DFunLike.congr_fun hpq.comp a
  have hηθ : η = θ := r₀.hom.eq_of_apply_eq hη.1.isEquivariant hθ.isEquivariant fun b ↦ by
    obtain ⟨a, rfl⟩ := p.homOverlap.surjective (TwoChartTorsor.surjective_map_id hz _) b
    change r₀.hom.toAlgHom (η (p.map a)) = r₀.hom.toAlgHom (θ (p.map a))
    rw [hr, hp, hc, hc, map_sub, h₀, h₁, hε]
  exact ⟨D, e₀, e₁, h', hηθ ▸ hp⟩

end SatakeTheory.CoarseFunctor
