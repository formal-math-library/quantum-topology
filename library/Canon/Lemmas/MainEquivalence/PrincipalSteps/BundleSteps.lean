import Canon.Lemmas.MainEquivalence.PrincipalSteps.TestFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.MainEquivalence.PrincipalStep

/-!
# Principal steps of the stack of bundles

Let finitely many subspaces test the values near a point of the sections of bundles on a curve. If
an open part of the stack of bundles is given by bounds for the first cohomology, then these bundles
lie in principal open sets, whose number is the product of the numbers of the subspaces.

## Main result

* `MainEquivalence.isPrincipalStep_of_subspaces`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  [IsLocalRing (C.toTwoChartCurve.Jets 1)]

/-- **Principal steps of the stack of bundles** from test subspaces. -/
theorem isPrincipalStep_of_subspaces {I : Type*} [Fintype I] {n : I → ℕ}
    {c : ∀ i, Fin (n i) → Fin (n i) → H} (hc : ∀ i, FDComod.IsComatrix (k := k) (c i))
    {S : Set (TwoChartTorsor H C.toTwoChartCurve k)} {m₀ : I → ℤ} {b N : I → ℕ}
    (h : ∀ i, ∃ M : ℤ, ∀ m ≥ M, ∃ E : ℕ, ∀ e ≥ E,
      ∃ 𝓛 : Fin (N i) → Submodule k (Fin (n i) → C.toTwoChartCurve.Jets e),
        (∀ j, Module.finrank k
          ((𝓛 j).map (C.toTwoChartCurve.multiples e fun _ ↦ (m - m₀ i).toNat).mkQ) ≤ b i) ∧
        ∀ T ∈ S, ∀ f : T.JetFrame e, Function.Injective (f.values (c i) m) ∧
          ∃ j, IsCompl (LinearMap.range (f.values (c i) m)) (𝓛 j))
    {U U' : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))}
    (h' : ∀ e, (∀ i, (restriction C e).family.CohomologyLE (c i) (m₀ i) (b i)) → U' e)
    (h₀ : ∀ e (T : TwoChartTorsor H C.toTwoChartCurve k), U' e → ¬ U e →
      TwoChartTorsor.Hom (Algebra.ofId k e.algebra) T (restriction C e).family →
      Function.Bijective (algebraMap k e.algebra) → T ∈ S) :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).IsPrincipalStep
      (Nat.card (∀ i, Fin (N i))) U U' := by
  intro (x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) hx p
  have : Algebra.FiniteType k x.algebra := hx
  obtain ⟨R', _, _, φ, hφ, hp, f, hf, hf'⟩ :=
    TwoChartTorsor.exists_principal hc h (restriction C x).family p
  obtain ⟨y, g, e, he⟩ := (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).exists_lift_iso x
    (S := .of k R') (CommAlgCat.ofHom φ)
  let E := Finite.equivFin (∀ i, Fin (N i))
  have he' : (g.map).hom = (e.hom.hom : R' →ₐ[k] y.algebra).comp φ := congrArg CommAlgCat.Hom.hom he
  have hiso : Function.Bijective (e.hom.hom : R' →ₐ[k] y.algebra) :=
    (CommAlgCat.algEquivOfIso e).bijective
  refine ⟨y, g, ?_, ?_, fun j ↦ e.hom.hom (f (E.symm j)),
    fun (z : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) h ↦ ?_⟩
  · change g.map.hom.toRingHom.Smooth
    rw [he']
    exact hφ.comp (RingHom.Smooth.of_bijective hiso)
  · change p ∈ Set.range (PrimeSpectrum.comap g.map.hom.toRingHom)
    rw [he']
    obtain ⟨q, rfl⟩ := hp
    obtain ⟨q', rfl⟩ := (PrimeSpectrum.comapEquiv (RingEquiv.ofBijective _ hiso)).symm.surjective q
    exact ⟨q', rfl⟩
  let θ : R' →ₐ[k] z.algebra := h.map.hom.comp e.hom.hom
  have t : TwoChartTorsor.Hom (θ.comp φ) (restriction C x).family (restriction C z).family :=
    (show (g ≫ h).map.hom = θ.comp φ from congrArg h.map.hom.comp he') ▸
      (restriction C x).hom (restriction C z) (g ≫ h)
  refine ⟨fun ⟨i, hi⟩ ↦ h' z (hf θ _ t ⟨E.symm i, hi⟩), fun hz hz' hz₀ ↦ ?_⟩
  let ε : k ≃ₐ[k] z.algebra := .ofBijective (Algebra.ofId k z.algebra) hz
  obtain ⟨T, ⟨u⟩⟩ := (restriction C z).family.exists_hom (ε.symm : z.algebra →ₐ[k] k)
  obtain ⟨v, -⟩ := u.exists_agrees_factor (χ := Algebra.ofId k z.algebra)
    (χ' := .id k _) (AlgHom.ext ε.apply_symm_apply) (.id _)
  obtain ⟨j, hj⟩ := hf' ((ε.symm : z.algebra →ₐ[k] k).comp θ) T (u.comp t) (h₀ z T hz' hz₀ v hz)
  refine ⟨E j, ?_⟩
  change IsUnit (θ (f (E.symm (E j))))
  rw [E.symm_apply_apply]
  exact (isUnit_map_iff ε.symm _).1 hj

end MainEquivalence

end
