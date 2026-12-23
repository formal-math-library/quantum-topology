import Canon.Lemmas.MainEquivalence.Parabolic.IsomorphicReductions
import Canon.Lemmas.MainEquivalence.Parabolic.TwoSteps

/-!
# Two steps of extremal degree between bundles of a Levi subgroup

The middle bundle of a chain of two steps that raise the degree as much as possible comes from the
Levi subgroup. Here the Levi subgroup is given by a homomorphism with the same kernel.

## Main results

* `MainEquivalence.exists_bialgEquiv_quotient`: closed subgroups with the same ideal.
* `MainEquivalence.reducesAlong_of_degree_eq_of_ker`: the middle bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra LanglandsSpectral
  PositiveGradedBialgebra SatakeTheory.Parabolic SatakeTheory.Tori
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement

namespace MainEquivalence

/-- A homomorphism onto a group is the inclusion of a closed subgroup, up to isomorphism. -/
theorem exists_bialgEquiv_quotient {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} (hπ : Function.Surjective π) {I : Ideal H}
    [I.IsHopfIdeal k] (hker : RingHom.ker π = I) :
    ∃ σ : H' ≃ₐc[k] H ⧸ I, ∀ a, σ (π a) = Ideal.Quotient.mk I a := by
  let σ : H ⧸ I →ₐc[k] H' := quotientHom π fun a ha => hker.ge ha
  have hσ : Function.Bijective σ := by
    refine ⟨(injective_iff_map_eq_zero σ).2 fun z hz => ?_, fun b => ?_⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hker.le hz)
    · obtain ⟨a, rfl⟩ := hπ b
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  exact ⟨(BialgEquiv.ofBijective σ hσ).symm, fun a =>
    (BialgEquiv.ofBijective σ hσ).symm_apply_apply (Ideal.Quotient.mk I a)⟩

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {l : Λ →+ ℤ} {V : FDComod.{u, u} k H}
  {χ : Λ} {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (B : BorelTorus k H Λ)
  (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)
  -- the Levi subgroup, up to isomorphism
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
  (hker : RingHom.ker π = fixedIdeal (innerAction B.torus) l)
  {W : FDComod.{u, u} k H'} (hW₁ : Module.finrank k W = 1)
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] π (FDComod.coeffMap V ξ v))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {I R : Type u} [Fintype I] [CommRing R]
  [Algebra k R] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor (hopfGroup k H') (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  (u : TorsorMapAlong π Q P) {N : Modification K x P}
  {I' R' : Type u} [Fintype I'] [CommRing R'] [Algebra k R']
  {x' : I' → ((Spec (.of R')).asOver (Spec (.of k)) ⟶ X)}
  {P' : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {N' : Modification K x' P'} (θ : MapOver (X ◁ algHomEquivSpec N'.map) N.source P')
  {Q' : SchemeTorsor (hopfGroup k H') (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
  (u' : TorsorMapAlong π Q' N'.source)
  {J : Type u} [Fintype J] {y : J → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)}
  {S : SchemeTorsor (hopfGroup k H') (graphsComplement y)}
  (s : MapOver (graphsComplementι y ≫ X ◁ algHomEquivSpec N.map) S Q)
  (s' : MapOver (graphsComplementι y) S Q')
  {p : S.tot ⟶ (P.pullback (offToBase x N.map)).tot} (hp : p ≫ P.pullbackFst _ = s.hom ≫ u.hom)
  (hp₁ : p ≫ (P.pullback _).proj ≫ graphsComplementι _ = S.proj ≫ graphsComplementι y)
  {p' : S.tot ⟶ (P'.pullback (offToBase x' N'.map)).tot}
  (hp' : p' ≫ P'.pullbackFst _ = p ≫ N.off.hom ≫ θ.hom)
  (hs' : p' ≫ N'.off.hom = s'.hom ≫ u'.hom)

include hH hl hχ hv hξv hξ hlt hπ hker hW₁ hW hp hp₁ hp' hs' in
/-- **Two steps that raise the degree as much as possible**, for a group that is isomorphic to the
Levi subgroup. -/
theorem reducesAlong_of_degree_eq_of_ker {n : ℕ} (e : Module.Basis (Fin n) k V) {a : I → ℤ}
    {a' : I' → ℤ} (h : HasPolesLE a (FDComod.coeff V e) N.off)
    (h' : HasPolesLE a' (FDComod.coeff V e) N'.off) {q q' : ℤ}
    (hQ : HasFibreDegree (Q.associatedBundle W) q)
    (hQ' : HasFibreDegree (Q'.associatedBundle W) q') (hq : q' = q + ∑ i, a i + ∑ i, a' i) :
    ReducesAlong u N := by
  obtain ⟨σ, hσ⟩ := exists_bialgEquiv_quotient hπ hker
  let τ : H' →ₐc[k] H ⧸ fixedIdeal (innerAction B.torus) l := σ
  have hdeg {S : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor (hopfGroup k H') (X ⊗ S)} {q : ℤ}
      (hQ : HasFibreDegree (Q.associatedBundle W) q) := hQ.of_iso
    (nonempty_associatedBundle_ofGroupIso (Q := Q) σ W).some
  exact .of_groupIso (h := hσ) (reducesAlong_of_degree_eq hH B hl hχ hv hξv hξ hlt
    (W := restrictRep τ W) hW₁ (fun w =>
      (congrArg (τ.toCoalgHom.toLinearMap.lTensor W) (hW w)).trans (congrArg (w ⊗ₜ[k] ·) (hσ _)))
    (alongOfGroupIso u σ hσ) θ (alongOfGroupIso u' σ hσ) (mapOfGroupIso _ s) (mapOfGroupIso _ s')
    hp hp₁ hp' hs' e h h' (hdeg hQ) (hdeg hQ') hq)

end MainEquivalence
