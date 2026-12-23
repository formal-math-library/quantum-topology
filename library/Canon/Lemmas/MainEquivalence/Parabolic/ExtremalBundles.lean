import Canon.Lemmas.MainEquivalence.Parabolic.ParabolicMatrix
import Canon.Lemmas.MainEquivalence.Parabolic.ParabolicModifications

/-!
# Modifications of parabolic bundles in extremal position

Let `P → M` be the Levi quotient of a parabolic subgroup and `V` an irreducible representation of
the group whose highest part is a line. A modification of a bundle under `P` is in extremal position
if it contains the bundle, as regards `V` divided by the highest line. Such a modification comes
from one of the bundle under `M`, and the latter is bounded.

## Main results

* `MainEquivalence.isLeviModification_of_containsLattice`: for any `P → M` with a section.
* `MainEquivalence.isLeviModification_parabolic`: for parabolic subgroups.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
  LanglandsSpectral
  ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L] {i : H →ₐc[k] L}
  {r : L →ₐc[k] H} [IsMonHom (algHomEquivSpec (r : L →ₐ[k] H))]
  [IsAffineHom ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {f : R →ₐ[k] A}
  {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}

/-- **A modification in extremal position comes from the Levi quotient.** -/
theorem isLeviModification_of_containsLattice [Algebra.FinitePresentation k H]
    [Algebra.FinitePresentation k L] (hir : ∀ a, i (r a) = a)
    (hsec : ∀ {S : Type u} [CommRing S] [Algebra k S] {V : AffineTorsor k L S}
      {E : AffineTorsor k H S} (p : HomAlong r (AlgHom.id k S) V E),
      ∃ σ : HomAlong i (AlgHom.id k S) E V, σ.toAlgHom.comp p.toAlgHom = AlgHom.id k V.A)
    {n : ℕ} {d : Fin n → Fin n → H} (hd : BoundsKernelPart i r d)
    (hc : FDComod.IsComatrix (k := k) d) (h : ContainsLattice d off) :
    IsLeviModification i r off ∧ ContainsLattice (fun a b ↦ i (d a b))
      (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) off) := by
  obtain ⟨e, φ, hφ, hle⟩ := h
  obtain ⟨v⟩ := exists_affineRestriction (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) N)
    (discι (paramTuple x f))
  obtain ⟨ψ, hψ⟩ := exists_isAffineModel (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) off) v
  obtain ⟨p, hp⟩ := exists_homAlong_point (alongInduced r N) v e
  obtain ⟨hI, hle'⟩ := isInducedModification_of_rowsImage_le
    (isBandIdeal_discKer (paramTuple x f)).injective hir hd hc hle (hsec (discAlong r x P f))
    (hsec p) (puncturedAlong_comp r x P f) (comp_eq_of_isAffineModel r hφ hψ hp).symm
  exact ⟨⟨e, v, φ, ψ, hφ, hψ, hI⟩, v, ψ, hψ, hle'⟩

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {l : Λ →+ ℤ} {V : FDComod k H} {χ : Λ}
  {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (B : BorelTorus k H Λ) (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)
  {P : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}

attribute [local instance] HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

include hH hl hχ hv hξv hξ hlt in
/-- **A modification of a parabolic bundle in extremal position comes from the Levi quotient**, and
the modification of the bundle under the Levi quotient is bounded. -/
theorem isLeviModification_parabolic {n : ℕ} (e : Module.Basis (Fin n) k V)
    (h : ContainsLattice (parabolicMatrix B.torus l e ξ v) off) :
    IsLeviModification (inclusionHom (attractorIdeal_le_fixedIdeal (innerAction B.torus) l))
        (leviHom (innerAction B.torus) l) off ∧
      ContainsLattice (leviMatrix B.torus l e ξ v)
        (inducedOff (parabolicToLevi (innerAction B.torus) l) off) := by
  have : Algebra.FinitePresentation k (H ⧸ attractorIdeal (innerAction B.torus) l) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal (innerAction B.torus) l) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have h := isLeviModification_of_containsLattice (inclusionHom_leviHom (innerAction B.torus) l)
    (fun p ↦ exists_homAlong_comp_eq_id (innerAction B.torus) p)
    (boundsKernelPart_parabolicMatrix hH B hl hχ hv hξv hξ hlt e)
    (isComatrix_parabolicMatrix e hv hξv hξ hlt) h
  simp only [inclusionHom_parabolicMatrix] at h
  exact h

end MainEquivalence
