import Canon.Lemmas.MainEquivalence.Levi.Sections
import Canon.Lemmas.MainEquivalence.Parabolic.Groups
import Canon.Lemmas.MainEquivalence.Parabolic.LeviFamilies
import Canon.Lemmas.MainEquivalence.Parabolic.LeviMatrix

/-!
# Modifications of parabolic bundles

Let `P` be a parabolic subgroup of a reductive group and `M` its Levi quotient. A bundle under `P`
on a curve has a bundle under `M`. As long as modifications of the latter are bounded by a
representation with a highest line, they come from modifications of the bundle under `P`, naturally
in the parameters.

## Main results

* `MainEquivalence.exists_parabolicModifications`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra ClassicalLanglands
  LanglandsStatement DerivedGeometry LanglandsTheory.BunPicard SatakeTheory.Parabolic

attribute [local instance] HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {l : Λ →+ ℤ} {V : FDComod k H} {χ : Λ}
  {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (B : BorelTorus k H Λ) (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I]
  {R : Type u} [CommRing R] [Algebra k R] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {W : ClassicalPrestack k}

include hH hl hχ hv hξv hξ hlt in
/-- **Families of bounded modifications of the Levi bundle of a parabolic bundle** come from
families of modifications of the parabolic bundle that are split near their points. -/
theorem exists_parabolicModifications {n : ℕ} (e : Module.Basis (Fin n) k V)
    (q : ∀ w : W.obj, Modification (W.p.obj w) x
      (inducedAlong (parabolicToLevi (innerAction B.torus) l) P))
    (hq : ∀ {w w' : W.obj} (φ : w ⟶ w'), (q w).IsPush (W.p.map φ).hom (q w'))
    (hb : ∀ w, ContainsLattice (leviMatrix B.torus l e ξ v) (q w).off) :
    ∃ m : ∀ w : W.obj, Modification (W.p.obj w) x P,
      (∀ w, IsLeviModification (inclusionHom (attractorIdeal_le_fixedIdeal (innerAction B.torus) l))
        (leviHom (innerAction B.torus) l) (m w).off) ∧
      (∀ w, (q w).IsPush (AlgHom.id k _)
        (inducedModification (parabolicToLevi (innerAction B.torus) l) (m w))) ∧
      ∀ {w w' : W.obj} (φ : w ⟶ w'), (m w).IsPush (W.p.map φ).hom (m w') := by
  have : Algebra.FinitePresentation k (H ⧸ attractorIdeal (innerAction B.torus) l) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal (innerAction B.torus) l) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hc := isComatrix_leviMatrix hv hξv hξ hlt e
  exact exists_leviModifications (leviHom (innerAction B.torus) l)
    (inclusionHom_leviHom (innerAction B.torus) l)
    (keepsIntegralPoints_leviMatrix hH B hl hχ hv hξv hξ hlt e) hc
    (fun f ↦ exists_homAlong_comp_eq_id (innerAction B.torus) _) q hq hb

end MainEquivalence
