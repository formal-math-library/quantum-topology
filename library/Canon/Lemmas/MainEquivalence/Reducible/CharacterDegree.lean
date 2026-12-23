import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiSite
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.LanglandsSpectral.LS.GroupClasses
import Canon.Lemmas.MainEquivalence.Reducible.ScalarRepresentations
import Canon.Lemmas.MainEquivalence.VacuumCharacter.Coordinate
import Canon.MainEquivalence.BorelDegree

/-!
# The degree of the line of a character

A character of a group gives a line on each bundle.  Its degree is that of the restriction to the
torus on every reduction to a Borel subgroup.

## Main results

* `MainEquivalence.HasBorelDegree.hasFibreDegree`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
  LanglandsSpectral PositiveGradedBialgebra
open scoped TensorProduct

namespace MainEquivalence

variable {k L Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing L] [HopfAlgebra k L]
  [Algebra.FiniteType k L] [ConnectedSpace (PrimeSpectrum L)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}

/-- **The line of a character of the group** has the degree of the restriction to the torus. -/
theorem HasBorelDegree.hasFibreDegree (hL : IsReductive k L) {P : BorelTorus k L Λ}
    {E : BunPoint X P.ambientGroup} {d : Λ →+ ℤ} (hE : HasBorelDegree P E d) {W : FDComod k L}
    (hW₁ : Module.finrank k W = 1) {c : L} (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] c) {χ : Λ}
    (hc : P.torus c = AddMonoidAlgebra.single χ 1) :
    HasFibreDegree (E.torsor.associatedBundle W) (d χ) := by
  classical
  obtain ⟨B, F, j, t, hj, ht, hF⟩ := hE
  have hinj := P.productHom_injective (P.injective_torus_radical hL)
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hL
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  have ht' := (inducesTorusTorsor_iff hinj hρ).1 ht
  let π := Bialgebra.Quotient.mkBialgHom (R := k) P.borel
  let wB : TorsorMapAlong π B E.torsor :=
    ⟨j, hj.comp_proj.trans (Category.comp_id _), hj.equivariant⟩
  let wF : TorsorMapAlong ρ B F := ⟨t, ht'.1.trans (Category.comp_id _), ht'.2⟩
  have := Module.nontrivial_of_finrank_pos (hW₁.symm ▸ one_pos : 0 < Module.finrank k W)
  have hg := (W.isGroupLikeElem_of_coact hW).map π
  have key : ρ (AddMonoidAlgebra.single χ 1) = π c := hinj (by
    have h₁ : P.radicalRestriction (π c) = 1 :=
      hA.eq_one_of_isUnit (hg.map P.radicalRestriction).isUnit (hg.map P.radicalRestriction).1
    refine (hρ _).trans ?_
    change _ = Algebra.TensorProduct.map _ _ (Coalgebra.comul (R := k) (π c))
    rw [hg.2]
    exact congrArg₂ (· ⊗ₜ[k] ·) hc.symm h₁.symm)
  have h₁ (a : k) : (restrictRep ρ (FDComod.character k χ)).coact a =
      a ⊗ₜ[k] ρ (AddMonoidAlgebra.single χ 1) := rfl
  have h₂ (w : W) : (restrictRep π W).coact w = w ⊗ₜ[k] π c := by
    change π.toCoalgHom.toLinearMap.lTensor W (W.coact w) = _
    rw [hW, LinearMap.lTensor_tmul]
    rfl
  obtain ⟨i⟩ := FDComod.nonempty_iso_of_coact (V := restrictRep ρ (FDComod.character k χ))
    (W := restrictRep π W) (Module.finrank_self k) hW₁ h₁ (key ▸ h₂)
  have := wB.isIso_bundleRestrict W
  have := wF.isIso_bundleRestrict (FDComod.character k χ)
  exact (hF χ).of_iso (asIso (wF.bundleRestrict _) ≪≫ (associatedBundleFunctor _ B.proj.left
    B.schemeAct B.schemeAct_proj).mapIso i ≪≫ (asIso (wB.bundleRestrict W)).symm)

end MainEquivalence

end
