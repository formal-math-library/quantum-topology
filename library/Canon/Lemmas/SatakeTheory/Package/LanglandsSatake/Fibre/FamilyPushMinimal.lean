import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CostalkMinimal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations

/-!
# Minimality after a proper direct image

Let `π : T' ⟶ T` be proper, as the map from pairs of lattices to the second one is, and let a
family `M` on `T` be the direct image of `K` on `T'`.  By base change and as duality commutes with
`π_*`, the inverse images of `M` and of its dual to a closed fibre are the direct images of those of
`K` and of its dual.  If these are in degrees `≥ 1` then `M` has no non-zero quasi-coherent
submodule and no non-zero quasi-coherent quotient vanishing off the fibre.

## Main results

* `LanglandsSatake.minimal_of_push_fibre_bounds`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry Opposite
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include I in
/-- **Minimality after a proper direct image.** -/
theorem minimal_of_push_fibre_bounds {T' T Z' Z : SmoothVariety k} (π : T' ⟶ T)
    [IsProper (toSchemeHom π)] (i : Z ⟶ T) [IsClosedImmersion (toSchemeHom i)]
    {U : T.obj.left.Opens} (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i))
    (i' : Z' ⟶ T') (π₀ : Z' ⟶ Z)
    (hsq : IsPullback (toSchemeHom i') (toSchemeHom π₀) (toSchemeHom π) (toSchemeHom i))
    (K : Hol.{w} T') {M : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (hM : IsHolonomicDModule M)
    (e : ((P.holPush π).obj K).obj ≅ (singleFunctor _ 0).obj M)
    (h₁ : ((P.holPush π₀).obj ((P.holPull i').obj K)).obj.IsGE 1)
    (h₂ : ((P.holPush π₀).obj ((P.holPull i').obj ((P.holDual T').obj (op K)))).obj.IsGE 1) :
    (∀ (N : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (f : N ⟶ M), Mono f →
      isQuasicoherentDModule T.obj N → IsZero (N.over U) → IsZero N) ∧
    ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule T.obj Q → IsZero (Q.over U) → IsZero Q := by
  obtain ⟨b⟩ := I.operations.baseChange i' π₀ π i hsq
  obtain ⟨c⟩ := nonempty_holDual_comp_holPush_iso P π
  have g₁ : ((P.holPull i).obj ((P.holPush π).obj K)).obj.IsGE 1 :=
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
      ((holonomicComplexes _).ι.mapIso (b.app K).symm) _ h₁
  have g₂ : ((P.holPull i).obj ((P.holDual T).obj (op ((P.holPush π).obj K)))).obj.IsGE 1 :=
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
      ((holonomicComplexes _).ι.mapIso ((b.app ((P.holDual T').obj (op K))).symm ≪≫
        (P.holPull i).mapIso (c.app (op K)))) _ h₂
  exact ⟨fun N f _ => isZero_of_mono_of_eq_zero (P := P) hM _ e
      (fun _ hS hSU => eq_zero_of_isGE_pull I i hU (n := 0) zero_lt_one g₁ hS hSU) N f,
    fun Q p _ => isZero_of_epi_of_eq_zero_dual (P := P) hM _ e
      (fun _ hS hSU => eq_zero_of_isGE_pull I i hU (n := 0) zero_lt_one g₂ hS hSU) Q p⟩

end SatakePackage.LanglandsSatake

end
