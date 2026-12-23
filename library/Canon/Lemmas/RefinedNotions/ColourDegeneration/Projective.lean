/-
The projective weight modules of the unrolled quantum group of `sl(2)` are self-dual colours.
-/
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Irreducible
import Canon.Lemmas.RefinedNotions.ColourDegeneration.ProjectiveIso
import Canon.Lemmas.RefinedNotions.ColourDegeneration.TracePairing

/-!
# Projective weight modules are self-dual colours

The twist of a projective weight module `P` by the Cartan involution is isomorphic to its dual: both
are projective, and have as many homomorphisms to each irreducible module.

## Main results

* `RefinedNotions.ColourDegeneration.isSelfDual_of_projective`: the isomorphism.
-/

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2 WeightModuleB

namespace RefinedNotions.ColourDegeneration

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- The twist by the Cartan involution is its own adjoint. -/
theorem finrank_cartan_hom (V W : WeightModuleB r) :
    Module.finrank ℂ ((cartan r).obj V ⟶ W) = Module.finrank ℂ (V ⟶ (cartan r).obj W) := by
  have h1 (a) : cartanInvolution r (cartanInvolution r a) = a :=
    DFunLike.congr_fun (cartanInvolution_comp_self r) a
  let e : ((cartan r).obj V ⟶ W) ≃ₗ[ℂ] (V ⟶ (cartan r).obj W) :=
    { toFun f := ⟨⟨f.hom.1, fun a => by
        have h := f.hom.2 (cartanInvolution r a)
        change f.hom.1 ∘ₗ V.obj.ρ (cartanInvolution r (cartanInvolution r a)) = _ at h
        rwa [h1] at h⟩⟩
      invFun g := ⟨⟨g.hom.1, fun a => by
        have h := g.hom.2 (cartanInvolution r a)
        change _ = W.obj.ρ (cartanInvolution r (cartanInvolution r a)) ∘ₗ g.hom.1 at h
        rwa [h1] at h⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  exact e.finrank_eq

/-- **A projective weight module is a self-dual colour**: its twist by the Cartan involution is
isomorphic to its dual. -/
theorem isSelfDual_of_projective {P : WeightModuleB r} (hP : Projective P) :
    CGP.ReversedRibbons.IsSelfDual P := by
  refine nonempty_iso_of_finrank_hom_eq (CGP.ReversedRibbons.projective_cartan hP)
    (projective_rightDual hP) fun S _ hS => ?_
  obtain ⟨e⟩ := isSelfDual_of_irreducible hS
  let i : S ≅ ((Sᘁ : WeightModuleB r)ᘁ : WeightModuleB r) :=
    rightDualIso (X := Sᘁ) (RibbonDiagramB.objDualRowPairing
      (CGP.ReversedRibbons.isRibbon_twist r) (FreeMonoidalCategory.of (S, false))) inferInstance
  rw [finrank_cartan_hom, ← finrank_hom_comm hP, (Linear.homCongr ℂ e (Iso.refl P)).finrank_eq,
    ← finrank_rightDual_hom, (Linear.homCongr ℂ (Iso.refl (Pᘁ : WeightModuleB r)) i).finrank_eq]

end RefinedNotions.ColourDegeneration
