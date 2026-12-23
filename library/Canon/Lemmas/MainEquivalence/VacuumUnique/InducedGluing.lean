import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.MainEquivalence.Chart.GluedSections
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.MainEquivalence.IsogenyHom

/-!
# Glued bundles along a homomorphism of groups

The bundle induced along a homomorphism of groups from a glued bundle is glued by the image.

## Main results

* `MainEquivalence.VacuumUnique.isGluedBy_induced`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement LanglandsTheory.BunPicard
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open SatakeTheory.MainEquivalence (isogenyHom)
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FinitePresentation k H₂] (φ : H₂ →ₐc[k] H₁) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H₁ Λ}
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {a : BunUnipotentPoint P X F}

/-- The bundle induced along a homomorphism from a glued bundle is glued by the image. -/
theorem isGluedBy_induced {γ : Points k H₁ (a.borel.algebra ⊗[k] w.curve.A)}
    (h : w.IsGluedBy a γ)
    (r : Restriction w.cover ((inducedFunctor X (isogenyHom φ)).obj a.groupPoint)) :
    r.family.IsGluedBy (Points.comap φ γ) := by
  obtain ⟨g, e₀, e₁, rfl, h₀, h₁, -, -, h⟩ := h
  have hp := a.inducesGroup.comp_proj.trans (Category.comp_id _)
  let u : a.borel.torsor.tot ⟶ (inducedAlong (isogenyHom φ) a.groupPoint.torsor).tot :=
    a.toGroup ≫ toInducedAlong (isogenyHom φ) a.groupPoint.torsor
  have hu : u ≫ (inducedAlong (isogenyHom φ) a.groupPoint.torsor).proj = a.borel.torsor.proj :=
    (Category.assoc _ _ _).trans ((congrArg (a.toGroup ≫ ·) (toInducedAlong_proj _ _)).trans hp)
  refine r.isRealisation.isGluedBy (e₀ := e₀ ≫ u) (e₁ := e₁ ≫ u)
    ((Category.assoc _ _ _).trans ((congrArg (e₀ ≫ ·) hu).trans h₀))
    ((Category.assoc _ _ _).trans ((congrArg (e₁ ≫ ·) hu).trans h₁)) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) h).trans ?_)
  have hact : a.borel.torsor.act ≫ u = lift (fst _ _ ≫ u) (snd _ _ ≫ P.borelInclusion ≫
      isogenyHom φ) ≫ (inducedAlong (isogenyHom φ) a.groupPoint.torsor).act := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toInducedAlong _ _)
      a.inducesGroup.equivariant).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (act_toInducedAlong (isogenyHom φ) a.groupPoint.torsor)).trans ?_)
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc, Category.assoc]
  rw [Category.assoc, hact, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc]
  refine congrArg (CartesianMonoidalCategory.lift _ · ≫ _) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ isogenyHom φ) ?_).trans
    (algHomEquivSpec_comp (g.comp (Ideal.Quotient.mkₐ k P.borel)) (φ : H₂ →ₐ[k] H₁)).symm)
  exact (algHomEquivSpec_comp _ _).symm

end MainEquivalence.VacuumUnique

end
