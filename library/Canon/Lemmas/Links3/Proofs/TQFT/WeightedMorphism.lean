import Canon.Bordism.MarkedMorphism
import Canon.Bridge.Proofs.TQFT.Reconstruction.TheoryTransport
import Canon.Lemmas.Links3.Proofs.TQFT.WeightedBordism
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Model

/-!
# Morphisms of surfaces with Lagrangians

The morphisms of the category of weighted bordisms are the official extended bordisms up to
equivalence. Composites are official gluings, identities are official cylinders. The morphisms of
marked surfaces, which are mapping classes with an integer, are another notion: there is none from
the empty surface to the sphere, while the ball is a weighted bordism.
-/

open BordismB CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.WeightedMorphism

open WeightedBordism

variable {S T U : BordismB.ExtendedSurface}

/-- Every surface with a Lagrangian is the copy of an official extended surface. -/
theorem surjective_toOther : Function.Surjective BordismB.ExtendedSurface.toOther :=
  fun S => ⟨.ofOther S, BordismB.ExtendedSurface.toOther_ofOther S⟩

/-- Every morphism is the class of an official extended bordism. -/
theorem surjective_toOtherHom :
    Function.Surjective (ExtendedBordismB.toOtherHom (S := S) (S' := T)) := fun f => by
  obtain ⟨M, hM⟩ := Canon.Bord.homMk_surjective f.bordism
  exact ⟨⟨BordismB.ofOther M, f.weight⟩, Canon.ExtendedSurface.hom_ext
    ((Canon.Bord.homMk_sound (BordismB.isEquivalent_toOther_ofOther M).symm).trans hM) rfl⟩

/-- Two official extended bordisms have the same class exactly when they are equivalent and have
the same weight. -/
theorem toOtherHom_eq_iff {W W' : ExtendedBordismB S T} : W.toOtherHom = W'.toOtherHom ↔
    W.toBordismB.Equiv W'.toBordismB ∧ W.weight = W'.weight := by
  constructor
  · exact fun h => ⟨equiv_of_isEquivalent_toOther (Canon.Bord.homMk_eq_iff.1
      (congrArg Canon.ExtendedSurface.Hom.bordism h)),
      congrArg Canon.ExtendedSurface.Hom.weight h⟩
  · rintro ⟨⟨ψ, hψ, hin, hout⟩, hw⟩
    exact ExtendedBordismB.toOtherHom_congr ψ hψ hin hout hw

/-- **The morphisms of surfaces with Lagrangians are the official extended bordisms up to
equivalence**: bordisms up to diffeomorphisms that respect the collars, with an integer. The
bijection takes identity cylinders to identities and gluings to composites. -/
theorem exists_homEquiv : ∃ e : ∀ S T : BordismB.ExtendedSurface,
    Quot (fun W W' : ExtendedBordismB S T =>
      W.toBordismB.Equiv W'.toBordismB ∧ W.weight = W'.weight) ≃
        Canon.ExtendedSurface.Hom S.toOther T.toOther,
      (∀ S T (W : ExtendedBordismB S T), e S T (Quot.mk _ W) = W.toOtherWeighted.homMk) ∧
        (∀ S : BordismB.ExtendedSurface, e S S (Quot.mk _ (ExtendedBordismB.cylinder S.surface
          S.isLagrangian S.isLagrangian)) = 𝟙 S.toOther) ∧
        ∀ (S T U : BordismB.ExtendedSurface) (W₁ : ExtendedBordismB S T)
          (W₂ : ExtendedBordismB T U) (X : ExtendedBordismB S U) j₁ j₂, W₁.IsGluing W₂ X j₁ j₂ →
            e S U (Quot.mk _ X) =
              CategoryStruct.comp (X := S.toOther) (e S T (Quot.mk _ W₁))
                (e T U (Quot.mk _ W₂)) := by
  refine ⟨fun S T => Equiv.ofBijective
    (Quot.lift ExtendedBordismB.toOtherHom fun W W' h => toOtherHom_eq_iff.2 h) ⟨?_, ?_⟩,
    fun S T W => rfl, ExtendedBordismB.toOtherHom_cylinder,
    fun S T U W₁ W₂ X j₁ j₂ h => h.toOtherHom_comp.symm⟩
  · rintro ⟨W⟩ ⟨W'⟩ h
    exact Quot.sound (toOtherHom_eq_iff.1 h)
  · exact fun f => (surjective_toOtherHom f).imp' (Quot.mk _) fun _ => id

/-- **Mapping classes with an integer are another notion**: a morphism of marked surfaces does not
lead from a surface without points to one with points, while the ball is a weighted bordism from
the empty surface to the sphere. -/
theorem differs_from_markedSurface_morphism :
    (∀ S T : MarkedSurface, IsEmpty S.surface.carrier → Nonempty T.surface.carrier →
      IsEmpty (MarkedSurface.Morphism S T)) ∧
    IsEmpty Canon.ExtendedSurface.empty.surface.carrier ∧
      Nonempty Canon.Neck.sphere.surface.carrier ∧
      Nonempty (Canon.ExtendedSurface.empty ⟶ Canon.Neck.sphere) := by
  refine ⟨fun S T hS ⟨y⟩ => ⟨fun f => ?_⟩, inferInstanceAs (IsEmpty Empty),
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩ : Canon.UnitSphere 2)⟩,
    ⟨⟨Canon.Bord.homMk (Canon.Manifold.roundBallBordism 0 one_pos), 0⟩⟩⟩
  obtain ⟨g⟩ := f.isotopyClass
  exact hS.false (g.1.symm y)

end Published3.Links.WeightedMorphism
