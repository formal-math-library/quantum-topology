import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftDelta

/-!
# Pushforwards and isomorphisms

A square of two closed immersions and two isomorphisms gives a natural isomorphism between the
pushforward followed by the restriction along the one isomorphism and the restriction along the
other followed by the pushforward.

## Main results

* `LanglandsSatake.nonempty_pushforwardDModule_restrictDModules_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands SatakePackage.ClassicalLanglands
  DerivedGeometry

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {X X' Y Y' : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth X'.hom] [Smooth Y.hom] [Smooth Y'.hom]
  (f : X ⟶ Y) [IsClosedImmersion f.left] (f' : X' ⟶ Y') [IsClosedImmersion f'.left]
  (θ : X' ⟶ X) [IsIso θ.left] (τ : Y' ⟶ Y) [IsIso τ.left]

/-- **The pushforward commutes with isomorphisms.** -/
theorem nonempty_pushforwardDModule_restrictDModules_iso (h : f' ≫ τ = θ ≫ f) :
    Nonempty (pushforwardDModule f ⋙ restrictDModules τ ≅
      restrictDModules θ ⋙ pushforwardDModule f') := by
  obtain ⟨c₁⟩ := nonempty_pushforwardDModule_comp_iso f' τ
  obtain ⟨c₂⟩ := nonempty_pushforwardDModule_comp_iso θ f
  have hθ : θ.left.opensRange = ⊤ :=
    TopologicalSpace.Opens.ext θ.left.homeomorph.surjective.range_eq
  have := isIso_unit_restrictDModulesAdjunction θ hθ
  let η : 𝟭 _ ≅ restrictDModules θ ⋙ pushforwardDModule θ :=
    asIso (restrictDModulesAdjunction θ).unit ≪≫
      Functor.isoWhiskerLeft _ (pushforwardDModuleOpenIso θ).symm
  let ε : pushforwardDModule τ ⋙ restrictDModules τ ≅ 𝟭 _ :=
    Functor.isoWhiskerRight (pushforwardDModuleOpenIso τ) _ ≪≫
      asIso (restrictDModulesAdjunction τ).counit
  let e : restrictDModules θ ⋙ pushforwardDModule f' ⋙ pushforwardDModule τ ≅
      pushforwardDModule f :=
    Functor.isoWhiskerLeft _ (c₁ ≪≫ eqToIso (by simp only [h]) ≪≫ c₂.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight η.symm _ ≪≫
        Functor.leftUnitor _
  exact ⟨Functor.isoWhiskerRight e.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ε ≪≫
      Functor.rightUnitor _)⟩

end SatakePackage.LanglandsSatake

end
